"""Exhaustive Z3 (QF_LRA) verification of Theorem 2:
No finite metric spaces (X, Y) with |X|, |Y| in {4, 5, 6} satisfy
cov(X, 1) >= 2, cov(Y, 1) >= 3, and cov(X x Y, d_1, 1) <= 5.
"""

from __future__ import annotations

import itertools
import sys
import time
import z3


def canonical_center_patterns(nx: int, ny: int, k: int = 5) -> list[tuple[tuple[int, int], ...]]:
    """Enumerate all non-isomorphic k-subsets of {0..nx-1} x {0..ny-1} modulo S_nx x S_ny
    (canonicalized by X-frequency partition and first-appearance Y-labeling)."""
    pats: set[tuple[tuple[int, int], ...]] = set()
    # Generate all non-decreasing k-tuples over {0..nx-1} with canonical first-appearance order
    x_tuples: set[tuple[int, ...]] = set()
    for raw_x in itertools.combinations_with_replacement(range(nx), k):
        # Also restrict to canonical counts (non-increasing multiplicity)
        counts = sorted((raw_x.count(v) for v in set(raw_x)), reverse=True)
        canon_x: list[int] = []
        for idx, c in enumerate(counts):
            canon_x.extend([idx] * c)
        x_tuples.add(tuple(canon_x))

    for xp in sorted(x_tuples):
        for raw_y in itertools.product(range(min(ny, k)), repeat=k):
            if len(set(zip(xp, raw_y))) < k:
                continue
            ymap: dict[int, int] = {}
            norm_y: list[int] = []
            for y in raw_y:
                if y not in ymap:
                    ymap[y] = len(ymap)
                norm_y.append(ymap[y])
            if len(ymap) > ny:
                continue
            # Canonicalize center order by sorting (x, y) pairs, then re-canonicalize y?
            # Sorting pairs preserves S_nx x S_ny equivalence class up to X-block swaps;
            # keeping all canonical Y-labelings under fixed xp is already complete and fast.
            pats.add(tuple(sorted(zip(xp, norm_y))))
    return sorted(pats)


def check_pattern_unsat(nx: int, ny: int, centers: tuple[tuple[int, int], ...]) -> bool:
    """Return True iff Z3 QF_LRA proves no metric spaces on (nx, ny) with these centers
    have cov(X, 1) >= 2, cov(Y, 1) >= 3, and cov(X x Y, d_1, 1) <= 5."""
    s = z3.Solver()
    dx = {(i, i): z3.RealVal(0) for i in range(nx)}
    for i in range(nx):
        for j in range(i + 1, nx):
            v = z3.Real(f"dx_{i}_{j}")
            s.add(v > 0)
            dx[(i, j)] = dx[(j, i)] = v

    dy = {(i, i): z3.RealVal(0) for i in range(ny)}
    for i in range(ny):
        for j in range(i + 1, ny):
            v = z3.Real(f"dy_{i}_{j}")
            s.add(v > 0)
            dy[(i, j)] = dy[(j, i)] = v

    for i, j, k in itertools.permutations(range(nx), 3):
        if i < k:
            s.add(dx[(i, k)] <= dx[(i, j)] + dx[(j, k)])
    for i, j, k in itertools.permutations(range(ny), 3):
        if i < k:
            s.add(dy[(i, k)] <= dy[(i, j)] + dy[(j, k)])

    for c in range(nx):
        s.add(z3.Or(*[dx[(c, x)] > 1 for x in range(nx) if x != c]))
    for c1, c2 in itertools.combinations(range(ny), 2):
        s.add(
            z3.Or(
                *[
                    z3.And(dy[(c1, y)] > 1, dy[(c2, y)] > 1)
                    for y in range(ny)
                    if y not in (c1, c2)
                ]
            )
        )

    for x in range(nx):
        for y in range(ny):
            s.add(z3.Or(*[dx[(x, cx)] + dy[(y, cy)] <= 1 for cx, cy in centers]))

    return s.check() == z3.unsat


def main() -> int:
    t_total = time.time()
    for nx in (4, 5, 6):
        for ny in (4, 5, 6):
            t0 = time.time()
            pats = canonical_center_patterns(nx, ny, 5)
            for pat in pats:
                assert check_pattern_unsat(nx, ny, pat), f"SAT found for ({nx},{ny}) {pat}"
            print(f"[UNSAT] ({nx}, {ny}): all {len(pats)} center patterns excluded ({time.time() - t0:.2f}s)")
    print(f"ALL 9 PAIRS IN {{4,5,6}} x {{4,5,6}} VERIFIED UNSAT ({time.time() - t_total:.2f}s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
