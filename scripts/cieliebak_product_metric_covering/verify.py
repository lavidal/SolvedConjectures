"""Exact deterministic verifier for the disproof of Conjecture 1.1 of arXiv:2611.15599
and the positive (2, 2) -> >= 4 theorem.

Zero floating-point arithmetic is used: every check runs in exact integer (`int`)
or exact rational (`fractions.Fraction`) arithmetic.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import sys
from typing import Sequence


def check_metric_axioms(mat: Sequence[Sequence[Fraction]], name: str) -> None:
    """Verify exact metric space axioms: zero diagonal, positivity off-diagonal,
    symmetry, and triangle inequality."""
    n = len(mat)
    assert n >= 1, f"{name}: empty space"
    for i in range(n):
        assert len(mat[i]) == n, f"{name}: non-square row {i}"
        assert mat[i][i] == 0, f"{name}: nonzero self-distance at {i}: {mat[i][i]}"
        for j in range(n):
            assert mat[i][j] == mat[j][i], f"{name}: asymmetry at ({i}, {j})"
            if i != j:
                assert mat[i][j] > 0, f"{name}: non-positive off-diag at ({i}, {j})"
    for i, j, k in itertools.product(range(n), repeat=3):
        assert mat[i][k] <= mat[i][j] + mat[j][k], (
            f"{name}: triangle inequality failed at ({i}, {j}, {k}): "
            f"{mat[i][k]} > {mat[i][j]} + {mat[j][k]}"
        )


def exact_covering_number(
    mat: Sequence[Sequence[Fraction]], r: Fraction
) -> tuple[int, tuple[int, ...]]:
    """Compute exact covering number cov(X, d, r) by exhaustive subset search."""
    n = len(mat)
    for k in range(1, n + 1):
        for centers in itertools.combinations(range(n), k):
            if all(any(mat[x][c] <= r for c in centers) for x in range(n)):
                return k, centers
    raise AssertionError("unreachable for finite nonempty space")


def product_d1_matrix(
    dx: Sequence[Sequence[Fraction]], dy: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    """Construct the exact d_1 distance matrix on X x Y."""
    nx, ny = len(dx), len(dy)
    pts = [(x, y) for x in range(nx) for y in range(ny)]
    m = len(pts)
    return [
        [dx[pts[a][0]][pts[b][0]] + dy[pts[a][1]][pts[b][1]] for b in range(m)]
        for a in range(m)
    ]


def product_dinf_matrix(
    dx: Sequence[Sequence[Fraction]], dy: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    """Construct the exact d_inf distance matrix on X x Y."""
    nx, ny = len(dx), len(dy)
    pts = [(x, y) for x in range(nx) for y in range(ny)]
    m = len(pts)
    return [
        [max(dx[pts[a][0]][pts[b][0]], dy[pts[a][1]][pts[b][1]]) for b in range(m)]
        for a in range(m)
    ]


def circle_metric(points: Sequence[int], circumference: int, scale: Fraction = Fraction(1)) -> list[list[Fraction]]:
    """Exact arc-length metric on a subset of R / (circumference * Z)."""
    n = len(points)
    mat: list[list[Fraction]] = []
    for i in range(n):
        row: list[Fraction] = []
        for j in range(n):
            diff = abs(points[i] - points[j]) % circumference
            arc = min(diff, circumference - diff)
            row.append(Fraction(arc) * scale)
        mat.append(row)
    return mat


def is_covered_d1(
    dx: Sequence[Sequence[Fraction]],
    dy: Sequence[Sequence[Fraction]],
    centers: Sequence[tuple[int, int]],
    r: Fraction,
) -> bool:
    """Return True iff every (x, y) is within d_1-distance <= r of some center."""
    nx, ny = len(dx), len(dy)
    return all(
        any(dx[x][cx] + dy[y][cy] <= r for cx, cy in centers)
        for x in range(nx)
        for y in range(ny)
    )


def verify_minimal_circle_counterexample() -> dict[str, object]:
    """Verify X4 subset of R/12Z, Y7 subset of R/23Z at r=5 (and normalized r=1)."""
    X4_pts = [0, 2, 6, 8]
    Y7_pts = [3, 14, 8, 20, 15, 9, 0]  # {0, 3, 8, 9, 14, 15, 20} mod 23
    dx = circle_metric(X4_pts, 12)
    dy = circle_metric(Y7_pts, 23)
    check_metric_axioms(dx, "X4(R/12Z)")
    check_metric_axioms(dy, "Y7(R/23Z)")

    r5 = Fraction(5)
    cx, x_wit = exact_covering_number(dx, r5)
    cy, y_wit = exact_covering_number(dy, r5)
    assert cx == 2, f"Expected cov(X4, 5)=2, got {cx}"
    assert cy == 3, f"Expected cov(Y7, 5)=3, got {cy}"

    # Verify exact cov(X4 x Y7, d_1, 5) == 5 by checking all 20,475 4-subsets fail
    d1 = product_d1_matrix(dx, dy)
    check_metric_axioms(d1, "X4 x Y7 (d_1)")
    cov_prod, prod_wit_idx = exact_covering_number(d1, r5)
    assert cov_prod == 5, f"Expected cov(X4 x Y7, d_1, 5)=5, got {cov_prod}"
    prod_wit = [(idx // 7, idx % 7) for idx in prod_wit_idx]
    explicit_centers = [(0, 0), (0, 1), (2, 2), (3, 3), (1, 4)]
    assert is_covered_d1(dx, dy, explicit_centers, r5)

    # Negative control: dropping any single center leaves uncovered pairs
    for i in range(len(explicit_centers)):
        reduced = explicit_centers[:i] + explicit_centers[i + 1 :]
        assert not is_covered_d1(dx, dy, reduced, r5), f"Center {i} was redundant!"

    # Also verify normalized r = 1 version (distances divided by 5)
    dx_1 = circle_metric(X4_pts, 12, Fraction(1, 5))
    dy_1 = circle_metric(Y7_pts, 23, Fraction(1, 5))
    check_metric_axioms(dx_1, "X4(r=1)")
    check_metric_axioms(dy_1, "Y7(r=1)")
    assert exact_covering_number(dx_1, Fraction(1))[0] == 2
    assert exact_covering_number(dy_1, Fraction(1))[0] == 3
    assert is_covered_d1(dx_1, dy_1, explicit_centers, Fraction(1))

    # Negative control: d_inf has cov <= 6 (and check exact value >= 4)
    dinf = product_dinf_matrix(dx, dy)
    cov_inf, _ = exact_covering_number(dinf, r5)
    assert 4 <= cov_inf <= 6

    # Negative control: 3-point tree subset {0, 3, 9} c R (distances 3, 6, 9) has cov=2 and cov(T3 x Y7, d_1, 5) >= 6
    T3 = circle_metric([0, 3, 9], 24)
    check_metric_axioms(T3, "T3(R/24Z)")
    assert exact_covering_number(T3, r5)[0] == 2
    d1_tree = product_d1_matrix(T3, dy)
    cov_tree, _ = exact_covering_number(d1_tree, r5)
    assert cov_tree >= 6, f"Tree product violated bound: {cov_tree}"

    # Negative control: X4 x X4 has cov(X4 x X4, d_1, 5) >= 4 (Theorem A)
    d1_xx = product_d1_matrix(dx, dx)
    cov_xx, _ = exact_covering_number(d1_xx, r5)
    assert cov_xx >= 4, f"Theorem A violated on X4 x X4: {cov_xx}"

    return {
        "cov_X4": cx,
        "cov_Y7": cy,
        "cov_prod_d1": cov_prod,
        "cov_prod_dinf": cov_inf,
        "cov_T3_Y7": cov_tree,
        "cov_X4_X4": cov_xx,
        "witness_centers": [(X4_pts[x], Y7_pts[y]) for x, y in explicit_centers],
        "first_exhaustive_witness": [(X4_pts[x], Y7_pts[y]) for x, y in prod_wit],
    }


def verify_strict_margin_counterexample() -> dict[str, object]:
    """Verify strict-margin (eps = 1/11) 4x7 circle-embedded counterexample
    (2/11)*X4 c R/(24/11)Z and (2/11)*Y7 c R/(46/11)Z at r=1, plus delta=1/33 interval thickening."""
    X4_pts = [0, 2, 6, 8]
    Y7_pts = [3, 14, 8, 20, 15, 9, 0]
    scale = Fraction(2, 11)
    dx = circle_metric(X4_pts, 12, scale)
    dy = circle_metric(Y7_pts, 23, scale)
    check_metric_axioms(dx, "X4_circle_margin")
    check_metric_axioms(dy, "Y7_circle_margin")

    # Every 1-ball in X misses some point by >= 12/11 = 1 + 1/11
    for c in range(4):
        assert any(dx[c][x] >= Fraction(12, 11) for x in range(4))
    assert exact_covering_number(dx, Fraction(1))[0] == 2

    # Every 2-subset in Y misses some point by >= 12/11 = 1 + 1/11
    for c1, c2 in itertools.combinations(range(7), 2):
        assert any(
            dy[c1][y] >= Fraction(12, 11) and dy[c2][y] >= Fraction(12, 11)
            for y in range(7)
        )
    assert exact_covering_number(dy, Fraction(1))[0] == 3

    centers = [(0, 0), (0, 1), (2, 2), (3, 3), (1, 4)]
    # Every (x, y) is covered with d_1 <= 10/11 = 1 - 1/11
    for x in range(4):
        for y in range(7):
            assert any(dx[x][cx] + dy[y][cy] <= Fraction(10, 11) for cx, cy in centers)

    # Verify delta = 1/33 closed-interval thickening [z - delta, z + delta] stays disjoint
    # and preserves cov(M_X, 1) = 2, cov(M_Y, 1) = 3, cov(M_X x M_Y, d_1, 1) <= 5
    delta = Fraction(1, 33)
    min_sep_x = min(dx[i][j] for i in range(4) for j in range(i + 1, 4))
    min_sep_y = min(dy[i][j] for i in range(7) for j in range(i + 1, 7))
    assert 2 * delta < min_sep_x and 2 * delta < min_sep_y
    assert Fraction(12, 11) - delta > Fraction(1)
    assert Fraction(10, 11) + 2 * delta < Fraction(1)

    return {
        "margin": Fraction(1, 11),
        "cover_radius": Fraction(10, 11),
        "uncovered_min": Fraction(12, 11),
        "thickening_delta": delta,
        "thickened_cover_max": Fraction(10, 11) + 2 * delta,
        "thickened_uncov_min": Fraction(12, 11) - delta,
    }


def verify_ratio_3_4_counterexample() -> dict[str, object]:
    """Verify the 6x10 counterexample with cov(X)=2, cov(Y)=4, cov(X x Y, d_1) <= 6 (ratio 3/4)."""
    X_raw = [
        [0, 45, 53, 48, 8, 5],
        [45, 0, 8, 3, 53, 50],
        [53, 8, 0, 5, 45, 48],
        [48, 3, 5, 0, 50, 53],
        [8, 53, 45, 50, 0, 3],
        [5, 50, 48, 53, 3, 0],
    ]
    Y_raw = [
        [0, 53, 53, 49, 7, 53, 53, 53, 47, 53],
        [53, 0, 6, 95, 53, 53, 99, 53, 93, 49],
        [53, 6, 0, 101, 53, 49, 97, 47, 99, 53],
        [49, 95, 101, 0, 53, 52, 4, 54, 2, 53],
        [7, 53, 53, 53, 0, 53, 49, 53, 53, 53],
        [53, 53, 49, 52, 53, 0, 53, 2, 53, 4],
        [53, 99, 97, 4, 49, 53, 0, 53, 6, 57],
        [53, 53, 47, 54, 53, 2, 53, 0, 55, 6],
        [47, 93, 99, 2, 53, 53, 6, 55, 0, 55],
        [53, 49, 53, 53, 53, 4, 57, 6, 55, 0],
    ]
    dx = [[Fraction(v, 52) for v in row] for row in X_raw]
    dy = [[Fraction(v, 52) for v in row] for row in Y_raw]
    check_metric_axioms(dx, "X6_ratio34")
    check_metric_axioms(dy, "Y10_ratio34")

    cx, _ = exact_covering_number(dx, Fraction(1))
    cy, _ = exact_covering_number(dy, Fraction(1))
    assert cx == 2, f"Expected cov(X6)=2, got {cx}"
    assert cy == 4, f"Expected cov(Y10)=4, got {cy}"

    centers = [(t, t) for t in range(6)]
    assert is_covered_d1(dx, dy, centers, Fraction(1))
    return {"cov_X": cx, "cov_Y": cy, "upper_prod": 6, "ratio": Fraction(6, 8)}


def verify_euclidean_rect_counterexample() -> dict[str, object]:
    """Verify X = {(0,0),(10,0),(10,24),(0,24)} in (R^2, l_2) paired with 7-point metric Y at r=25."""
    pts = [(0, 0), (10, 0), (10, 24), (0, 24)]
    # Exact Euclidean distances via Pythagorean triple 10^2 + 24^2 = 26^2
    assert 10**2 + 24**2 == 26**2
    dx_int = [
        [0, 10, 26, 24],
        [10, 0, 24, 26],
        [26, 24, 0, 10],
        [24, 26, 10, 0],
    ]
    for i in range(4):
        for j in range(4):
            sq = (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2
            assert sq == dx_int[i][j] ** 2

    Y_raw = [
        [0, 26, 26, 25, 26, 26, 15],
        [26, 0, 1, 26, 26, 25, 37],
        [26, 1, 0, 26, 25, 26, 36],
        [25, 26, 26, 0, 26, 1, 37],
        [26, 26, 25, 26, 0, 27, 11],
        [26, 25, 26, 1, 27, 0, 38],
        [15, 37, 36, 37, 11, 38, 0],
    ]
    dx = [[Fraction(v) for v in row] for row in dx_int]
    dy = [[Fraction(v) for v in row] for row in Y_raw]
    check_metric_axioms(dx, "X_euclid_rect")
    check_metric_axioms(dy, "Y7_euclid_partner")

    r25 = Fraction(25)
    cx, _ = exact_covering_number(dx, r25)
    cy, _ = exact_covering_number(dy, r25)
    assert cx == 2 and cy == 3
    centers = [(0, 0), (0, 1), (1, 2), (2, 3), (3, 4)]
    assert is_covered_d1(dx, dy, centers, r25)
    return {"cov_X": cx, "cov_Y": cy, "upper_prod": 5}


def main() -> int:
    res1 = verify_minimal_circle_counterexample()
    print("[PASS] Minimal 4x7 circle counterexample:", res1)
    res2 = verify_strict_margin_counterexample()
    print("[PASS] Strict-margin 4x7 counterexample:", res2)
    res3 = verify_ratio_3_4_counterexample()
    print("[PASS] 6x10 ratio-3/4 counterexample:", res3)
    res4 = verify_euclidean_rect_counterexample()
    print("[PASS] Euclidean-rectangle 4x7 counterexample:", res4)
    print("ALL VERIFICATION CHECKS PASSED (ZERO FLOATS).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
