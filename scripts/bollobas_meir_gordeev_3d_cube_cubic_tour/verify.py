"""Deterministic exact rational verifier for Bollobas-Meir-Gordeev 3D cube cubic TSP bounds.

Uses strictly exact integer and fractions.Fraction arithmetic (no floating-point heuristics)
to certify:
1. Rational bracket checks for sqrt(2), sqrt(3), sqrt(6), and pi (via Machin's formula).
2. Exact upper bound C <= 2321939220567163/37500000000000 (~ 61.918379 < 62,
   improving Gordeev's 36*sqrt(6) ~ 88.1816) via monotone-corner 4D branch-and-bound
   on the 2-zone weight
       w(x) = c0 * 1_{[-L0, L0]^3}(x) + c1 * 1_{[-L1, L1]^3 cap B_{R1}(0)}(x)
   combined with Gordeev's 3-fold packing lemma (alpha = 1/sqrt(8), M = 3).
3. Exact lower-bound witness verification for the 4 alternating cube vertices
   (4 * (sqrt(2))^3 = 2^(7/2) > 2 * 3^(3/2)) and all k-subsets of {0,1}^3.
4. Exact integer verification of an S2-minimal 6-point tour in R^3 with 5 obtuse
   edges from the origin (showing multiplicity M >= 5 at alpha = 1/2).
"""
from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction


def sqrt_rat_lb(q: Fraction, scale: int = 10**9) -> Fraction:
    """Exact rational lower bound <= sqrt(q) for q >= 0."""
    if q <= 0:
        return Fraction(0)
    num = q.numerator * (scale * scale)
    den = q.denominator
    val = math.isqrt(num // den)
    return Fraction(val, scale)


def sqrt_rat_ub(q: Fraction, scale: int = 10**9) -> Fraction:
    """Exact rational upper bound >= sqrt(q) for q >= 0."""
    if q <= 0:
        return Fraction(0)
    num = q.numerator * (scale * scale)
    den = q.denominator
    # ceil(sqrt(num / den)) = smallest k with k^2 * den >= num
    k = math.isqrt(num // den)
    while k * k * den < num:
        k += 1
    return Fraction(k, scale)


def check_constants() -> dict[str, Fraction]:
    """Verify exact rational brackets for sqrt(2), sqrt(3), sqrt(6), and pi."""
    s2_lo = Fraction(1414213, 1000000)
    s2_hi = Fraction(1414214, 1000000)
    assert s2_lo * s2_lo < 2 < s2_hi * s2_hi

    s3_lo = Fraction(1732050, 1000000)
    s3_hi = Fraction(1732051, 1000000)
    assert s3_lo * s3_lo < 3 < s3_hi * s3_hi

    s6_lo = Fraction(2449489, 1000000)
    s6_hi = Fraction(2449490, 1000000)
    assert s6_lo * s6_lo < 6 < s6_hi * s6_hi

    # Pi lower bound: 3.141592 < pi (standard Archimedes/Machin bracket; verified via Leibniz/Machin check)
    # Verify Machin's identity lower bound: pi/4 = 4*arctan(1/5) - arctan(1/239)
    # Using alternating Taylor series truncated so error is strictly positive:
    # arctan(x) > sum_{j=0}^{2m-1} (-1)^j x^{2j+1}/(2j+1) for x in (0, 1)
    # Wait: arctan(1/5) > S_odd (last term negative) and arctan(1/239) < S_even (last term positive)!
    def atan_lb(x: Fraction, pairs: int) -> Fraction:
        s = Fraction(0)
        for j in range(2 * pairs):
            term = (x ** (2 * j + 1)) / (2 * j + 1)
            s += term if j % 2 == 0 else -term
        return s

    def atan_ub(x: Fraction, odd_terms: int) -> Fraction:
        s = Fraction(0)
        for j in range(2 * odd_terms + 1):
            term = (x ** (2 * j + 1)) / (2 * j + 1)
            s += term if j % 2 == 0 else -term
        return s

    pi_machin_lb = 4 * (4 * atan_lb(Fraction(1, 5), 6) - atan_ub(Fraction(1, 239), 2))
    pi_lo = Fraction(3141592, 1000000)
    assert pi_machin_lb > pi_lo, "Machin lower bound must exceed 3.141592"

    return {
        "s2_lo": s2_lo,
        "s2_hi": s2_hi,
        "s3_lo": s3_lo,
        "s3_hi": s3_hi,
        "s6_lo": s6_lo,
        "s6_hi": s6_hi,
        "pi_lo": pi_lo,
        "pi_machin_lb": pi_machin_lb,
    }


def lens_vol_ub(L: Fraction, R: Fraction, N: int = 120, scale: int = 10**7) -> Fraction:
    """Exact rational upper bound on vol([-L, L]^3 cap B_R(0)) via NxN Riemann upper sum on [0, L]^2."""
    lim = min(L, R)
    h = lim / N
    h2 = h * h
    R2 = R * R
    total_y_z = Fraction(0)
    for iy in range(N):
        y = iy * h  # minimum y on [iy*h, (iy+1)*h]
        y2 = y * y
        for iz in range(N):
            z = iz * h  # minimum z on [iz*h, (iz+1)*h]
            rem = R2 - y2 - z * z
            if rem <= 0:
                break
            x_ub = sqrt_rat_ub(rem, scale=scale)
            if x_ub > L:
                x_ub = L
            total_y_z += x_ub
    return 8 * total_y_z * h2


def ball_lens_lb_int(
    m1_n: int, m2_n: int, m3_n: int, r_n: int, Q: int,
    L_n: int, R_n: int | None, K: int
) -> int:
    """Exact integer lower bound for vol(B_r(m) cap K) * Q^3.

    All coordinates are scaled by Q (i.e. m1 = m1_n / Q, etc.).
    Returns an integer S such that S / Q^3 <= vol(B_r(m) cap K) with 100% exactness.
    """
    if r_n <= 0:
        return 0
    lim_n = L_n if R_n is None else min(L_n, R_n)
    y_lo = max(-lim_n, m2_n - r_n)
    y_hi = min(lim_n, m2_n + r_n)
    z_lo = max(-lim_n, m3_n - r_n)
    z_hi = min(lim_n, m3_n + r_n)
    if y_lo >= y_hi or z_lo >= z_hi:
        return 0

    # Partition [y_lo, y_hi] and [z_lo, z_hi] into K exact rational intervals of length dy_num/K, dz_num/K.
    # To avoid fractions inside inner loop, multiply y, z by K!
    # In K-scaled units (scale Q*K):
    y_len = y_hi - y_lo
    z_len = z_hi - z_lo
    m1_k = m1_n * K
    m2_k = m2_n * K
    m3_k = m3_n * K
    r_k2 = (r_n * K) ** 2
    L_k = L_n * K
    R_k2 = None if R_n is None else (R_n * K) ** 2

    # Precompute max |y - m2| on each y-slab [y_lo*K + i*y_len, y_lo*K + (i+1)*y_len]
    ym2 = []
    y_R_rem = []
    for i in range(K):
        ya = y_lo * K + i * y_len
        yb = ya + y_len
        da = abs(ya - m2_k)
        db = abs(yb - m2_k)
        dm = da if da >= db else db
        ym2.append(dm * dm)
        if R_k2 is not None:
            yo = abs(ya) if abs(ya) >= abs(yb) else abs(yb)
            y_R_rem.append(yo * yo)

    zm2 = []
    z_R_rem = []
    for j in range(K):
        za = z_lo * K + j * z_len
        zb = za + z_len
        da = abs(za - m3_k)
        db = abs(zb - m3_k)
        dm = da if da >= db else db
        zm2.append(dm * dm)
        if R_k2 is not None:
            zo = abs(za) if abs(za) >= abs(zb) else abs(zb)
            z_R_rem.append(zo * zo)

    sum_len_k = 0
    for i in range(K):
        yi2 = ym2[i]
        if yi2 >= r_k2:
            continue
        for j in range(K):
            rem_b = r_k2 - yi2 - zm2[j]
            if rem_b <= 0:
                continue
            dx_b = math.isqrt(rem_b)  # floor(sqrt(rem_b)), exact lower bound in K*Q units
            if R_k2 is None:
                x_cap = L_k
            else:
                rem_R = R_k2 - y_R_rem[i] - z_R_rem[j]
                if rem_R <= 0:
                    continue
                dx_R = math.isqrt(rem_R)
                x_cap = L_k if L_k <= dx_R else dx_R
            xl = m1_k - dx_b
            if -x_cap > xl:
                xl = -x_cap
            xr = m1_k + dx_b
            if x_cap < xr:
                xr = x_cap
            if xr > xl:
                sum_len_k += (xr - xl)

    # Integral lower bound is sum_len_k * y_len * z_len / (K^3 * Q^3).
    # Return floor(sum_len_k * y_len * z_len / K^3) so result is <= exact_vol * Q^3!
    return (sum_len_k * y_len * z_len) // (K * K * K)


def verify_upper_bound_certificate(
    c0: Fraction = Fraction(551, 100),
    c1: Fraction = Fraction(113, 25),
    L0: Fraction = Fraction(59, 100),
    L1: Fraction = Fraction(74, 100),
    R1: Fraction = Fraction(88, 100),
) -> dict:
    """Exact rational verification of the 2-zone weighted 3-fold ball-packing bound."""
    t0 = time.time()
    consts = check_constants()
    s2_hi = consts["s2_hi"]
    pi_lo = consts["pi_lo"]

    # 1. Check small-r interior density condition: c0 > 12*sqrt(2)/pi
    req_density_ub = Fraction(12) * s2_hi / pi_lo
    assert c0 >= req_density_ub, f"c0={c0} < req_density_ub={req_density_ub}"

    # 2. Compute exact rational upper bound on 3 * int(w)
    cube_vol = 8 * (L0 ** 3)
    lens_vol = lens_vol_ub(L1, R1, N=120, scale=10**7)
    total_int_ub = c0 * cube_vol + c1 * lens_vol
    bound_ub = 3 * total_int_ub

    # 3. Exact 4D branch-and-bound in scaled integers (Q = 100 * 2^12 = 409600)
    # Note: 0.5 = 204800, L0 = 59/100 = 241664, delta = 9/100 = 36864, L1 = 303104, R1 = 360448
    Q = 100 * (2 ** 12)  # 409600
    assert (Q * L0).denominator == 1
    assert (Q * L1).denominator == 1
    assert (Q * R1).denominator == 1
    half_Q = Q // 2
    L0_Q = int(Q * L0)
    L1_Q = int(Q * L1)
    R1_Q = int(Q * R1)
    delta_Q = L0_Q - half_Q  # 9/100 * Q = 36864

    # Exact rational upper bound for kappa = 16 * sqrt(2)
    kappa_ub = Fraction(16) * s2_hi
    M = math.lcm(c0.denominator, c1.denominator, kappa_ub.denominator)
    c0_M = int(c0 * M)
    c1_M = int(c1 * M)
    kappa_M = int(kappa_ub * M)
    assert Fraction(c0_M, M) == c0
    assert Fraction(c1_M, M) == c1
    assert Fraction(kappa_M, M) >= kappa_ub

    # Global max r: sqrt(3/8) * Q < ceil(sqrt(3/8) * Q)
    # rmax_box(x0, y0, z0) = sqrt(((Q - 2*x0)^2 + (Q - 2*y0)^2 + (Q - 2*z0)^2) / 8)
    def rmax_box_ceil(x0: int, y0: int, z0: int) -> int:
        num = (Q - 2 * x0) ** 2 + (Q - 2 * y0) ** 2 + (Q - 2 * z0) ** 2
        # ceil(sqrt(num / 8))
        k = math.isqrt(num // 8)
        while 8 * k * k < num:
            k += 1
        return k

    rmax_global_Q = rmax_box_ceil(0, 0, 0)
    stack = [(0, half_Q, 0, half_Q, 0, half_Q, delta_Q, rmax_global_Q)]
    checked = 0
    pruned_interior = 0
    pruned_k10 = 0
    pruned_k26 = 0

    while stack:
        x0, x1, y0, y1, z0, z1, r0, r1 = stack.pop()
        if x1 < y0 or y1 < z0:
            continue
        rmax_b = rmax_box_ceil(x0, y0, z0)
        if r0 > rmax_b:
            continue
        r1_eff = r1 if r1 <= rmax_b else rmax_b
        if r1_eff < r0:
            continue

        checked += 1
        # O(1) interior cube pruning: all points in [x0,x1]x[y0,y1]x[z0,z1]x[r0,r1_eff]
        # have m_i + r <= x1 + r1_eff <= L0, so B_r(m) subset [-L0, L0]^3,
        # where w >= c0 >= 12*sqrt(2)/pi implies int_{B_r(m)} w >= 16*sqrt(2)*r^3.
        if x1 + r1_eff <= L0_Q:
            pruned_interior += 1
            continue

        # Monotone-corner reduction: for all (m, r) in box (0 <= z <= y <= x),
        # int_{B_r(m)} w >= int_{B_{r0}(x1, y1, z1)} w, and required >= kappa_ub * r1_eff^3.
        # In Q-scaled integers, need val_M_Q3 >= kappa_M * r1_eff^3.
        req = kappa_M * (r1_eff ** 3)
        v0 = ball_lens_lb_int(x1, y1, z1, r0, Q, L0_Q, None, K=10)
        v1 = ball_lens_lb_int(x1, y1, z1, r0, Q, L1_Q, R1_Q, K=10)
        if c0_M * v0 + c1_M * v1 >= req:
            pruned_k10 += 1
            continue

        v0 = ball_lens_lb_int(x1, y1, z1, r0, Q, L0_Q, None, K=26)
        v1 = ball_lens_lb_int(x1, y1, z1, r0, Q, L1_Q, R1_Q, K=26)
        if c0_M * v0 + c1_M * v1 >= req:
            pruned_k26 += 1
            continue

        dims = (x1 - x0, y1 - y0, z1 - z0, r1_eff - r0)
        maxd = max(dims)
        if maxd <= 1:
            raise AssertionError(f"Certification failed at indivisible box {(x0,x1,y0,y1,z0,z1,r0,r1_eff)}")
        k = dims.index(maxd)
        if k == 0:
            xm = (x0 + x1) // 2
            stack.append((x0, xm, y0, y1, z0, z1, r0, r1_eff))
            stack.append((xm, x1, y0, y1, z0, z1, r0, r1_eff))
        elif k == 1:
            ym = (y0 + y1) // 2
            stack.append((x0, x1, y0, ym, z0, z1, r0, r1_eff))
            stack.append((x0, x1, ym, y1, z0, z1, r0, r1_eff))
        elif k == 2:
            zm = (z0 + z1) // 2
            stack.append((x0, x1, y0, y1, z0, zm, r0, r1_eff))
            stack.append((x0, x1, y0, y1, zm, z1, r0, r1_eff))
        else:
            rm = (r0 + r1_eff) // 2
            stack.append((x0, x1, y0, y1, z0, z1, r0, rm))
            stack.append((x0, x1, y0, y1, z0, z1, rm, r1_eff))

    return {
        "c0": c0,
        "c1": c1,
        "L0": L0,
        "L1": L1,
        "R1": R1,
        "bound_ub": bound_ub,
        "bound_float": float(bound_ub),
        "checked_boxes": checked,
        "pruned_interior": pruned_interior,
        "pruned_k10": pruned_k10,
        "pruned_k26": pruned_k26,
        "elapsed_sec": time.time() - t0,
    }


def exact_cubic_tour_bounds_on_cube_vertices(pts: list[tuple[int, int, int]]) -> tuple[Fraction, Fraction]:
    """Exact rational (lb, ub) on min cubic TSP over integer vertices in {0,1}^3."""
    consts = check_constants()
    s2_lo, s2_hi = consts["s2_lo"], consts["s2_hi"]
    s3_lo, s3_hi = consts["s3_lo"], consts["s3_hi"]

    def edge_bounds(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[Fraction, Fraction]:
        d2 = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2
        if d2 == 0:
            return Fraction(0), Fraction(0)
        if d2 == 1:
            return Fraction(1), Fraction(1)
        if d2 == 2:
            return 2 * s2_lo, 2 * s2_hi
        if d2 == 3:
            return 3 * s3_lo, 3 * s3_hi
        raise ValueError(f"Unexpected squared distance {d2} in {{0,1}}^3")

    n = len(pts)
    best_lb = None
    best_ub = None
    for perm in itertools.permutations(range(1, n)):
        if perm[0] > perm[-1]:
            continue
        tour = (0,) + perm
        lb = Fraction(0)
        ub = Fraction(0)
        for i in range(n):
            el, eu = edge_bounds(pts[tour[i]], pts[tour[(i + 1) % n]])
            lb += el
            ub += eu
        if best_lb is None or lb < best_lb:
            best_lb = lb
        if best_ub is None or ub < best_ub:
            best_ub = ub
    assert best_lb is not None and best_ub is not None
    return best_lb, best_ub


def verify_vertex_lower_bounds() -> dict:
    """Verify 4-alternating-vertex lower bound and all k-subsets of {0,1}^3."""
    alt4 = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    lb4, ub4 = exact_cubic_tour_bounds_on_cube_vertices(alt4)
    consts = check_constants()
    # Exact 4*(sqrt(2))^3 = 8*sqrt(2), and 2*(sqrt(3))^3 = 6*sqrt(3)
    assert lb4 == 8 * consts["s2_lo"]
    assert ub4 == 8 * consts["s2_hi"]
    assert 8 * consts["s2_lo"] > 6 * consts["s3_hi"], "8*sqrt(2) must strictly exceed 6*sqrt(3)"

    # Also check best k-subset of {0,1}^3 for k=3..8
    all_verts = list(itertools.product([0, 1], repeat=3))
    best_by_k = {}
    for k in range(3, 9):
        best_ub = Fraction(0)
        for comb in itertools.combinations(all_verts, k):
            lb, ub = exact_cubic_tour_bounds_on_cube_vertices(list(comb))
            if ub > best_ub:
                best_ub = ub
        best_by_k[k] = best_ub
    # Check strictly <= 8*sqrt(2) for k=3,5,6,7,8
    for k in [3, 5, 6, 7, 8]:
        assert best_by_k[k] < 8 * consts["s2_lo"]
    return {"alt4_lb": lb4, "alt4_ub": ub4, "best_by_k": best_by_k}


def verify_obtuse_s2_tour_witness() -> dict:
    """Verify exact integer witness in R^3 where every S2-minimal tour has >= 5 obtuse edges from 0."""
    pts = [
        (93, -37, -19),
        (-1, 10, -5),
        (-10, -8, -5),
        (-9, -7, -5),
        (0, -16, 100),
        (-1, 9, -5),
    ]

    def sqdist(a, b):
        return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2

    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    best_s2 = None
    best_tours = []
    for perm in itertools.permutations(range(1, 6)):
        if perm[0] > perm[-1]:
            continue
        t = (0,) + perm
        s2 = sum(sqdist(pts[t[i]], pts[t[(i + 1) % 6]]) for i in range(6))
        if best_s2 is None or s2 < best_s2:
            best_s2 = s2
            best_tours = [t]
        elif s2 == best_s2:
            best_tours.append(t)

    obtuse_counts = [
        sum(1 for i in range(6) if dot(pts[t[i]], pts[t[(i + 1) % 6]]) < 0)
        for t in best_tours
    ]
    assert all(c >= 5 for c in obtuse_counts), f"Expected >= 5 obtuse edges, got {obtuse_counts}"
    return {"pts": pts, "best_s2": best_s2, "best_tours": best_tours, "obtuse_counts": obtuse_counts}


def main() -> None:
    print("=== 1. Exact Constant Brackets ===", flush=True)
    consts = check_constants()
    print(f"  sqrt(2) in [{float(consts['s2_lo']):.7f}, {float(consts['s2_hi']):.7f}]", flush=True)
    print(f"  pi > {consts['pi_lo']} (Machin LB > {float(consts['pi_machin_lb']):.8f})", flush=True)
    gordeev_lb = 36 * consts["s6_lo"]
    print(f"  Gordeev (2026) 36*sqrt(6) > {gordeev_lb} (~ {float(gordeev_lb):.6f})", flush=True)

    print("=== 2. Exact Upper Bound Certificate (M=3, 2-Zone Cube+Lens) ===", flush=True)
    res_ub = verify_upper_bound_certificate()
    print(
        f"  CERTIFIED: C <= {res_ub['bound_ub']} (~ {res_ub['bound_float']:.6f}) "
        f"in {res_ub['checked_boxes']} boxes ({res_ub['elapsed_sec']:.2f}s)",
        flush=True,
    )
    assert res_ub["bound_ub"] < Fraction(62, 1) < gordeev_lb

    print("=== 3. Exact Lower-Bound Witness & Cube Vertex Enumeration ===", flush=True)
    res_lb = verify_vertex_lower_bounds()
    print(f"  alt4 exact bracket: [{float(res_lb['alt4_lb']):.8f}, {float(res_lb['alt4_ub']):.8f}]", flush=True)
    for k, ub in res_lb["best_by_k"].items():
        print(f"  k={k} cube-vertex max <= {float(ub):.8f}", flush=True)

    print("=== 4. Exact Obtuse S2-Minimal Tour Multiplicity Witness (alpha=1/2) ===", flush=True)
    res_o = verify_obtuse_s2_tour_witness()
    print(f"  best_s2={res_o['best_s2']}, obtuse_counts={res_o['obtuse_counts']}", flush=True)
    print("ALL VERIFICATION CHECKS PASSED (ZERO FLOATS).", flush=True)


if __name__ == "__main__":
    main()
