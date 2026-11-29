"""
Deterministic verification suite for Theorem 1 (Brazitikos-Pandis Conjecture `Conj1`, arXiv:2512.12254).

Combines:
1. Exact rational (`fractions.Fraction`) polynomial verification for all algebraic identities
   (integer moments k! * h_k, logarithmic derivative factorization of Phi_{n,q}(t), Q(1), Q'(1)).
2. High-precision (`mpmath`, dps=60) verification for all transcendental / real-exponent claims
   (Lemmas 1-5, Corollary 1, Theorem 1 across phase transitions, and 5 negative controls).
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Dict, List, Sequence
import mpmath as mp

MP_DPS = 60
mp.mp.dps = MP_DPS


# ---------------------------------------------------------------------------
# 1. Exact rational polynomial arithmetic (zero floating-point arithmetic)
# ---------------------------------------------------------------------------

Poly = List[Fraction]  # poly[i] is coefficient of t^i


def poly_trim(p: Poly) -> Poly:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] += c
    return poly_trim(res)


def poly_sub(a: Poly, b: Poly) -> Poly:
    return poly_add(a, [-c for c in b])


def poly_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def exact_chs_moment(a_fracs: Sequence[Fraction], k: int) -> Fraction:
    """Exact rational value of E[(sum a_i X_i)^k] = k! * h_k(a) for integer k >= 0."""
    h = [Fraction(0)] * (k + 1)
    h[0] = Fraction(1)
    for ai in a_fracs:
        for j in range(1, k + 1):
            h[j] += ai * h[j - 1]
    return math.factorial(k) * h[k]


def exact_rho_int(k: int, m: int) -> Fraction:
    """Exact rational rho(k, 2m) = (k+2m-1)! / ((k-1)! * k^m) for even integer q = 2m."""
    num = Fraction(math.factorial(k + 2 * m - 1))
    den = Fraction(math.factorial(k - 1)) * (Fraction(k) ** m)
    return num / den


def verify_exact_algebraic_identities() -> None:
    """Verify Lemma 5 polynomial factorization and exact integer-q bounds using Fraction only."""
    print("[1/7] Verifying exact rational algebraic identities (Fraction, zero floats)...", flush=True)
    # Verify N(t) = q(t-1)(-(n-1)t^2 + (q-2)t - 1) across rational (n, q)
    for n in [2, 3, 4, 5, 7, 10]:
        m = Fraction(n - 1)
        for q_num, q_den in [(5, 2), (7, 2), (17, 4), (5, 1), (21, 4), (8, 1), (31, 3)]:
            q = Fraction(q_num, q_den)
            # Factors in N(t):
            # A(t) = m t^2 + 1
            A: Poly = [Fraction(1), Fraction(0), m]
            # B(t) = (m+q) t^2 - q t + 1
            B: Poly = [Fraction(1), -q, m + q]
            # A'(t) = 2 m t, B'(t) = 2(m+q) t - q
            Ap: Poly = [Fraction(0), 2 * m]
            Bp: Poly = [-q, 2 * (m + q)]
            # N(t) = q * A * B - (q-2)/2 * t * A' * B - t * A * B'
            t_poly: Poly = [Fraction(0), Fraction(1)]
            term1 = poly_mul([q], poly_mul(A, B))
            term2 = poly_mul([(q - 2) / 2], poly_mul(t_poly, poly_mul(Ap, B)))
            term3 = poly_mul(t_poly, poly_mul(A, Bp))
            N_lhs = poly_sub(poly_sub(term1, term2), term3)

            # Factored form: q * (t - 1) * (-m t^2 + (q - 2) t - 1)
            Q: Poly = [Fraction(-1), q - 2, -m]
            t_minus_1: Poly = [Fraction(-1), Fraction(1)]
            N_rhs = poly_mul([q], poly_mul(t_minus_1, Q))
            assert N_lhs == N_rhs, f"Factorization mismatch for n={n}, q={q}: {N_lhs} != {N_rhs}"

            # Check Q(1) and Q'(1)
            Q_at_1 = sum(Q)
            Qp_at_1 = Q[1] + 2 * Q[2]
            assert Q_at_1 == q - n - 2
            assert Qp_at_1 == q - 2 * n
            if q <= n + 2:
                assert Q_at_1 <= 0 and Qp_at_1 <= 0

    # Verify exact integer even-q Theorem 1 on rational unit vectors (Pythagorean triples/quadruples)
    rational_unit_vecs = [
        [Fraction(3, 5), Fraction(4, 5)],
        [Fraction(5, 13), Fraction(12, 13)],
        [Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)],
        [Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5), Fraction(4, 5)],
    ]
    for a in rational_unit_vecs:
        assert sum(x * x for x in a) == Fraction(1)
        n = len(a)
        for m in [1, 2, 3, 4, 5]:
            val = exact_chs_moment(a, 2 * m)
            min_rho = min(exact_rho_int(k, m) for k in range(1, n + 1))
            assert val >= min_rho, f"Exact integer check failed for {a}, q={2*m}"
    print("    Passed exact rational polynomial & integer-moment checks.", flush=True)


# ---------------------------------------------------------------------------
# 2. High-precision (`mpmath`, dps=60) evaluators
# ---------------------------------------------------------------------------

def rho_mp(k: int, q: mp.mpf) -> mp.mpf:
    return mp.gamma(k + q) / (mp.gamma(k) * (mp.mpf(k) ** (q / 2)))


def moment_distinct_mp(a_vec: Sequence[mp.mpf], q: mp.mpf) -> mp.mpf:
    """
    Exact divided-difference formula for E[(sum a_i X_i)^q] when all a_i > 0 are pairwise distinct:
      E[(sum a_i X_i)^q] = Gamma(q + 1) * sum_i a_i^(n + q - 1) / prod_{j != i} (a_i - a_j).
    Evaluated at dps=60 so subtraction cancellation is negligible when knots are separated.
    """
    n = len(a_vec)
    total = mp.mpf(0)
    for i in range(n):
        denom = mp.mpf(1)
        for j in range(n):
            if i != j:
                denom *= (a_vec[i] - a_vec[j])
        total += (a_vec[i] ** (n + q - 1)) / denom
    return mp.gamma(q + 1) * total


def moment_tilted_laplace_mp(a_vec: Sequence[mp.mpf], q: mp.mpf) -> mp.mpf:
    """
    Independent exact 1D integral evaluation valid for ANY a_vec >= 0 (including repeated/zero weights)
    and any non-integer q > 0 (falls back to DP for integer q):
      Let k = floor(q), alpha = k + 1 - q in (0, 1).
      E[S^q] = (k+1)! / Gamma(alpha) * int_0^inf t^{alpha-1} prod_i (1+a_i t)^{-1} h_{k+1}(a_i/(1+a_i t)) dt.
    Substitution z = t^alpha = exp(s) on [-40, 15] or mp.quad on [0, inf] gives ~50-digit accuracy.
    """
    a = [mp.mpf(x) for x in a_vec if x > 0]
    if not a:
        return mp.mpf(0)
    if q == mp.floor(q):
        k = int(q)
        h = [mp.mpf(0)] * (k + 1)
        h[0] = mp.mpf(1)
        for ai in a:
            for j in range(1, k + 1):
                h[j] += ai * h[j - 1]
        return mp.gamma(k + 1) * h[k]
    k = int(mp.floor(q))
    alpha = k + 1 - q

    def integrand_u(u: mp.mpf) -> mp.mpf:
        # u in (0, 1), z = u / (1 - u), t = z**(1/alpha), dz = du / (1-u)^2
        if u <= 0 or u >= 1:
            return mp.mpf(0)
        z = u / (1 - u)
        t = z ** (1 / alpha)
        pref = mp.mpf(1)
        b = []
        for ai in a:
            d = 1 + ai * t
            pref /= d
            b.append(ai / d)
        h = [mp.mpf(0)] * (k + 2)
        h[0] = mp.mpf(1)
        for bi in b:
            for j in range(1, k + 2):
                h[j] += bi * h[j - 1]
        return pref * h[k + 1] / ((1 - u) ** 2)

    val = mp.quad(integrand_u, [0, mp.mpf('0.5'), 1])
    return mp.gamma(k + 2) / (alpha * mp.gamma(alpha)) * val


def moment_two_level_mp(n: int, q: mp.mpf, x: mp.mpf, y: mp.mpf, g1: int, g2: int) -> mp.mpf:
    """
    Exact Beta-Gamma integral for g1 copies of x and g2 copies of y (g1 + g2 = n):
      E[(x G1 + y G2)^q] = Gamma(n + q) / (Gamma(g1) * Gamma(g2)) * int_0^1 u^{g1-1} (1-u)^{g2-1} (x u + y(1-u))^q du.
    """
    assert g1 + g2 == n and g1 >= 1 and g2 >= 1
    pref = mp.gamma(n + q) / (mp.gamma(g1) * mp.gamma(g2))
    integral = mp.quad(lambda u: (u ** (g1 - 1)) * ((1 - u) ** (g2 - 1)) * ((x * u + y * (1 - u)) ** q), [0, 1])
    return pref * integral


def verify_cross_method_consistency() -> None:
    """Cross-validate divided difference, tilted Laplace integral, and Beta-Gamma integral."""
    print("[2/7] Cross-validating 3 independent moment evaluators at dps=60...", flush=True)
    a_distinct = [mp.mpf('0.7'), mp.mpf('0.5'), mp.mpf('0.4'), mp.mpf('0.31622776601683793319988935444327185337')]
    # Normalize exactly
    norm = mp.sqrt(sum(x * x for x in a_distinct))
    a_distinct = [x / norm for x in a_distinct]
    for q_str in ['0.4', '1.7', '2.5', '4.3', '5.31972235584', '7.87835291595']:
        q = mp.mpf(q_str)
        m_dd = moment_distinct_mp(a_distinct, q)
        m_tl = moment_tilted_laplace_mp(a_distinct, q)
        rel = abs(m_dd - m_tl) / m_dd
        assert rel < mp.mpf('1e-25'), f"Mismatch dd vs tl at q={q}: rel={rel}"

    # Also cross-validate Beta-Gamma vs tilted Laplace for (x, x, y)
    x = mp.mpf('0.6')
    y = mp.sqrt(1 - 2 * x * x)
    for q_str in ['2.7', '4.5', '6.3']:
        q = mp.mpf(q_str)
        m_bg = moment_two_level_mp(3, q, x, y, 2, 1)
        m_tl = moment_tilted_laplace_mp([x, x, y], q)
        rel = abs(m_bg - m_tl) / m_bg
        assert rel < mp.mpf('1e-25'), f"Mismatch bg vs tl at q={q}: rel={rel}"
    print("    Passed 3-way evaluator cross-validation (< 1e-25 rel diff).", flush=True)


# ---------------------------------------------------------------------------
# 3. Lemma-by-lemma verification
# ---------------------------------------------------------------------------

def verify_lemma_1() -> None:
    """Verify Lemma 1: strict concentration monotonicity for 0 < q <= 2."""
    print("[3/7] Verifying Lemma 1 (strict concentration monotonicity for 0 < q <= 2)...", flush=True)
    configs = [
        [mp.mpf('0.5'), mp.mpf('0.3'), mp.mpf('0.2')],
        [mp.mpf('0.4'), mp.mpf('0.4'), mp.mpf('0.1'), mp.mpf('0.1')],
    ]
    for x in configs:
        x_merged = [x[0] + x[1], mp.mpf(0)] + x[2:]
        a_orig = [mp.sqrt(xi) for xi in x]
        a_merged = [mp.sqrt(xi) for xi in x_merged]
        for q_str in ['0.25', '0.75', '1.0', '1.35', '1.85', '2.0']:
            q = mp.mpf(q_str)
            v_orig = moment_tilted_laplace_mp(a_orig, q)
            v_merged = moment_tilted_laplace_mp(a_merged, q)
            assert v_merged < v_orig, f"Lemma 1 failed for q={q}, x={x}"
            # Verify final collapse >= rho(1, q)
            assert v_orig > rho_mp(1, q)
    print("    Passed Lemma 1 across (0, 2].", flush=True)


def verify_lemmas_2_3_4() -> None:
    """Verify Lemmas 2, 3, 4: IBP derivatives, strict convexity phi'' > 0, negative spherical Hessian."""
    print("[4/7] Verifying Lemmas 2, 3, 4 (IBP, phi'' > 0, spherical Hessian < 0)...", flush=True)
    # Test Lemma 2(c) against numerical finite-difference / mp.diff on (0, inf)^3 for q in (2, 3) and q > 4
    a_base = [mp.mpf('0.7'), mp.mpf('0.55'), mp.mpf('0.45552167895721495')]
    norm = mp.sqrt(sum(v * v for v in a_base))
    a_base = [v / norm for v in a_base]

    for q_str in ['2.35', '4.6']:
        q = mp.mpf(q_str)
        # Check dF/da_0 == q * E[(S_a + a_0 E)^{q-1}]
        eps = mp.mpf('1e-12')
        a_plus = list(a_base)
        a_minus = list(a_base)
        a_plus[0] += eps
        a_minus[0] -= eps
        dF_num = (moment_distinct_mp(a_plus, q) - moment_distinct_mp(a_minus, q)) / (2 * eps)
        # Note S_a + a_0 E has weights [a_0, a_1, a_2, a_0] -> two copies of a_0! Use tilted Laplace.
        dF_ibp = q * moment_tilted_laplace_mp(a_base + [a_base[0]], q - 1)
        assert abs(dF_num - dF_ibp) / abs(dF_ibp) < mp.mpf('1e-15')

        # Check Lemma 3: phi''(u) > 0 for u > 0 (via direct Beta/Laplace finite diff of phi)
        F_val = moment_distinct_mp(a_base, q)
        phi = lambda u: moment_tilted_laplace_mp(a_base + [u], q - 1) - u * F_val
        for u_val in [mp.mpf('0.2'), mp.mpf('0.7')]:
            h = mp.mpf('1e-8')
            phi_pp = (phi(u_val + h) - 2 * phi(u_val) + phi(u_val - h)) / (h * h)
            assert phi_pp > 0, f"phi''({u_val}) not positive: {phi_pp}"

    # Test Lemma 4: find an actual two-level critical point (x, y, y) with x > y > 0 (which is a saddle/max,
    # NOT a min!) and verify that the spherical second derivative along e_1 - e_2 is strictly negative!
    # Wait: does (x, y, y) with x > y > 0 have a critical point for q=6? Let's test any (x, y, y) critical point
    # or check the exact Hessian formula at (x, y, y) directly!
    for q_str in ['2.4', '4.8', '6.5']:
        q = mp.mpf(q_str)
        # Pick x > y > 0 with x^2 + 2 y^2 = 1
        x = mp.mpf('0.8')
        y = mp.sqrt((1 - x * x) / 2)
        # Verify Lemma 2(c) second-derivative combination: d2F/da1^2 - 2 d2F/da1da2 + d2F/da2^2
        # == 2 q(q-1) E[(S_a + y E + y E')^{q-2}]
        h = mp.mpf('1e-8')
        f_00 = moment_tilted_laplace_mp([x, y, y], q)
        f_p0 = moment_tilted_laplace_mp([x, y + h, y], q)
        f_m0 = moment_tilted_laplace_mp([x, y - h, y], q)
        f_pp = moment_tilted_laplace_mp([x, y + h, y + h], q)
        f_pm = moment_tilted_laplace_mp([x, y + h, y - h], q)
        f_mp = moment_tilted_laplace_mp([x, y - h, y + h], q)
        f_mm = moment_tilted_laplace_mp([x, y - h, y - h], q)
        d2_11 = (f_p0 - 2 * f_00 + f_m0) / (h * h)
        d2_12 = (f_pp - f_pm - f_mp + f_mm) / (4 * h * h)
        lhs = 2 * d2_11 - 2 * d2_12
        rhs = 2 * q * (q - 1) * moment_tilted_laplace_mp([x, y, y, y, y], q - 2)
        assert abs(lhs - rhs) / rhs < mp.mpf('1e-10'), f"Hessian identity failed: {lhs} vs {rhs}"

        # Also check strict negativity of the gap E[(S + yE + yE')^{q-2} - (S + xE + yE')^{q-2}] < 0
        gap = moment_tilted_laplace_mp([x, y, y, y, y], q - 2) - moment_tilted_laplace_mp([x, y, y, x, y], q - 2)
        assert gap < 0, f"Expected negative Hessian gap, got {gap}"

        # Also check on a genuine critical point of (x, y, y) if one exists for q=6.5
        if q == mp.mpf('6.5'):
            def crit_eq(x_val: mp.mpf) -> mp.mpf:
                y_val = mp.sqrt((1 - x_val * x_val) / 2)
                d0 = moment_tilted_laplace_mp([x_val, y_val, y_val, x_val], q - 1) / x_val
                d1 = moment_tilted_laplace_mp([x_val, y_val, y_val, y_val], q - 1) / y_val
                return d0 - d1

            # Scan [0.60, 0.98] for a sign change so we never leave the real domain
            grid = [mp.mpf('0.60') + mp.mpf(i) * mp.mpf('0.02') for i in range(20)]
            vals = [crit_eq(g) for g in grid]
            found = False
            for idx in range(len(grid) - 1):
                if vals[idx] * vals[idx + 1] < 0:
                    xc = mp.findroot(crit_eq, (grid[idx], grid[idx + 1]), solver='anderson')
                    yc = mp.sqrt((1 - xc * xc) / 2)
                    assert xc > yc > 0
                    def gamma_F(t: mp.mpf) -> mp.mpf:
                        norm_t = mp.sqrt(1 + 2 * t * t)
                        vec = [xc / norm_t, (yc + t) / norm_t, (yc - t) / norm_t]
                        return moment_tilted_laplace_mp(vec, q)
                    d2_gamma = (gamma_F(h) - 2 * gamma_F(mp.mpf(0)) + gamma_F(-h)) / (h * h)
                    assert d2_gamma < 0, f"Expected negative d2/dt2 at critical point, got {d2_gamma}"
                    found = True
                    break
            assert found, "Expected an interior critical point of (x, y, y) at q=6.5"
    print("    Passed Lemmas 2, 3, and 4.", flush=True)


def verify_lemma_5() -> None:
    """Verify Lemma 5: Beta-Gamma ODE, critical-value Phi_{n,q}(t*), and strict lower bound."""
    print("[5/7] Verifying Lemma 5 (Beta-Gamma ODE & Phi_{n,q} critical envelope)...", flush=True)

    def I0_mp(n: int, q: mp.mpf, t: mp.mpf) -> mp.mpf:
        return mp.quad(lambda u: (u ** (n - 2)) * ((1 + (t - 1) * u) ** q), [0, 1])

    def I0p_mp(n: int, q: mp.mpf, t: mp.mpf) -> mp.mpf:
        return q * mp.quad(lambda u: (u ** (n - 1)) * ((1 + (t - 1) * u) ** (q - 1)), [0, 1])

    def H_mp(n: int, q: mp.mpf, t: mp.mpf) -> mp.mpf:
        return (mp.gamma(n + q) / mp.gamma(n - 1)) * I0_mp(n, q, t) / (((n - 1) * t * t + 1) ** (q / 2))

    def Phi_mp(n: int, q: mp.mpf, t: mp.mpf) -> mp.mpf:
        m = n - 1
        return (mp.gamma(n + q) / mp.gamma(n)) * (t ** q) / (
            ((m * t * t + 1) ** (q / 2 - 1)) * ((m + q) * t * t - q * t + 1)
        )

    for n in [2, 3, 4, 5]:
        for q_str in ['2.5', '4.2', '5.31972235584', '6.8', '7.87835291595', '10.4100465067']:
            q = mp.mpf(q_str)
            r_n = rho_mp(n, q)
            r_nm1 = rho_mp(n - 1, q)
            target = min(r_n, r_nm1)

            # Check endpoints of H_{n,q} and Phi_{n,q}
            assert abs(H_mp(n, q, mp.mpf(1)) - r_n) < mp.mpf('1e-45')
            assert abs(Phi_mp(n, q, mp.mpf(1)) - r_n) < mp.mpf('1e-45')
            assert abs(Phi_mp(n, q, mp.mpf('1e15')) / r_nm1 - 1) < mp.mpf('1e-12')

            # Check ODE (t-1) I0'(t) + (n-1) I0(t) == t^q
            t_test = mp.mpf('2.3')
            i0 = I0_mp(n, q, t_test)
            i0p = I0p_mp(n, q, t_test)
            assert abs((t_test - 1) * i0p + (n - 1) * i0 - (t_test ** q)) < mp.mpf('1e-50')

            # Check Phi(t) > target on grid and at critical point t* > 1 when q > n + 2
            for t_val in [mp.mpf('1.1'), mp.mpf('1.5'), mp.mpf('2.5'), mp.mpf('5.0'), mp.mpf('20.0')]:
                assert Phi_mp(n, q, t_val) > target
                assert H_mp(n, q, t_val) > target

            if q > n + 2:
                def H_log_deriv(t_val: mp.mpf) -> mp.mpf:
                    i0_v = I0_mp(n, q, t_val)
                    i0p_v = I0p_mp(n, q, t_val)
                    return i0p_v / i0_v - q * (n - 1) * t_val / ((n - 1) * t_val * t_val + 1)
                # Bracket strictly inside (1, inf) to avoid the trivial critical point at t = 1
                lo = mp.mpf('1.01')
                hi = mp.mpf('20.0')
                assert H_log_deriv(lo) > 0 and H_log_deriv(hi) < 0
                for _ in range(25):
                    mid = (lo + hi) / 2
                    if H_log_deriv(mid) > 0:
                        lo = mid
                    else:
                        hi = mid
                t_star = mp.findroot(H_log_deriv, (lo + hi) / 2)
                assert t_star > mp.mpf('1.01')
                h_star = H_mp(n, q, t_star)
                phi_star = Phi_mp(n, q, t_star)
                assert abs(h_star - phi_star) / h_star < mp.mpf('1e-45')
                assert h_star > target
    print("    Passed Lemma 5 ODE, critical-value envelope, and strict bounds.", flush=True)


# ---------------------------------------------------------------------------
# 4. Theorem 1 end-to-end checks and negative controls
# ---------------------------------------------------------------------------

def verify_theorem_1_cases() -> None:
    """Test Theorem 1 across dimensions n=1..6, non-integer q, phase transitions, and equality cases."""
    print("[6/7] Verifying Theorem 1 across n=1..6, real q, phase transitions, & equality cases...", flush=True)
    test_qs = [
        mp.mpf('0.3'), mp.mpf('0.9'), mp.mpf('1.5'), mp.mpf('2.3'),
        mp.mpf('3.7'), mp.mpf('4.5'), mp.mpf('5.31972235584'),
        mp.mpf('6.1'), mp.mpf('7.87835291595'), mp.mpf('9.4'),
        mp.mpf('10.4100465067'),
    ]
    sample_vecs: Dict[int, List[List[mp.mpf]]] = {
        1: [[mp.mpf(1)]],
        2: [[mp.mpf('0.6'), mp.mpf('0.8')], [mp.mpf('0.1'), mp.sqrt(mp.mpf('0.99'))]],
        3: [
            [mp.mpf('0.2'), mp.mpf('0.3'), mp.sqrt(mp.mpf('0.87'))],
            [mp.mpf('0.6'), mp.mpf('0.6'), mp.sqrt(mp.mpf('0.28'))],
            [mp.mpf('0.7'), mp.mpf('0.7'), mp.sqrt(mp.mpf('0.02'))],
        ],
        4: [
            [mp.mpf('0.5'), mp.mpf('0.5'), mp.mpf('0.5'), mp.mpf('0.5')],
            [mp.mpf('0.2'), mp.mpf('0.4'), mp.mpf('0.4'), mp.sqrt(mp.mpf('0.64'))],
            [mp.mpf('0.7'), mp.mpf('0.7'), mp.mpf('0.1'), mp.sqrt(mp.mpf('0.01'))],
        ],
        5: [
            [mp.mpf('0.3'), mp.mpf('0.4'), mp.mpf('0.5'), mp.mpf('0.5'), mp.sqrt(mp.mpf('0.25'))],
        ],
        6: [
            [mp.mpf('0.2'), mp.mpf('0.3'), mp.mpf('0.4'), mp.mpf('0.4'), mp.mpf('0.5'), mp.sqrt(mp.mpf('0.30'))],
        ],
    }

    for n, vecs in sample_vecs.items():
        for q in test_qs:
            rhos = [rho_mp(k, q) for k in range(1, n + 1)]
            target = min(rhos)
            # Check equality cases for each minimizer k
            for k in range(1, n + 1):
                a_k = [1 / mp.sqrt(k)] * k + [mp.mpf(0)] * (n - k)
                val_k = moment_tilted_laplace_mp(a_k, q)
                assert abs(val_k - rhos[k - 1]) / rhos[k - 1] < mp.mpf('1e-40')
            # Check all non-extremal sample vectors strictly exceed target (except exact uniform)
            for a in vecs:
                val = moment_tilted_laplace_mp(a, q)
                is_uniform = all(abs(ai - 1 / mp.sqrt(n)) < mp.mpf('1e-30') for ai in a)
                if is_uniform and abs(rhos[-1] - target) < mp.mpf('1e-30'):
                    assert abs(val - target) / target < mp.mpf('1e-40')
                else:
                    assert val > target, f"Violation at n={n}, q={q}, a={a}: {val} <= {target}"
    print("    Passed Theorem 1 end-to-end checks.", flush=True)


def verify_negative_controls() -> None:
    """Verify 5 negative controls showing necessity of hypotheses and failure of naive approaches."""
    print("[7/7] Verifying 5 negative controls...", flush=True)

    # Control 1: Dropping non-negativity (a_i >= 0) breaks the lower bound
    # E[((X1 - X2)/sqrt(2))^2] = Var = 1 < 2 = min(rho(1,2), rho(2,2))
    a_signed = [1 / mp.sqrt(2), -1 / mp.sqrt(2)]
    signed_var = a_signed[0] ** 2 + a_signed[1] ** 2 + (a_signed[0] + a_signed[1]) ** 2
    assert abs(signed_var - 1) < mp.mpf('1e-50')
    assert signed_var < min(rho_mp(1, mp.mpf(2)), rho_mp(2, mp.mpf(2)))

    # Control 2: Schur-concavity fails for q > 4 (BTT Lemma lm:failure):
    # At n=2, q=4.5, (0.6^2, 0.8^2) majorizes (0.5, 0.5), yet M_q(0.36, 0.64) > M_q(0.5, 0.5)
    # Wait: let's check both directions! At x=(0.7, 0.3) vs (0.5, 0.5), f'(1/sqrt(2)) = 0, f''(1/sqrt(2)) > 0
    # means M_q(0.5 + eps, 0.5 - eps) > M_q(0.5, 0.5), while M_q(1, 0) < M_q(0.5, 0.5)!
    q_nc = mp.mpf('4.5')
    val_unif = rho_mp(2, q_nc)
    val_pert = moment_distinct_mp([mp.sqrt(mp.mpf('0.55')), mp.sqrt(mp.mpf('0.45'))], q_nc)
    val_one = rho_mp(1, q_nc)
    assert val_one < val_unif < val_pert, "Schur-concavity failure control failed"

    # Control 3: Neither rho(1, q) nor rho(n, q) alone is the minimum for all q > 0
    q_mid = mp.mpf('6.5')
    r1 = rho_mp(1, q_mid)
    r2 = rho_mp(2, q_mid)
    r3 = rho_mp(3, q_mid)
    assert r2 < r1 and r2 < r3, f"Expected intermediate minimum k=2 at q=6.5: {r1}, {r2}, {r3}"

    # Control 4: Non-monotonicity of H_{n,q}(t) for q > n + 2 (interior local maximum > rho(n, q))
    q_high = mp.mpf('5.5')  # > n + 2 = 5 for n = 3
    h_at_1 = rho_mp(3, q_high)
    h_at_15 = moment_two_level_mp(3, q_high, mp.mpf('1.5'), mp.mpf('1'), 2, 1) / ((2 * mp.mpf('1.5') ** 2 + 1) ** (q_high / 2))
    assert h_at_15 > h_at_1, "Expected H_{3, 5.5}(1.5) > H_{3, 5.5}(1)"

    # Control 5: Phase transition crossing exponents q*(1) and q*(2)
    q_star_1 = mp.findroot(lambda q: mp.log(1 + q) - (q / 2) * mp.log(2), mp.mpf('5.3'))
    assert abs(rho_mp(1, q_star_1) - rho_mp(2, q_star_1)) < mp.mpf('1e-50')
    q_star_2 = mp.findroot(lambda q: mp.log(1 + q / 2) - (q / 2) * mp.log(mp.mpf(3) / 2), mp.mpf('7.8'))
    assert abs(rho_mp(2, q_star_2) - rho_mp(3, q_star_2)) < mp.mpf('1e-45')

    print("    Passed all 5 negative controls.", flush=True)


def run_all() -> None:
    verify_exact_algebraic_identities()
    verify_cross_method_consistency()
    verify_lemma_1()
    verify_lemmas_2_3_4()
    verify_lemma_5()
    verify_theorem_1_cases()
    verify_negative_controls()
    print("\nALL VERIFICATION CHECKS PASSED SUCCESSFULLY.", flush=True)


if __name__ == "__main__":
    run_all()
