"""Exact integer and rational verification suite for Question 9.2 negative answer
and partial real-rootedness results on arXiv:2611.13479 (Colin Defant, 2026).

All algebraic, Sturm-chain, and polynomial checks use exact int / Fraction
arithmetic with zero floating-point approximations.
"""

from collections import defaultdict
from fractions import Fraction
import itertools
import math


# ---------------------------------------------------------------------------
# Exact integer and rational polynomial arithmetic
# ---------------------------------------------------------------------------

def poly_strip(p):
    """Return a copy of p with trailing zero coefficients removed."""
    res = list(p)
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_add(a, b):
    """Exact polynomial sum a + b over int or Fraction."""
    m = max(len(a), len(b))
    if m == 0:
        return []
    is_int = all(isinstance(x, int) and not isinstance(x, bool) for x in a) and all(
        isinstance(x, int) and not isinstance(x, bool) for x in b
    )
    zero = 0 if is_int else Fraction(0)
    res = [zero] * m
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += x
    return poly_strip(res)


def poly_mul(a, b):
    """Exact polynomial product a * b over int or Fraction."""
    a, b = poly_strip(a), poly_strip(b)
    if not a or not b:
        return []
    is_int = all(isinstance(x, int) and not isinstance(x, bool) for x in a) and all(
        isinstance(x, int) and not isinstance(x, bool) for x in b
    )
    zero = 0 if is_int else Fraction(0)
    res = [zero] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return poly_strip(res)


def poly_deriv(p):
    """Exact formal derivative dp/dz."""
    return poly_strip([i * p[i] for i in range(1, len(p))])


def poly_prim(p):
    """Primitive part of an integer polynomial."""
    p = poly_strip(p)
    if not p:
        return []
    assert all(isinstance(c, int) and not isinstance(c, bool) for c in p)
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    return [c // g for c in p]


def poly_pseudo_rem_int(a, b):
    """Exact sign-preserving primitive pseudo-remainder of integer polynomials a mod b."""
    a, b = list(poly_strip(a)), list(poly_strip(b))
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return poly_prim(a)
    lc_b = b[-1]
    abs_lcb = abs(lc_b)
    sgn_lcb = 1 if lc_b > 0 else -1
    for i in range(da - db, -1, -1):
        if len(a) - 1 >= i + db:
            c = a[i + db]
            if c != 0:
                a = [x * abs_lcb for x in a]
                for j in range(db + 1):
                    a[i + j] -= c * sgn_lcb * b[j]
    return poly_prim(a)


def poly_gcd_int(a, b):
    """Exact primitive integer polynomial GCD with positive leading coefficient."""
    a, b = poly_prim(a), poly_prim(b)
    while b:
        a, b = b, poly_pseudo_rem_int(a, b)
    if a and a[-1] < 0:
        a = [-x for x in a]
    return a


def poly_exact_div_int(a, b):
    """Exact polynomial quotient a / b over Z, asserting divisibility."""
    fa, fb = [Fraction(x) for x in a], [Fraction(x) for x in b]
    da, db = len(fa) - 1, len(fb) - 1
    assert db >= 0 and da >= db
    q = [Fraction(0)] * (da - db + 1)
    r = list(fa)
    for i in range(da - db, -1, -1):
        c = r[i + db] / fb[-1]
        q[i] = c
        for j in range(db + 1):
            r[i + j] -= c * fb[j]
    assert all(x == 0 for x in r), "Inexact polynomial division"
    assert all(x.denominator == 1 for x in q), "Quotient is not an integer polynomial"
    return [int(x) for x in q]


def poly_gcd_frac(a, b):
    """Monic polynomial GCD over Q via Fraction."""
    a = [Fraction(x) for x in poly_strip(a)]
    b = [Fraction(x) for x in poly_strip(b)]
    while b:
        da, db = len(a) - 1, len(b) - 1
        r = list(a)
        for i in range(da - db, -1, -1):
            if len(r) - 1 >= i + db:
                c = r[i + db] / b[-1]
                for j in range(db + 1):
                    r[i + j] -= c * b[j]
        a, b = b, poly_strip(r)
    if a:
        lc = a[-1]
        a = [x / lc for x in a]
    return a


def poly_rem_frac(a, b):
    """Exact polynomial remainder a mod b over Q."""
    r = [Fraction(x) for x in poly_strip(a)]
    b = [Fraction(x) for x in poly_strip(b)]
    da, db = len(r) - 1, len(b) - 1
    assert db >= 0
    for i in range(da - db, -1, -1):
        if len(r) - 1 >= i + db and r[i + db] != 0:
            c = r[i + db] / b[-1]
            for j in range(db + 1):
                r[i + j] -= c * b[j]
    return poly_strip(r)


def _sign_changes(seq):
    nz = [1 if x > 0 else -1 for x in seq if x != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])


def sturm_distinct_real_root_count(coeffs):
    """Return (distinct_real_roots, squarefree_degree) via exact primitive integer Sturm PRS."""
    p = poly_strip(coeffs)
    assert all(isinstance(x, int) and not isinstance(x, bool) for x in p), "Requires exact integer coefficients"
    if len(p) <= 1:
        return 0, 0
    p = poly_prim(p)
    if p[-1] < 0:
        p = [-x for x in p]
    dp = poly_prim(poly_deriv(p))
    g = poly_gcd_int(p, dp)
    sf = poly_prim(poly_exact_div_int(p, g))
    if sf[-1] < 0:
        sf = [-x for x in sf]
    d = len(sf) - 1
    if d <= 1:
        return d, d
    sturm = [sf, poly_prim(poly_deriv(sf))]
    while len(sturm[-1]) > 1:
        r = poly_pseudo_rem_int(sturm[-2], sturm[-1])
        if not r:
            break
        sturm.append([-x for x in r])
    pos_signs = [s[-1] for s in sturm]
    neg_signs = [s[-1] * ((-1) ** (len(s) - 1)) for s in sturm]
    return _sign_changes(neg_signs) - _sign_changes(pos_signs), d


def is_real_rooted_exact(coeffs):
    """Exact check whether integer polynomial coeffs has all roots in R."""
    p = poly_strip(coeffs)
    if len(p) <= 2:
        assert all(isinstance(x, int) and not isinstance(x, bool) for x in p)
        return True
    cnt, d = sturm_distinct_real_root_count(p)
    return cnt == d


def is_negative_real_rooted_exact(coeffs):
    """Exact check whether nonnegative-coeff polynomial has all roots real and <= 0."""
    p = poly_strip(coeffs)
    if not p or len(p) <= 1:
        return True
    if not is_real_rooted_exact(p):
        return False
    sgn = 1 if p[-1] > 0 else -1
    return all(c * sgn >= 0 for c in p)


def is_strictly_negative_real_rooted_exact(coeffs):
    """Exact check whether nonzero nonnegative-coeff polynomial has all roots strictly < 0."""
    p = poly_strip(coeffs)
    if not p:
        return False
    if len(p) == 1:
        return p[0] > 0
    return p[0] > 0 and is_negative_real_rooted_exact(p)


def is_log_concave_no_internal_zeros(coeffs):
    """Check whether integer sequence coeffs has no internal zeros and c_k^2 >= c_{k-1} c_{k+1}."""
    p = poly_strip(coeffs)
    i0 = 0
    while i0 < len(p) and p[i0] == 0:
        i0 += 1
    p = p[i0:]
    if not p:
        return True
    if any(c <= 0 for c in p):
        return False
    return all(p[k] * p[k] >= p[k - 1] * p[k + 1] for k in range(1, len(p) - 1))


def eval_in_s(poly_z, m):
    """Compute s^m * poly_z((s^2 - 1)/(4 s^2)) over Fraction, asserting deg <= m/2."""
    poly_z = poly_strip(poly_z)
    res = [Fraction(0)] * (m + 1)
    for j, c in enumerate(poly_z):
        if c == 0:
            continue
        assert 2 * j <= m, f"Degree 2*{j} exceeds m={m}"
        fac = Fraction(c, 4 ** j)
        for r in range(j + 1):
            deg = m - 2 * j + 2 * r
            assert 0 <= deg <= m
            res[deg] += fac * math.comb(j, r) * ((-1) ** (j - r))
    return poly_strip(res)


# ---------------------------------------------------------------------------
# West's stack-sorting map, adoptable forests, and open-tree recurrence
# ---------------------------------------------------------------------------

def west_s(perm):
    """West's deterministic stack-sorting map s(LmR) = s(L) s(R) max."""
    if not perm:
        return []
    m = max(perm)
    idx = perm.index(m)
    return west_s(perm[:idx]) + west_s(perm[idx + 1:]) + [m]


def count_descents(perm):
    """Number of descents i where perm[i] > perm[i+1]."""
    return sum(1 for i in range(len(perm) - 1) if perm[i] > perm[i + 1])


def forest_from_perm(pi):
    """Construct Defant's adoptable forest (lem:forest) in 0-indexed postorder [0..n-2]."""
    n = len(pi)
    N = n - 1
    ch = [[] for _ in range(N)]
    has_parent = [False] * N
    for a in range(N):
        for b in range(a + 1, N):
            if pi[b] == max(pi[a + 1:b + 1]) and pi[b + 1] > max(pi[a:b + 1]):
                ch[b].append(a)
                has_parent[a] = True
                break
    roots = [v for v in range(N) if not has_parent[v]]
    mk = {i for i in range(N) if pi[i] > pi[i + 1]}
    return ch, mk, roots, N


def biv_mul(P, Q):
    """Multiply two polynomials in t whose coefficients are univariate polynomials."""
    if not P or not Q:
        return []
    res = [[] for _ in range(len(P) + len(Q) - 1)]
    for i, pi in enumerate(P):
        if pi:
            for j, qj in enumerate(Q):
                if qj:
                    res[i + j] = poly_add(res[i + j], poly_mul(pi, qj))
    while res and not res[-1]:
        res.pop()
    return res


def biv_root_z(P):
    """Apply univariate root operator R(P)_k = P_{k-1} + P_k + z P_{k+1}."""
    res = [[] for _ in range(len(P) + 1)]
    for k, pk in enumerate(P):
        if pk:
            res[k] = poly_add(res[k], pk)
            res[k + 1] = poly_add(res[k + 1], pk)
    for k in range(1, len(P)):
        if P[k]:
            res[k - 1] = poly_add(res[k - 1], [0] + P[k])
    while res and not res[-1]:
        res.pop()
    return res


def eval_forest_open_xy(ch, mk, roots, lx, ly):
    """Evaluate open-tree recurrence P_{F, L}(x, y, t) along polynomial slices lx[v], ly[v]."""
    def dfs(u):
        if not ch[u]:
            if u in mk:
                return [[], [1]]
            return [poly_add(lx[u], ly[u]), [1]]
        prod = [[1]]
        for c in ch[u]:
            prod = biv_mul(prod, dfs(c))
        xpy = poly_add(lx[u], ly[u])
        xy = poly_mul(lx[u], ly[u])
        res = [[] for _ in range(len(prod) + 1)]
        for k, pk in enumerate(prod):
            if pk:
                res[k] = poly_add(res[k], poly_mul(xpy, pk))
                res[k + 1] = poly_add(res[k + 1], pk)
        for k in range(1, len(prod)):
            if prod[k]:
                res[k - 1] = poly_add(res[k - 1], poly_mul(xy, prod[k]))
        while res and not res[-1]:
            res.pop()
        return res

    tot = [[1]]
    for r in roots:
        tot = biv_mul(tot, dfs(r))
    return tot


def eval_Gamma_from_perm(pi):
    """Compute Gamma_pi(z) via open-tree recurrence."""
    ch, mk, roots, _ = forest_from_perm(pi)

    def dfs(u):
        if not ch[u]:
            return [[], [1]] if u in mk else [[1], [1]]
        prod = [[1]]
        for c in ch[u]:
            prod = biv_mul(prod, dfs(c))
        return biv_root_z(prod)

    tot = [[1]]
    for r in roots:
        tot = biv_mul(tot, dfs(r))
    return tot[0] if tot else []


def D_from_Gamma(gamma_z, n):
    """Compute D_pi(x) = (1+x)^{n-1} * Gamma_pi(x / (1+x)^2)."""
    if not gamma_z:
        return []
    res = []
    for j, c in enumerate(gamma_z):
        if c:
            deg_1px = n - 1 - 2 * j
            assert deg_1px >= 0
            term = [0] * j + [c * math.comb(deg_1px, r) for r in range(deg_1px + 1)]
            res = poly_add(res, term)
    return res


def brute_laminar_matroid_basis_count(ch, mk, N):
    """Independent brute-force count of bases of M_{F, L} directly from eq:laminarConstraints."""
    subtrees = [set() for _ in range(N)]

    def collect(u):
        s = {u}
        for c in ch[u]:
            s |= collect(c)
        subtrees[u] = s
        return s

    has_parent = {c for children in ch for c in children}
    for u in range(N):
        if u not in has_parent:
            collect(u)

    unmarked = [v for v in range(N) if v not in mk]
    elements = [(v, sgn) for v in unmarked for sgn in (0, 1)]
    e_sets = [{(u, sgn) for u in (subtrees[v] - mk) for sgn in (0, 1)} for v in range(N)]

    bases = 0
    for subset in itertools.combinations(elements, N):
        sset = set(subset)
        if all(len(sset & e_sets[v]) <= len(subtrees[v]) for v in range(N)):
            bases += 1
    return bases


# ---------------------------------------------------------------------------
# Narayana, Motzkin-type M_m(z), and Jacobi polynomials
# ---------------------------------------------------------------------------

def catalan(j):
    return math.comb(2 * j, j) // (j + 1)


def get_M(m):
    """M_m(z) = sum_j C_j binom(m, 2j) z^j."""
    return [catalan(j) * math.comb(m, 2 * j) for j in range(m // 2 + 1)]


def get_Narayana(q):
    """N_q(x) = sum_{k=1}^q (1/q) binom(q, k) binom(q, k-1) x^k."""
    if q == 0:
        return [1]
    res = [0] * (q + 1)
    for k in range(1, q + 1):
        res[k] = math.comb(q, k) * math.comb(q, k - 1) // q
    return res


def get_R_jacobi_table(max_m):
    """Compute R_m(t) = P_m^{(1,1)}(t)/(m+1) as exact Fraction polynomials."""
    R = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for m in range(2, max_m + 1):
        t1 = [Fraction(0)] + [Fraction(2 * m + 1) * x for x in R[-1]]
        t2 = [Fraction(-(m - 1)) * x for x in R[-2]]
        R.append([x / (m + 2) for x in poly_add(t1, t2)])
    return R[:max_m + 1]


def get_P22_table(max_d):
    """Compute Jacobi polynomials P_d^{(2,2)}(t) over Fraction."""
    P = [[Fraction(1)], [Fraction(0), Fraction(3)]]
    for n in range(2, max_d + 1):
        lhs = 2 * n * (n + 4) * (2 * n + 2)
        c1 = (2 * n + 3) * (2 * n + 4) * (2 * n + 2)
        c2 = 2 * (n + 1) * (n + 1) * (2 * n + 4)
        t1 = poly_mul([Fraction(0), Fraction(c1)], P[-1])
        t2 = [Fraction(-c2) * x for x in P[-2]]
        P.append([x / lhs for x in poly_add(t1, t2)])
    return P[:max_d + 1]


def get_Legendre_table(max_n):
    """Compute Legendre polynomials P_n(s) over Fraction."""
    L = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for n in range(2, max_n + 1):
        t1 = poly_mul([Fraction(0), Fraction(2 * n - 1)], L[-1])
        t2 = [Fraction(-(n - 1)) * x for x in L[-2]]
        L.append([x / n for x in poly_add(t1, t2)])
    return L[:max_n + 1]


def S_pqd(p, q, d):
    """Compute S_{p,q,d}(z) = sum_{i=0}^d M_{p+i}(z) M_{q+d-i}(z) over int."""
    res = []
    for i in range(d + 1):
        res = poly_add(res, poly_mul(get_M(p + i), get_M(q + d - i)))
    return res


def G_pqd(p, q, d, R):
    """Compute G_{p,q,d}(t) = sum_{i=0}^d R_{p+i}(t) R_{q+d-i}(t) over Fraction."""
    res = []
    for i in range(d + 1):
        res = poly_add(res, poly_mul(R[p + i], R[q + d - i]))
    return res


# ---------------------------------------------------------------------------
# Theorem verifiers
# ---------------------------------------------------------------------------

def verify_theorem1_question92():
    """Verify Question 9.2 counterexamples (n=11 quartic, n=12 cubic, N=9 truncation)."""
    # 1. Explicit preimage sigma -> pi in S_{11}
    sigma = [2, 4, 1, 5, 6, 7, 3, 8, 9, 10, 11]
    pi = [2, 1, 4, 5, 6, 3, 7, 8, 9, 10, 11]
    assert west_s(sigma) == pi, "s(sigma) != pi"

    # 2. Cross-check forest_from_perm, eval_Gamma_from_perm, D_from_Gamma, AND real-rootedness/LC on all S_1..S_7
    s1_to_7_fibers = 0
    for n in range(1, 8):
        fibers = defaultdict(list)
        for p in itertools.permutations(range(1, n + 1)):
            fibers[tuple(west_s(list(p)))].append(list(p))
        for p_tup, sigmas in fibers.items():
            s1_to_7_fibers += 1
            pi_list = list(p_tup)
            gam = eval_Gamma_from_perm(pi_list)
            Dx = D_from_Gamma(gam, n)
            brute_D = []
            for sig in sigmas:
                d = count_descents(sig)
                if len(brute_D) <= d:
                    brute_D.extend([0] * (d + 1 - len(brute_D)))
                brute_D[d] += 1
            assert Dx == poly_strip(brute_D), f"Formula mismatch on n={n}, pi={p_tup}"
            des_cnt = count_descents(pi_list)
            assert is_negative_real_rooted_exact(gam), f"Gamma not neg-RR on n={n}, pi={p_tup}"
            assert is_strictly_negative_real_rooted_exact(gam[des_cnt:]), f"Gamma/z^des not strictly neg-RR on n={n}, pi={p_tup}"
            assert is_negative_real_rooted_exact(Dx), f"D_pi not neg-RR on n={n}, pi={p_tup}"
            assert is_log_concave_no_internal_zeros(gam), f"Gamma not LC on n={n}, pi={p_tup}"

    # 3. Cross-check eval_forest_open_xy against eval_Gamma_from_perm AND brute-force laminar matroid bases
    #    Use x_v = 1/2 (clear 2) or simpler: check Z_{F,L}(1, 1) == matroid basis count on N=5 forest,
    #    and check x_v = (1 + sqrt(...))? Even better: on any forest, specialize x_v = [1, 1], y_v = [1, -1]?
    #    Wait: over integers, x_v + y_v = 1 and x_v y_v = z holds for x_v = (1+u)/2, y_v = (1-u)/2 with u^2 = 1-4z,
    #    i.e., set x_v = [1, 1] (representing 1+u), y_v = [1, -1] (representing 1-u), so x_v+y_v = 2, x_v y_v = 1-u^2!
    #    Then 2^N * P_0(z)|_{z=(1-u^2)/4} must equal eval_forest_open_xy(x_v=[1,1], y_v=[1,-1])[0]!
    test_pi5 = [2, 1, 4, 3, 5, 6]
    ch5, mk5, r5, N5 = forest_from_perm(test_pi5)
    assert N5 == 5
    matroid_bases = brute_laminar_matroid_basis_count(ch5, mk5, N5)
    z11 = eval_forest_open_xy(ch5, mk5, r5, {v: [1] for v in range(N5)}, {v: [1] for v in range(N5)})[0][0]
    assert z11 == matroid_bases
    gam5 = eval_Gamma_from_perm(test_pi5)
    # Substitute z = (1 - u^2)/4 into 2^N5 * gam5(z)
    gam5_u = []
    for j, c in enumerate(gam5):
        if c:
            # 2^{N5 - 2j} * c * (1 - u^2)^j
            scale = c * (2 ** (N5 - 2 * j))
            t_poly = [0] * (2 * j + 1)
            for r in range(j + 1):
                t_poly[2 * r] = scale * math.comb(j, r) * ((-1) ** r)
            gam5_u = poly_add(gam5_u, t_poly)
    p5_xy = eval_forest_open_xy(ch5, mk5, r5, {v: [1, 1] for v in range(N5)}, {v: [1, -1] for v in range(N5)})[0]
    assert p5_xy == gam5_u

    # 4. Verify F_pi and exact specialization at n=11
    ch, mk, roots, N = forest_from_perm(pi)
    assert N == 10
    assert ch == [[], [0], [1], [2], [], [4], [3, 5], [6], [7], [8]]
    assert mk == {0, 4}
    assert roots == [9]
    p11 = eval_forest_open_xy(ch, mk, roots, {v: [1] for v in range(N)}, {v: [1] for v in range(N)})
    assert p11[0] == [5231]

    lx = {v: ([0, 1] if v in {1, 2, 3} else [1]) for v in range(N)}
    P_spec = eval_forest_open_xy(ch, mk, roots, lx, lx)
    Q = P_spec[0]
    assert Q == [1, 60, 660, 2200, 2310], f"Unexpected Q(z): {Q}"
    cnt, deg = sturm_distinct_real_root_count(Q)
    assert deg == 4 and cnt == 2, f"Expected 2 real roots for Q, got {cnt}/{deg}"
    assert not is_real_rooted_exact(Q)

    # 5. Also verify n=12 cubic counterexample
    sigma12 = [2, 3, 1, 5, 6, 4, 7, 8, 9, 10, 11, 12]
    pi12_cubic = [2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]
    assert west_s(sigma12) == pi12_cubic
    ch12, mk12, r12, N12 = forest_from_perm(pi12_cubic)
    assert N12 == 11 and mk12 == {0, 3}
    lx12 = {v: ([0, 1] if v in {1, 2} else [1]) for v in range(N12)}
    Q12 = eval_forest_open_xy(ch12, mk12, r12, lx12, lx12)[0]
    assert Q12 == [350, 3640, 9828, 8008]
    a, b, c, d = 572, 702, 260, 25
    cubic_disc = b * b * c * c - 4 * a * c ** 3 - 4 * b ** 3 * d - 27 * a * a * d * d + 18 * a * b * c * d
    assert cubic_disc < 0 and not is_real_rooted_exact(Q12)

    # 6. Verify N=9, k=1 truncation failure (general (F, L))
    ch9 = [[], [], [1], [0, 2], [3], [], [5], [4, 6], [7]]
    mk9 = {1, 5}
    lx9 = {v: ([0, 1] if v in {1, 5, 6, 7, 8} else [1]) for v in range(9)}
    P9 = eval_forest_open_xy(ch9, mk9, [8], lx9, lx9)
    assert P9[1] == [0, 0, 0, 680, 825, 300, 27]
    assert sturm_distinct_real_root_count(P9[1]) == (2, 4)  # 1 nonzero real root + z=0 in squarefree deg 4!
    assert not is_real_rooted_exact(P9[1])

    # 7. Verify r=2 binary nestohedron tree T_{4,3,4} real-stability failure
    ch_r2, mk_r2, roots_r2, N_r2 = build_T_pqd(4, 3, 4)
    lx_r2 = {v: ([0, 1] if v in {4, 5, 6, 7} else [1]) for v in range(N_r2)}
    Q_r2 = eval_forest_open_xy(ch_r2, mk_r2, roots_r2, lx_r2, lx_r2)[0]
    assert Q_r2 == [14, 1232, 20574, 106416, 173208]
    assert sturm_distinct_real_root_count(Q_r2) == (2, 4)
    assert not is_real_rooted_exact(Q_r2)

    return {
        "s1_to_7_fibers": s1_to_7_fibers,
        "Q_n11": Q,
        "sturm_Q_n11": (cnt, deg),
        "Q_n12": Q12,
        "cubic_disc_n12": cubic_disc,
        "P1_N9_k1": P9[1],
        "Q_T434": Q_r2,
    }


def build_T_pqd(p, q, d):
    """Build the r=2 binary nestohedron rooted tree T_{p,q,d} (d >= 1) with one marked leaf."""
    assert d >= 1, "build_T_pqd requires d >= 1"
    ch = []
    mk = set()
    if q > 0:
        for i in range(q):
            ch.append([] if i == 0 else [i - 1])
        top_A = q - 1
    else:
        top_A = None
    l_star = len(ch)
    ch.append([])
    mk.add(l_star)
    if p > 0:
        for i in range(p):
            idx = len(ch)
            ch.append([] if i == 0 else [idx - 1])
        top_P = len(ch) - 1
        u = len(ch)
        ch.append([l_star, top_P])
    else:
        u = len(ch)
        ch.append([l_star])
    ch.append([top_A, u] if top_A is not None else [u])
    for _ in range(d - 1):
        nxt = len(ch)
        ch.append([nxt - 1])
    return ch, mk, [len(ch) - 1], len(ch)


def get_A_B_assoc(q, max_j):
    """Associated polynomials A_{q,j}, B_{q,j} satisfying R_{q+j} = A_{q,j} R_{q+1} + B_{q,j} R_q."""
    t1 = [Fraction(0), Fraction(1)]
    A = [[], [Fraction(1)]]
    B = [[Fraction(1)], []]
    for j in range(2, max_j + 1):
        m = q + j - 1
        A.append(poly_add([Fraction(2 * m + 3, m + 3) * x for x in poly_mul(t1, A[-1])], [-Fraction(m, m + 3) * x for x in A[-2]]))
        B.append(poly_add([Fraction(2 * m + 3, m + 3) * x for x in poly_mul(t1, B[-1])], [-Fraction(m, m + 3) * x for x in B[-2]]))
    return A, B


def get_C_rem(M, max_j):
    """Backward remainder polynomials C_{M,j} satisfying R_{M-j} == C_{M,j} R_{M-1} (mod R_M)."""
    t1 = [Fraction(0), Fraction(1)]
    C = [[], [Fraction(1)]]
    for j in range(1, max_j):
        m = M - j
        assert m > 0
        prev2 = C[-2] if len(C) >= 2 else []
        C.append(poly_add([Fraction(2 * m + 3, m) * x for x in poly_mul(t1, C[-1])], [-Fraction(m + 3, m) * x for x in prev2]))
    return C


def get_XY_polys(p, q, d, R):
    """Compute (X_{p,q,d}, Y_{p,q,d}) with G_{p,q,d} = X_{p,q,d} R_{q+1} + Y_{p,q,d} R_q."""
    Aq, Bq = get_A_B_assoc(q, d)
    X, Y = [], []
    for i in range(d + 1):
        j = d - i
        X = poly_add(X, poly_mul(Aq[j], R[p + i]))
        Y = poly_add(Y, poly_mul(Bq[j], R[p + i]))
    return X, Y


def get_Sigma_poly(p, q, d):
    """Compute Sigma_{p,q,d}(t) = sum_{j=1}^d A_{q,j}(t) C_{p+d,j}(t)."""
    Aq, _ = get_A_B_assoc(q, d)
    C = get_C_rem(p + d, d)
    S = []
    for j in range(1, d + 1):
        S = poly_add(S, poly_mul(Aq[j], C[j]))
    return S


def tilde_poly_w(poly, deg):
    """Compute i^{-deg} * poly(i*w) for a polynomial of parity (-1)^deg."""
    res = []
    for k, c in enumerate(poly):
        if c == 0:
            res.append(Fraction(0))
        else:
            diff = deg - k
            assert diff % 2 == 0
            res.append((1 if (diff // 2) % 2 == 0 else -1) * c)
    return poly_strip(res)


def compute_L_matrix_exact(p, q, d):
    """Exact connection matrix L where C_{p+d, i+1} = sum_{j=0}^i L[i][j] A_{q, j+1}."""
    M = p + d
    L = [[Fraction(0)] * d for _ in range(d)]
    L[0][0] = Fraction(1)
    if d == 1:
        return L
    L[1][1] = Fraction(2 * M + 1, M - 1) * Fraction(q + 4, 2 * q + 5)
    for j in range(2, d):
        m = M - j
        alpha = Fraction(2 * m + 3, m)
        beta = Fraction(m + 3, m)
        for k_1 in range(1, j + 1):
            val = L[j - 1][k_1 - 1]
            if val == 0:
                continue
            L[j][k_1] += alpha * val * Fraction(q + k_1 + 3, 2 * q + 2 * k_1 + 3)
            if k_1 >= 2:
                L[j][k_1 - 2] += alpha * val * Fraction(q + k_1, 2 * q + 2 * k_1 + 3)
        for k_1 in range(1, j):
            L[j][k_1 - 1] -= beta * L[j - 2][k_1 - 1]
    return L


def _to_prim_int_poly(poly):
    poly = poly_strip(poly)
    if not poly:
        return []
    lcm = 1
    for c in poly:
        lcm = math.lcm(lcm, c.denominator)
    return poly_prim([int(c * lcm) for c in poly])


def _biv_add(A, B):
    C = dict(A)
    for k, v in B.items():
        nv = C.get(k, 0) + v
        if nv == 0:
            C.pop(k, None)
        else:
            C[k] = nv
    return C


def _biv_mul(A, B):
    C = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            C[k] = C.get(k, 0) + v1 * v2
    return {k: v for k, v in C.items() if v != 0}


def _biv_eval(P, pv, qv):
    return sum(v * (pv ** i) * (qv ** j) for (i, j), v in P.items())


def _d3_disc_numerator_biv():
    """Exact bivariate integer polynomial numerator of 4*c0*c4 - c2^2 for d=3."""
    def lin(a, b, c):
        d = {}
        if a:
            d[(1, 0)] = a
        if b:
            d[(0, 1)] = b
        if c:
            d[(0, 0)] = c
        return d

    p1, p2, p4 = lin(1, 0, 1), lin(1, 0, 2), lin(1, 0, 4)
    q2, q4, q5 = lin(0, 1, 2), lin(0, 1, 4), lin(0, 1, 5)
    tp5, tp7 = lin(2, 0, 5), lin(2, 0, 7)
    tq5, tq7 = lin(0, 2, 5), lin(0, 2, 7)

    c0_full = _biv_mul(_biv_add(_biv_mul(p1, q5), _biv_mul(p4, q2)), _biv_mul(p2, q4))
    c4_num = _biv_mul(_biv_mul(tq5, tq7), _biv_mul(tp5, tp7))
    t1 = _biv_mul(_biv_mul(tq5, tp7), _biv_mul(p1, q5))
    t2 = _biv_mul(_biv_mul(q2, q4), _biv_mul(tp5, tp7))
    t3 = _biv_mul(_biv_mul(p4, p2), _biv_mul(tq5, tq7))
    c2_num = _biv_add(t1, {k: -v for k, v in _biv_add(t2, t3).items()})
    return _biv_add(
        _biv_mul({(0, 0): 4}, _biv_mul(c0_full, c4_num)),
        {k: -v for k, v in _biv_mul(c2_num, c2_num).items()},
    )


def _d4_neg_disc_numerator_biv():
    """Exact bivariate integer polynomial numerator of -Delta_cubic for d=4."""
    def lin(a, b, c):
        d = {}
        if a:
            d[(1, 0)] = a
        if b:
            d[(0, 1)] = b
        if c:
            d[(0, 0)] = c
        return d

    q2, q3, q4, q5, q6 = lin(0, 1, 2), lin(0, 1, 3), lin(0, 1, 4), lin(0, 1, 5), lin(0, 1, 6)
    tq5, tq7, tq9 = lin(0, 2, 5), lin(0, 2, 7), lin(0, 2, 9)
    p1, p2, p3, p4, p5 = lin(1, 0, 1), lin(1, 0, 2), lin(1, 0, 3), lin(1, 0, 4), lin(1, 0, 5)
    tp5, tp7, tp9 = lin(2, 0, 5), lin(2, 0, 7), lin(2, 0, 9)

    Dq = _biv_mul(_biv_mul(q4, q5), q6)
    Dp = _biv_mul(_biv_mul(p1, p2), p3)
    D = _biv_mul(Dq, Dp)

    a3_x = _biv_mul(tq7, tq5)
    a3_0 = {k: -v for k, v in _biv_mul(q2, q4).items()}
    c3_x = _biv_mul(tp7, tp9)
    c3_0 = {k: -v for k, v in _biv_mul(p5, p3).items()}
    a4_x = _biv_mul(tq9, a3_x)
    a4_0 = {k: -v for k, v in _biv_add(_biv_mul(tq9, _biv_mul(q2, q4)), _biv_mul(q3, _biv_mul(tq5, q5))).items()}
    c4_x = _biv_mul(tp5, c3_x)
    c4_0 = {k: -v for k, v in _biv_add(_biv_mul(tp5, _biv_mul(p5, p3)), _biv_mul(p4, _biv_mul(tp9, p2))).items()}

    c0 = _biv_add(D, _biv_mul(_biv_mul(a3_0, q6), _biv_mul(c3_0, p1)))
    c2 = _biv_add(
        _biv_mul(_biv_mul(tq5, _biv_mul(q5, q6)), _biv_mul(tp9, _biv_mul(p1, p2))),
        _biv_add(
            _biv_mul(q6, _biv_mul(p1, _biv_add(_biv_mul(a3_x, c3_0), _biv_mul(a3_0, c3_x)))),
            _biv_mul(a4_0, c4_0),
        ),
    )
    c4 = _biv_add(
        _biv_mul(_biv_mul(q6, p1), _biv_mul(a3_x, c3_x)),
        _biv_add(_biv_mul(a4_x, c4_0), _biv_mul(a4_0, c4_x)),
    )
    c6 = _biv_mul(a4_x, c4_x)

    a, b, c, d_p = c6, c4, c2, c0
    delta = _biv_add(
        _biv_add(_biv_mul(_biv_mul(b, b), _biv_mul(c, c)), {k: -v for k, v in _biv_mul({(0, 0): 4}, _biv_mul(a, _biv_mul(c, _biv_mul(c, c)))).items()}),
        _biv_add(
            {k: -v for k, v in _biv_add(_biv_mul({(0, 0): 4}, _biv_mul(_biv_mul(b, b), _biv_mul(b, d_p))), _biv_mul({(0, 0): 27}, _biv_mul(_biv_mul(a, a), _biv_mul(d_p, d_p)))).items()},
            _biv_mul({(0, 0): 18}, _biv_mul(_biv_mul(a, b), _biv_mul(c, d_p))),
        ),
    )
    return {k: -v for k, v in delta.items()}, (D, c0, c2, c4, c6)


def verify_theorem2_jacobi_and_r2():
    """Verify Lemma 2.1 identities, M_m <-> R_m bridge, and Theorem 2 real-rootedness."""
    max_m = 20
    max_d = 16
    R = get_R_jacobi_table(max_m + 2)
    P22 = get_P22_table(max_d + 4)
    om = [Fraction(1), Fraction(0), Fraction(-1)]
    t1 = [Fraction(0), Fraction(1)]
    t2 = [Fraction(0), Fraction(0), Fraction(1)]

    # Bridge check: t^m * M_m((t^2 - 1)/(4 t^2)) == R_m(t) for 0 <= m <= 20
    for m in range(max_m + 1):
        assert eval_in_s(get_M(m), m) == R[m], f"M_{m} <-> R_{m} bridge mismatch"

    for d in range(max_d + 1):
        g0 = G_pqd(0, 0, d, R)
        # Lemma 2.1(1)
        assert g0 == [Fraction(2, d + 2) * x for x in P22[d]]
        assert [Fraction(4, d + 4) * x for x in poly_deriv(R[d + 1])] == g0
        # Lemma 2.1(2)
        g1 = G_pqd(0, 0, d + 1, R)
        dg0_om = poly_mul(om, poly_deriv(g0))
        rhs2 = poly_add(
            [Fraction(d + 2, d + 1) * x for x in poly_mul(t1, g0)],
            [-Fraction(d + 2, (d + 1) * (d + 5)) * x for x in dg0_om],
        )
        assert g1 == rhs2
        # Lemma 2.1(3)
        rhs3 = [x / (d + 1) for x in poly_add(poly_mul(t1, g0), [-Fraction(1, 4) * x for x in dg0_om])]
        assert R[d + 1] == rhs3
        # Lemma 2.1(4)
        rhs4 = poly_add(poly_mul(t1, g0), [-Fraction(3, 4 * (d + 5)) * x for x in dg0_om])
        assert G_pqd(1, 0, d, R) == rhs4
        # Lemma 2.1(5)
        rhs5 = poly_add(
            poly_add(
                poly_mul(t2, g0),
                [-Fraction(d, 2 * (d + 6)) * x for x in poly_mul(om, g0)],
            ),
            [-Fraction(3 * (d + 4), 2 * (d + 5) * (d + 6)) * x for x in poly_mul(poly_mul(t1, om), poly_deriv(g0))],
        )
        assert G_pqd(1, 1, d, R) == rhs5
        # Lemma 2.1(6): G_{2,0,d} identity
        g20 = G_pqd(2, 0, d, R)
        assert g20 == poly_add(G_pqd(1, 1, d, R), [-Fraction(1, 4) * x for x in poly_mul(om, g0)])
        rhs6 = poly_add(
            poly_mul([Fraction(-3 * (d + 2), 4 * (d + 6)), Fraction(0), Fraction(7 * d + 30, 4 * (d + 6))], g0),
            [-Fraction(3 * (d + 4), 2 * (d + 5) * (d + 6)) * x for x in poly_mul(poly_mul(t1, om), poly_deriv(g0))],
        )
        assert g20 == rhs6
        # Symmetry G(d+1, 0, d) = 1/2 G(0, 0, 2d+1)
        if 2 * d + 1 <= max_d:
            assert G_pqd(d + 1, 0, d, R) == [Fraction(1, 2) * x for x in G_pqd(0, 0, 2 * d + 1, R)]

    # Verify Lemma 2.2: (X, Y) recurrence, all-positive tilde-(X, Y) recursion, and mod R_M congruence
    for p in range(6):
        for q in range(6):
            for d in range(1, 7):
                M = p + d
                X, Y = get_XY_polys(p, q, d, R)
                assert poly_add(poly_mul(X, R[q + 1]), poly_mul(Y, R[q])) == G_pqd(p, q, d, R)
                C = get_C_rem(M, d)
                for j in range(1, d + 1):
                    assert poly_rem_frac(poly_add(R[M - j], [-x for x in poly_mul(C[j], R[M - 1])]), R[M]) == []
                Sig = get_Sigma_poly(p, q, d)
                assert poly_rem_frac(poly_add(X, [-x for x in poly_mul(R[M - 1], Sig)]), R[M]) == []
                tX = tilde_poly_w(X, M - 1)
                tY = tilde_poly_w(Y, M)
                assert all(c >= 0 for c in tX) and all(c >= 0 for c in tY)
                if d >= 2:
                    Xp, Yp = get_XY_polys(p, q + 1, d - 1, R)
                    assert X == poly_add(Yp, [Fraction(2 * q + 5, q + 4) * x for x in poly_mul(t1, Xp)])
                    assert Y == poly_add(R[M], [-Fraction(q + 1, q + 4) * x for x in Xp])
                    tXp = tilde_poly_w(Xp, M - 2)
                    tYp = tilde_poly_w(Yp, M - 1)
                    assert tX == poly_add(tYp, [Fraction(2 * q + 5, q + 4) * x for x in poly_mul(t1, tXp)])
                    assert tY == poly_add(tilde_poly_w(R[M], M), [Fraction(q + 1, q + 4) * x for x in tXp])
                # Verify Sigma_{p,q,d} has 0 real roots on R
                assert sturm_distinct_real_root_count(_to_prim_int_poly(Sig))[0] == 0

    # Verify Lemma 2.2 Remark: exact integral formulas for A_{q,j} and C_{M,j}, and exact Z-matrix/Cholesky for q <= p
    def _int_1ms2(poly):
        return sum(poly[k] * Fraction(4, (k + 1) * (k + 3)) for k in range(0, len(poly), 2))

    def _eval_frac(poly, x0):
        acc = Fraction(0)
        for c in reversed(poly):
            acc = acc * x0 + c
        return acc

    def _div_t0_minus_s(poly, t0):
        num = poly_add([_eval_frac(poly, t0)], [-x for x in poly])
        rem = list(num)
        quot = [Fraction(0)] * max(0, len(rem) - 1)
        for k in range(len(rem) - 1, 0, -1):
            c = -rem[k]
            quot[k - 1] = c
            rem[k] += c
            rem[k - 1] -= c * t0
        assert rem[0] == 0
        return quot

    t0 = Fraction(1, 3)
    for q in range(4):
        Aq, _ = get_A_B_assoc(q, 5)
        cq = Fraction((q + 1) * (q + 2) * (q + 3), 8)
        for j in range(1, 6):
            quot = _div_t0_minus_s(R[q + j], t0)
            assert _eval_frac(Aq[j], t0) == cq * _int_1ms2(poly_mul(quot, R[q]))
    for M in (4, 6, 7):
        C = get_C_rem(M, M)
        cM = Fraction(M * (M + 1) * (M + 2), 8)
        quot = _div_t0_minus_s(R[M], t0)
        for j in range(1, M + 1):
            assert _eval_frac(C[j], t0) == cM * _int_1ms2(poly_mul(quot, R[M - j]))

    for p in range(7):
        for q in range(p + 1):
            for d in range(1, 8):
                L = compute_L_matrix_exact(p, q, d)
                Aq, _ = get_A_B_assoc(q, d)
                C = get_C_rem(p + d, d)
                for i in range(d):
                    reconstructed = []
                    for j in range(i + 1):
                        reconstructed = poly_add(reconstructed, [L[i][j] * x for x in Aq[j + 1]])
                    assert reconstructed == C[i + 1], f"L matrix mismatch at ({p},{q},{d}) row {i}"
                assert all(L[i][j] <= 0 for i in range(d) for j in range(i))
                G = [[Fraction(1, 2) * (L[i][j] + L[j][i]) for j in range(d)] for i in range(d)]
                # Exact rational Cholesky LDL^T check
                A = [list(row) for row in G]
                for k in range(d):
                    assert A[k][k] > 0
                    for i in range(k + 1, d):
                        fac = A[i][k] / A[k][k]
                        for j in range(k, d):
                            A[i][j] -= fac * A[k][j]

    # Verify Theorem 2(6): exact d=2 Sigma formula, d=3 25-term positive numerator, and d=4 169-term positive numerator
    for p in range(11):
        for q in range(11):
            assert get_Sigma_poly(p, q, 2) == [Fraction(1), Fraction(0), Fraction((2 * p + 5) * (2 * q + 5), (p + 1) * (q + 4))]

    # Sampling 0 <= p, q <= 5 (6x6 grid) uniquely determines degree-(4,4) d3_num and degree-(3,3) c0_4..c6_4
    d3_num = _d3_disc_numerator_biv()
    assert len(d3_num) == 25 and min(d3_num.values()) >= 112
    for p in range(6):
        for q in range(6):
            S3 = get_Sigma_poly(p, q, 3)
            disc_exact = (4 * S3[0] * S3[4] - S3[2] * S3[2]) * (((p + 1) * (p + 2) * (q + 4) * (q + 5)) ** 2)
            assert disc_exact == _biv_eval(d3_num, p, q)

    d4_neg_delta, (D4, c0_4, c2_4, c4_4, c6_4) = _d4_neg_disc_numerator_biv()
    assert len(d4_neg_delta) == 169 and all(v > 0 for v in d4_neg_delta.values())
    for p in range(6):
        for q in range(6):
            S4 = get_Sigma_poly(p, q, 4)
            dv = _biv_eval(D4, p, q)
            assert [Fraction(_biv_eval(cc, p, q), dv) for cc in (c0_4, c2_4, c4_4, c6_4)] == [S4[0], S4[2], S4[4], S4[6]]
            a, b, c, d_p = S4[6], S4[4], S4[2], S4[0]
            neg_delta_exact = (27 * a * a * d_p * d_p + 4 * a * c ** 3 + 4 * b ** 3 * d_p - b * b * c * c - 18 * a * b * c * d_p) * (dv ** 4)
            assert neg_delta_exact == _biv_eval(d4_neg_delta, p, q)

    # Verify Theorem 2(6) common-root divisibility: gcd(R_{p+1}, R_{q+1}) | G_{p, q, 1}
    for p in range(11):
        for q in range(p, 11):
            g_com = poly_gcd_frac(R[p + 1], R[q + 1])
            gpq1 = G_pqd(p, q, 1, R)
            assert poly_rem_frac(gpq1, g_com) == []

    # Verify Turan remainder identity: G_{p, p, 2} == -2m/(m+3) R_{m-1}^2 (mod R_m) for m = p+1
    for p in range(12):
        m = p + 1
        gp2 = G_pqd(p, p, 2, R)
        rhs = [-Fraction(2 * m, m + 3) * x for x in poly_mul(R[m - 1], R[m - 1])]
        assert poly_rem_frac(gp2, R[m]) == poly_rem_frac(rhs, R[m])

    # Verify S_{p, q, d}(z) negative real-rootedness and Narayana correspondence for 0 <= p, q, d <= 12
    for p in range(13):
        for q in range(p, 13):
            for d in range(13):
                s = S_pqd(p, q, d)
                assert is_strictly_negative_real_rooted_exact(s), f"S({p},{q},{d}) failed!"
                assert is_log_concave_no_internal_zeros(s)

    # Additional extended checks for newly proved families: (2,0) up to d<=16, and d in {2,3,4} up to p,q<=14
    for d in range(13, 17):
        s20 = S_pqd(2, 0, d)
        assert is_strictly_negative_real_rooted_exact(s20) and is_log_concave_no_internal_zeros(s20)
    for d in (2, 3, 4):
        for p in range(15):
            for q in range(p, 15):
                if p <= 12 and q <= 12:
                    continue
                sd = S_pqd(p, q, d)
                assert is_strictly_negative_real_rooted_exact(sd) and is_log_concave_no_internal_zeros(sd)

    # Verify R_{n, 2}^{(2)}(x) correspondence with (p=1, q=1)
    for n in range(4, 14):
        d = n - 4
        # sum_{i=0}^d N_{2+i}(x) N_{2+d-i}(x) == x^2 * (1+x)^{n-2} S_{1, 1, d}(x/(1+x)^2)
        nar_sum = []
        for i in range(d + 1):
            nar_sum = poly_add(nar_sum, poly_mul(get_Narayana(2 + i), get_Narayana(2 + d - i)))
        s11 = S_pqd(1, 1, d)
        from_s = [0, 0] + D_from_Gamma(s11, n - 1)
        assert nar_sum == from_s, f"R_{{n,2}}^(2) mismatch at n={n}"
        assert is_strictly_negative_real_rooted_exact(nar_sum[2:])

    return {
        "max_m_bridge": max_m,
        "max_d_identities": max_d,
        "r2_exhaustive_bound": 12,
        "d3_pos_terms": len(d3_num),
        "d4_pos_terms": len(d4_neg_delta),
    }


def strictly_interlaces_exact(B, A):
    """Exact deterministic Sturm Cauchy-index check of strict interlacing B <= A.

    Verifies A has simple negative real roots, B has nonnegative/negative real roots
    (lc > 0), gcd(A, B) = 1, deg A - deg B in {0, 1}, and Cauchy index
    I_{-inf}^{+inf}(B/A) == deg A (so B(r_j)/A'(r_j) > 0 at every root r_j of A).
    """
    A = poly_strip(A)
    B = poly_strip(B)
    if not A or not B:
        return False
    assert all(isinstance(c, int) and not isinstance(c, bool) for c in A)
    assert all(isinstance(c, int) and not isinstance(c, bool) for c in B)
    da, db = len(A) - 1, len(B) - 1
    if da - db not in (0, 1) or A[-1] <= 0 or B[-1] <= 0:
        return False
    if not is_negative_real_rooted_exact(A) or not is_negative_real_rooted_exact(B):
        return False
    if da == 0:
        return True
    if sturm_distinct_real_root_count(A) != (da, da):
        return False
    if len(poly_gcd_int(A, B)) != 1:
        return False
    seq = [poly_prim(A), poly_prim(B)]
    while len(seq[-1]) > 1:
        r = poly_pseudo_rem_int(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-x for x in r])
    signs_plus = [p[-1] for p in seq]
    signs_minus = [((-1) ** (len(p) - 1)) * p[-1] for p in seq]
    return _sign_changes(signs_minus) - _sign_changes(signs_plus) == da


def check_interlacing_sequence(P):
    """Exact verification of P_{k+1} <= P_k across all consecutive indices."""
    for pk in P:
        if pk:
            assert is_negative_real_rooted_exact(pk)
    for k in range(len(P) - 1):
        A, B = P[k], P[k + 1]
        if not A or not B:
            continue
        if not strictly_interlaces_exact(B, A):
            return False
    return True


def verify_theorem3_paths_and_R():
    """Verify Legendre derivative formula for B_{p, k}(z), interlacing, tree correspondence, and Theorem 4."""
    Leg = get_Legendre_table(12)

    P = [[1], [1]]
    for p in range(1, 10):
        deriv = Leg[p + 1]
        for k in range(p + 1):
            deriv = poly_deriv(deriv)
            lhs = eval_in_s(P[k], p - k)
            coeff = Fraction(math.factorial(p) * (2 ** (k + 1)) * (k + 1), math.factorial(p + k + 2))
            rhs = [coeff * x for x in deriv]
            assert lhs == rhs, f"B_{{{p},{k}}} Legendre identity mismatch"
            assert is_strictly_negative_real_rooted_exact(P[k])
        assert check_interlacing_sequence(P), f"Interlacing failed at path({p})"
        RP = biv_root_z(P)
        for k in range(len(P)):
            assert is_strictly_negative_real_rooted_exact(RP[k])
            if len(RP[k]) - len(P[k]) in (0, 1):
                assert strictly_interlaces_exact(P[k], RP[k]), f"Theorem 4 P_k <= R(P)_k failed at p={p}, k={k}"
        if RP[-1]:
            assert is_strictly_negative_real_rooted_exact(RP[-1])
        P = RP

    # Also verify Theorem 4 on path*(q+1) = R^q(R(L*)) up to q=8
    # Note: path*(q) has P_0 divisible by z (marked leaf l*), so k=0 exhibits weak interlacing at z=0
    # and strict interlacing on P_0/z <= R(P)_0/z, while k>=1 satisfies strict interlacing P_k <= R(P)_k.
    Ps = [[], [1]]
    for q in range(1, 9):
        RPs = biv_root_z(Ps)
        assert check_interlacing_sequence(RPs), f"Interlacing failed at path*({q})"
        for k in range(len(Ps)):
            if Ps[k] and len(RPs[k]) - len(Ps[k]) in (0, 1):
                if Ps[k][0] == 0:
                    assert RPs[k][0] == 0 and strictly_interlaces_exact(Ps[k][1:], RPs[k][1:]), (
                        f"Theorem 4 failed on path*({q}), k={k} (after factoring z)"
                    )
                else:
                    assert strictly_interlaces_exact(Ps[k], RPs[k]), f"Theorem 4 failed on path*({q}), k={k}"
        Ps = RPs

    # Verify r=2 tree correspondence: [t^0] R^d(P_{path(q)} * R(t * P_{path(p)})) == z S_{p,q,d}(z)
    # AND cross-check build_T_pqd(p, q, d) directly at exact rational z = x(1-x) points (including T_{4,3,4}!).
    path_polys = [[[1]]]
    for _ in range(5):
        path_polys.append(biv_root_z(path_polys[-1]))
    for p in range(6):
        for q in range(6):
            cur = biv_mul(path_polys[q], biv_root_z([[]] + path_polys[p]))
            assert cur[0] == [0] + S_pqd(p, q, 0)
            for d in range(1, 6):
                cur = biv_root_z(cur)
                assert cur[0] == [0] + S_pqd(p, q, d)

    def _eval_poly(poly, x0):
        acc = Fraction(0)
        for c in reversed(poly):
            acc = acc * x0 + c
        return acc

    for p, q, d in [(1, 1, 1), (2, 1, 2), (1, 2, 2), (4, 3, 4)]:
        ch, mk, roots, N = build_T_pqd(p, q, d)
        zS = [0] + S_pqd(p, q, d)
        for x_num in range(2, 8):
            xv = Fraction(1, x_num)
            yv = 1 - xv
            zv = xv * yv
            val = eval_forest_open_xy(ch, mk, roots, {v: [xv] for v in range(N)}, {v: [yv] for v in range(N)})[0]
            assert len(val) == 1 and val[0] == _eval_poly(zS, zv), f"build_T_pqd mismatch at ({p},{q},{d})"

    return {"max_p_legendre": 9, "max_q_pathstar": 8, "max_pqd_tree": 5}


def verify_negative_controls():
    """Verify exact Sturm & log-concavity checkers reject known non-real-rooted / non-LC cases."""
    assert not is_real_rooted_exact([1, 0, 1])        # z^2 + 1
    assert not is_real_rooted_exact([2, 2, 1])        # z^2 + 2z + 2
    assert not is_real_rooted_exact([1, 60, 660, 2200, 2310])
    assert not is_real_rooted_exact([14, 1232, 20574, 106416, 173208])  # T_{4,3,4} specialization
    # Negative control for strict interlacing direction & non-interlacing breaking Theorem 4
    assert not strictly_interlaces_exact([1, 2], [1, 1])   # 2z+1 has root -1/2 > -1 (wrong direction)
    assert strictly_interlaces_exact([2, 1], [1, 1])       # z+2 has root -2 < -1 (correct direction)
    # Non-interlacing P where R(P)_0 = P_0 + z P_1 loses real-rootedness:
    # P_0 = (z+10)(z+20) = 200 + 30z + z^2, P_1 = 200*(z+1) = 200 + 200z (root -1 > -10 violates P_1 <= P_0)
    P_bad = [[200, 30, 1], [200, 200]]
    assert not strictly_interlaces_exact(P_bad[1], P_bad[0])
    RP_bad = biv_root_z(P_bad)
    assert RP_bad[0] == [200, 230, 201] and not is_real_rooted_exact(RP_bad[0])
    # Negative control for Lemma 2.2 Z-matrix condition: q > p breaks L[i][j] <= 0
    L_bad = compute_L_matrix_exact(0, 5, 6)
    assert any(L_bad[i][j] > 0 for i in range(6) for j in range(i))
    # Negative control for Sigma_{0,0,3} positivity: perturbing t^2 term creates real roots
    sig003 = get_Sigma_poly(0, 0, 3)
    sig003_bad = poly_add(sig003, [Fraction(0), Fraction(0), Fraction(-20)])
    assert sturm_distinct_real_root_count(_to_prim_int_poly(sig003_bad))[0] == 4
    # Negative control for Hurwitz recurrence sign: wrong sign on (q+1)/(q+4) breaks Y_{p,q,d}
    R6 = get_R_jacobi_table(8)
    X213, Y213 = get_XY_polys(2, 1, 3, R6)
    Xp222, _ = get_XY_polys(2, 2, 2, R6)
    assert Y213 != poly_add(R6[5], [Fraction(2, 5) * x for x in Xp222])
    # Defant Prop 9.5 non-log-concave arbitrary polytope: (1+x)^2 (tilde{N}_22(x) + 9 (1+x)^22)
    N23 = get_Narayana(23)[1:]  # tilde{N}_22(x)
    p22 = [math.comb(22, j) for j in range(23)]
    inner = poly_add(N23, [9 * c for c in p22])
    poly_prop95 = poly_mul([1, 2, 1], inner)
    assert poly_prop95[:3] == [10, 471, 22472]
    assert not is_log_concave_no_internal_zeros(poly_prop95)
    return True


def run_all():
    res1 = verify_theorem1_question92()
    res2 = verify_theorem2_jacobi_and_r2()
    res3 = verify_theorem3_paths_and_R()
    neg = verify_negative_controls()
    return {"theorem1": res1, "theorem2": res2, "theorem3": res3, "negative_controls": neg}


if __name__ == "__main__":
    summary = run_all()
    print("ALL VERIFICATIONS PASSED:", summary, flush=True)
