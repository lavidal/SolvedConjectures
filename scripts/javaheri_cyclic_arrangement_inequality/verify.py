"""
Exact rational & symbolic verification script for:
  "Disproof of Javaheri's Cyclic Arrangement Inequality Conjecture (arXiv:2610.33653)
   and Exact Resolution of n=2 and the Open Polynomial Subcases (1,2), (1,3), (2,2)"

Zero floating-point arithmetic is used anywhere in this script.
All checks use Python int, fractions.Fraction, and exact sympy.Rational algebra.
"""

from fractions import Fraction
import itertools
import json
import os
import sympy as sp


def exact_ldlt(mat):
    """Exact rational LDL^T decomposition of a symmetric Fraction matrix.
    Returns (L, D) and raises AssertionError if not symmetric or any pivot <= 0.
    """
    n = len(mat)
    for i in range(n):
        assert len(mat[i]) == n
        for j in range(i + 1, n):
            assert mat[i][j] == mat[j][i], f"Matrix not symmetric at ({i},{j})"
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = mat[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        assert s > 0, f"Pivot D[{j}] = {s} is not strictly positive!"
        D[j] = s
        inv_s = Fraction(1) / s
        for i in range(j + 1, n):
            num = mat[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num * inv_s
    return L, D


def check_integer_ineq(x, a, b):
    """Exact integer evaluation of LHS - RHS when a, b, and c=(1+a+b)/2 are integers."""
    n = len(x)
    assert (1 + a + b) % 2 == 0
    c = (1 + a + b) // 2
    s1 = sum(x)
    sab = sum((x[i] ** a) * (x[(i + 1) % n] ** b) for i in range(n))
    sc = sum(xi ** c for xi in x)
    return s1 * sab, sc * sc


def verify_counterexamples():
    print("[1/5] Verifying exact integer/rational counterexamples...")
    # 1. Boundary n=3: (a,b) = (1, 6), c = 4, x = (2, 3, 4)
    assert (1 + 6 - 1) ** 2 == 6 * 1 * 6  # N*(1,6) = 3
    lhs, rhs = check_integer_ineq([2, 3, 4], 1, 6)
    assert lhs == 126018 and rhs == 124609 and lhs - rhs == 1409 > 0

    # 2. Strict-interior n=3: (a,b) = (2, 9), c = 6, x = (5, 6, 7)
    assert (2 + 9 - 1) ** 2 == 100 < 108 == 6 * 2 * 9  # strict interior of N* = 3
    assert 4 * 2 * 9 == 72 < 100  # 8ab sin^2(pi/4) = 4ab < (a+b-1)^2 -> N*(2,9) = 3
    lhs, rhs = check_integer_ineq([5, 6, 7], 2, 9)
    assert lhs == 32406756786 and rhs == 32374804900 and lhs - rhs == 31951886 > 0

    # 2b. Additional strict-interior integer n=3 pairs (3, 13) and (4, 17)
    assert (3 + 13 - 1) ** 2 == 225 < 234 == 6 * 3 * 13 and 4 * 3 * 13 == 156 < 225
    y3_13 = [17, 19, 20]
    s1_313 = sum(v ** 2 for v in y3_13)
    sab_313 = sum((y3_13[i] ** 6) * (y3_13[(i + 1) % 3] ** 26) for i in range(3))
    sc_313 = sum(v ** 17 for v in y3_13)
    assert s1_313 * sab_313 > sc_313 * sc_313

    assert (4 + 17 - 1) ** 2 == 400 < 408 == 6 * 4 * 17 and 4 * 4 * 17 == 272 < 400
    lhs_417, rhs_417 = check_integer_ineq([6, 7, 8], 4, 17)
    assert lhs_417 > rhs_417

    # 3. Boundary n=4: (a,b) = (1, 4), c = 3, x = (7, 9, 10, 7)
    assert (1 + 4 - 1) ** 2 == 16 == 4 * 1 * 4  # N*(1,4) = 4
    lhs, rhs = check_integer_ineq([7, 9, 10, 7], 1, 4)
    assert lhs == 5832552 and rhs == 5832225 and lhs - rhs == 327 > 0

    # 4. Symmetric boundary n=4: (a,b) = (1/4, 1/4), c = 3/4, x_i = y_i^4, y = (11, 10, 11, 13)
    assert (Fraction(1, 4) + Fraction(1, 4) - 1) ** 2 == Fraction(1, 4) == 4 * Fraction(1, 4) * Fraction(1, 4)
    y = [11, 10, 11, 13]
    s1 = sum(yi ** 4 for yi in y)
    sab = sum(y[i] * y[(i + 1) % 4] for i in range(4))
    sc = sum(yi ** 3 for yi in y)
    assert s1 * sab == 34328558 and sc * sc == 34327881 and s1 * sab - sc * sc == 677 > 0

    # 5. Strict-interior n=4: (a,b) = (501/500, 1999/500), c = 3, x_i = y_i^500, y = (49971, 49993, 50000, 49969)
    a_r, b_r = Fraction(501, 500), Fraction(1999, 500)
    assert (a_r + b_r - 1) ** 2 == 16 < 4 * a_r * b_r  # strict interior of N* = 4
    y4 = [49971, 49993, 50000, 49969]
    s1_4 = sum(yi ** 500 for yi in y4)
    sab_4 = sum((y4[i] ** 501) * (y4[(i + 1) % 4] ** 1999) for i in range(4))
    sc_4 = sum(yi ** 1500 for yi in y4)
    assert s1_4 * sab_4 > sc_4 * sc_4

    # 6. N* + 1 witnesses for (1,2), (1,3), (2,2):
    lhs_12_7, rhs_12_7 = check_integer_ineq([21, 21, 20, 19, 19, 20, 21], 1, 2)
    assert lhs_12_7 == 8096361 and rhs_12_7 == 8094025 and lhs_12_7 - rhs_12_7 == 2336 > 0

    y13_5 = [21, 20, 19, 19, 20]
    s1 = sum(v ** 2 for v in y13_5)
    sab = sum((y13_5[i] ** 2) * (y13_5[(i + 1) % 5] ** 6) for i in range(5))
    sc = sum(v ** 5 for v in y13_5)
    assert s1 * sab == 238379582219883 and sc * sc == 238279326817401 and s1 * sab - sc * sc == 100255402482 > 0

    y22_6 = [52, 51, 49, 48, 49, 51]
    s1 = sum(v ** 2 for v in y22_6)
    sab = sum((y22_6[i] ** 4) * (y22_6[(i + 1) % 6] ** 4) for i in range(6))
    sc = sum(v ** 5 for v in y22_6)
    assert s1 * sab == 3574854134130510792 and sc * sc == 3572134020081000000 and s1 * sab - sc * sc == 2720114049510792 > 0
    print("   OK: all 8 exact counterexample witnesses verified.")


def verify_symbolic_variations():
    print("[2/5] Verifying exact symbolic expansions (n=3 cubic, n=4 quartic, n=2 cosh)...")
    a, b, eps, u = sp.symbols("a b eps u", real=True)
    c = (1 + a + b) / 2

    # n=3 cubic expansion on (a+b-1)^2 = 6ab
    vs = [2, -1, -1]
    xs3 = [1 + eps * v for v in vs]
    diff3 = sp.series(sum(xs3) * sum(xs3[i] ** a * xs3[(i + 1) % 3] ** b for i in range(3)) - sum(x ** c for x in xs3) ** 2, eps, 0, 4)
    assert sp.simplify(diff3.coeff(eps, 0)) == 0
    assert sp.simplify(diff3.coeff(eps, 1)) == 0
    assert sp.simplify(diff3.coeff(eps, 2) - sp.Rational(9, 2) * ((a + b - 1) ** 2 - 6 * a * b)) == 0
    c3 = sp.expand(diff3.coeff(eps, 3))
    # Verify c3 - 9/4*(a+b-1)^2 is divisible by (a+b-1)^2 - 6*a*b:
    rem = sp.rem(sp.Poly(c3 - sp.Rational(9, 4) * (a + b - 1) ** 2, a, b),
                 sp.Poly((a + b - 1) ** 2 - 6 * a * b, a, b))
    assert rem == 0, f"Unexpected remainder: {rem}"

    # n=4 quartic along sqrt(a)+sqrt(b)=1 (a=u^2, b=(1-u)^2)
    d2 = (u - 2) * (u + 1) / 2
    xs4 = [1 + d2 * eps ** 2, 1 + eps, 1 + d2 * eps ** 2, 1 - eps]
    c4_u = sp.series(
        sum(xs4) * sum(xs4[i] ** (u ** 2) * xs4[(i + 1) % 4] ** ((1 - u) ** 2) for i in range(4))
        - sum(x ** ((1 + u ** 2 + (1 - u) ** 2) / 2) for x in xs4) ** 2,
        eps, 0, 5
    ).coeff(eps, 4)
    expected_c4 = -u ** 2 * (u - 1) ** 2 * (10 * u ** 2 - 10 * u + 1) / 3
    assert sp.simplify(c4_u - expected_c4) == 0

    # n=4 (1, 4) at theta = pi/4: c_th = s_th = 1/sqrt(2) -> rescale eps -> eps/sqrt(2), or use exact rational (1,1,-1,-1)!
    # With v = (1, 1, -1, -1) (norm^2 = 4 instead of 2), d2 = -3/2 gives 4 * 4 = +16!
    xs4_14 = [1 + eps - sp.Rational(3, 2) * eps ** 2,
              1 + eps + sp.Rational(3, 2) * eps ** 2,
              1 - eps - sp.Rational(3, 2) * eps ** 2,
              1 - eps + sp.Rational(3, 2) * eps ** 2]
    diff_14 = sp.series(sum(xs4_14) * sum(xs4_14[i] * xs4_14[(i + 1) % 4] ** 4 for i in range(4)) - sum(x ** 3 for x in xs4_14) ** 2, eps, 0, 5)
    assert diff_14.coeff(eps, 2) == 0 and diff_14.coeff(eps, 3) == 0 and diff_14.coeff(eps, 4) == 16

    # n=2 identity: Z - (X + Y) == 8ab - (a+b-1)^2
    X = (1 + a - b) ** 2
    Y = (1 - a + b) ** 2
    Z = (1 + a + b) ** 2
    assert sp.expand(Z - (X + Y) - (8 * a * b - (a + b - 1) ** 2)) == 0
    cosh_diff = sp.series(2 * sp.cosh((1 + a - b) * u / 2) + 2 * sp.cosh((1 - a + b) * u / 2)
                          - 2 * sp.cosh((1 + a + b) * u / 2) - 2, u, 0, 11)
    for k in range(1, 6):
        coeff = cosh_diff.coeff(u, 2 * k)
        expected = sp.Rational(1, 2 ** (2 * k - 1) * sp.factorial(2 * k)) * (X ** k + Y ** k - Z ** k)
        assert sp.expand(coeff - expected) == 0
    print("   OK: all exact symbolic variation and n=2 identities verified.")


def verify_12_n6(cert):
    print("[3/5] Verifying (a,b) = (1,2) at n = 6 exact rational SOS...")
    n = 6
    mon2 = [(i, j) for i in range(n) for j in range(i, n)]
    M = len(mon2)
    mon4 = list(itertools.combinations_with_replacement(range(n), 4))
    idx4 = {m: k for k, m in enumerate(mon4)}
    D4 = len(mon4)

    U_rat = [[Fraction(x[0], x[1]) for x in row] for row in cert["U_rat"]]
    H_ex = [[Fraction(x[0], x[1]) for x in row] for row in cert["H_exact"]]
    assert len(U_rat) == M and all(len(row) == 18 for row in U_rat)
    assert len(H_ex) == 18

    # Check V_18 conditions on columns of U_rat: q(1)=0 and grad q(1) perp W_{k=1}
    w1 = [2, 1, -1, -2, -1, 1]
    w2 = [0, 1, 1, 0, -1, -1]
    for col in range(18):
        assert sum(U_rat[a][col] for a in range(M)) == 0
        assert sum(U_rat[a][col] * (w1[mon2[a][0]] + w1[mon2[a][1]]) for a in range(M)) == 0
        assert sum(U_rat[a][col] * (w2[mon2[a][0]] + w2[mon2[a][1]]) for a in range(M)) == 0

    # Verify rank(U_rat) == 18 and every (x_i - x_j)^2 in col(U_rat) (already dim 18 = 21 - 3!)
    U_sp = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in U_rat])
    assert U_sp.rank() == 18

    # Exact rational LDL^T on H_ex:
    _, D_piv = exact_ldlt(H_ex)
    assert len(D_piv) == 18 and all(d > 0 for d in D_piv)

    # Compute G = U_rat * H_ex * U_rat^T in exact Fraction arithmetic:
    UH = [[sum(U_rat[a][p] * H_ex[p][q] for p in range(18)) for q in range(18)] for a in range(M)]
    G = [[sum(UH[a][q] * U_rat[b][q] for q in range(18)) for b in range(M)] for a in range(M)]

    poly = [Fraction(0)] * D4
    for a in range(M):
        for b in range(M):
            poly[idx4[tuple(sorted(mon2[a] + mon2[b]))]] += G[a][b]

    target = [Fraction(0)] * D4
    for i in range(n):
        target[idx4[(i, i, i, i)]] += 1
        for j in range(i + 1, n):
            target[idx4[(i, i, j, j)]] += 2
    for k in range(n):
        for i in range(n):
            j = (i + 1) % n
            target[idx4[tuple(sorted([k, i, j, j]))]] -= 1

    assert poly == target, "Polynomial mismatch for (1,2) n=6!"
    print("   OK: 18/18 LDL^T pivots > 0 and all 126 monomials match identically.")


def H_to_G_frac(H, M):
    R = M - 1
    assert len(H) == R and all(len(row) == R for row in H)
    G = [[Fraction(0)] * M for _ in range(M)]
    for i in range(R):
        for j in range(R):
            G[i][j] = H[i][j]
    for i in range(R):
        s = -sum(H[i][j] for j in range(R))
        G[i][R] = s
        G[R][i] = s
    G[R][R] = sum(H[i][j] for i in range(R) for j in range(R))
    return G


def verify_13_n4(cert):
    print("[4/5] Verifying (a,b) = (1,3) at n = 4 exact rational Putinar SOS...")
    n = 4
    mon5 = list(itertools.combinations_with_replacement(range(n), 5))
    M5 = len(mon5)
    mon4 = list(itertools.combinations_with_replacement(range(n), 4))
    M4 = len(mon4)
    mon10 = list(itertools.combinations_with_replacement(range(n), 10))
    idx10 = {m: k for k, m in enumerate(mon10)}
    D10 = len(mon10)

    H0 = [[Fraction(x[0], x[1]) for x in row] for row in cert["H0"]]
    H1 = [[Fraction(x[0], x[1]) for x in row] for row in cert["H1_adj"]]
    H2 = [[Fraction(x[0], x[1]) for x in row] for row in cert["H2_opp"]]

    _, D0 = exact_ldlt(H0)
    _, D1 = exact_ldlt(H1)
    _, D2 = exact_ldlt(H2)
    assert len(D0) == 55 and len(D1) == 34 and len(D2) == 34

    G0 = H_to_G_frac(H0, M5)
    G1 = H_to_G_frac(H1, M4)
    G2 = H_to_G_frac(H2, M4)

    def shift_t(tup, s):
        return tuple(sorted((x + s) % n for x in tup))

    poly = [Fraction(0)] * D10
    for a in range(M5):
        for b in range(M5):
            poly[idx10[tuple(sorted(mon5[a] + mon5[b]))]] += G0[a][b]
    for s in range(4):
        for a in range(M4):
            for b in range(M4):
                poly[idx10[tuple(sorted(shift_t(mon4[a] + mon4[b], s) + (s, (s + 1) % 4)))]] += G1[a][b]
    for s in range(2):
        for a in range(M4):
            for b in range(M4):
                poly[idx10[tuple(sorted(shift_t(mon4[a] + mon4[b], s) + (s, (s + 2) % 4)))]] += G2[a][b]

    target = [Fraction(0)] * D10
    for i in range(n):
        target[idx10[(i,) * 10]] += 1
        for j in range(i + 1, n):
            target[idx10[tuple(sorted((i,) * 5 + (j,) * 5))]] += 2
    for k in range(n):
        for i in range(n):
            j = (i + 1) % n
            target[idx10[tuple(sorted((k, k, i, i) + (j,) * 6))]] -= 1

    assert poly == target, "Polynomial mismatch for (1,3) n=4!"
    print("   OK: 55+34+34 LDL^T pivots > 0 and all 286 monomials match identically.")


def verify_22_n5(cert):
    print("[5/5] Verifying (a,b) = (2,2) at n = 5 spectral bound + Putinar SOS...")
    # Exact algebraic check that cos(2*pi/5) = (sqrt(5)-1)/4 < 1/3:
    # (sqrt(5)-1)/4 < 1/3 <=> 3*sqrt(5) < 7 <=> 45 < 49.
    assert 9 * 5 < 7 * 7

    n = 5
    mon5 = list(itertools.combinations_with_replacement(range(n), 5))
    M5 = len(mon5)
    mon4 = list(itertools.combinations_with_replacement(range(n), 4))
    M4 = len(mon4)
    mon10 = list(itertools.combinations_with_replacement(range(n), 10))
    idx10 = {m: k for k, m in enumerate(mon10)}
    D10 = len(mon10)

    H0 = [[Fraction(x[0], x[1]) for x in row] for row in cert["H0"]]
    H1 = [[Fraction(x[0], x[1]) for x in row] for row in cert["H1"]]

    _, D0 = exact_ldlt(H0)
    _, D1 = exact_ldlt(H1)
    assert len(D0) == 125 and len(D1) == 69

    G0 = H_to_G_frac(H0, M5)
    G1 = H_to_G_frac(H1, M4)

    poly = [Fraction(0)] * D10
    for a in range(M5):
        for b in range(M5):
            poly[idx10[tuple(sorted(mon5[a] + mon5[b]))]] += G0[a][b]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for i, j in pairs:
        perm = [i, j] + [k for k in range(n) if k != i and k != j]
        for a in range(M4):
            ma = tuple(perm[x] for x in mon4[a])
            for b in range(M4):
                mb = tuple(perm[x] for x in mon4[b])
                poly[idx10[tuple(sorted(ma + mb + (i, j)))]] += G1[a][b]

    target = [Fraction(0)] * D10
    for i in range(n):
        target[idx10[(i,) * 10]] += 15
        for j in range(i + 1, n):
            target[idx10[tuple(sorted((i,) * 5 + (j,) * 5))]] += 30
    for k in range(n):
        for i in range(n):
            target[idx10[tuple(sorted((k, k) + (i,) * 8))]] -= 7
            for j in range(i + 1, n):
                target[idx10[tuple(sorted((k, k) + (i,) * 4 + (j,) * 4))]] -= 4

    assert poly == target, "Polynomial mismatch for (2,2) n=5!"
    print("   OK: 125+69 LDL^T pivots > 0 and all 1001 monomials match identically.")


def main():
    verify_counterexamples()
    verify_symbolic_variations()
    cert_path = os.path.join(os.path.dirname(__file__), "sos_certificates.json")
    with open(cert_path, "r") as f:
        certs = json.load(f)
    verify_12_n6(certs["1_2_n6"])
    verify_13_n4(certs["1_3_n4"])
    verify_22_n5(certs["2_2_n5"])
    print("\nALL VERIFICATION CHECKS PASSED (ZERO FLOATS USED).")


if __name__ == "__main__":
    main()
