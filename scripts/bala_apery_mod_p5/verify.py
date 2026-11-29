"""Exact deterministic verifier for Peter Bala's mod p^5 Apéry supercongruences,
the disproof of OEIS A357567 Conjecture 4, and the Theorem 4 characterization.

Uses ONLY exact integer and rational (fractions.Fraction) arithmetic — zero floats.
Verifies every intermediate lemma (Lemmas 1-7), Theorem 1, Corollary 2 (all 12 rows
C1(a)-C6(b)), Theorem 3 (disproof of A357567 Conj 4), Theorem 4 (S_58 characterization
outside the (i>=10, j>=7) corner + FiniteBaseCertificate + minimal counterexample
n = 46875), and explicit negative controls.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Callable, List, Tuple


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def primes_up_to(limit: int) -> List[int]:
    return [n for n in range(2, limit + 1) if is_prime(n)]


def exact_div(num: int, den: int) -> int:
    """Exact integer division asserting den > 0 and den | num."""
    assert den > 0, f"Denominator must be positive, got {den}"
    assert num % den == 0, f"Non-exact division: {num} is not divisible by {den}"
    return num // den


def vp(x: int, p: int) -> int:
    """Exact p-adic valuation of a nonzero integer x for base p >= 2."""
    assert p >= 2, f"Base p must be >= 2, got {p}"
    assert x != 0, "vp(0) is undefined"
    x = abs(x)
    v = 0
    while x % p == 0:
        x = exact_div(x, p)
        v += 1
    return v


def apery_A(n: int) -> int:
    """OEIS A005259: A(n) = sum_{k=0}^n C(n,k)^2 * C(n+k,k)^2."""
    return sum((math.comb(n, k) ** 2) * (math.comb(n + k, k) ** 2) for k in range(n + 1))


def apery_B(n: int) -> int:
    """OEIS A005258: B(n) = sum_{k=0}^n C(n,k)^2 * C(n+k,k)."""
    return sum((math.comb(n, k) ** 2) * math.comb(n + k, k) for k in range(n + 1))


def apery_B_dual(n: int) -> int:
    """Dual representation of B(n): sum_{k=0}^n (-1)^(n-k) * C(n,k) * C(n+k,k)^2."""
    return sum(
        ((-1) ** (n - k)) * math.comb(n, k) * (math.comb(n + k, k) ** 2)
        for k in range(n + 1)
    )


def H_mod(p: int, s: int, mod: int) -> int:
    """Exact harmonic sum H_s = sum_{k=1}^{p-1} k^{-s} (mod mod)."""
    return sum(pow(k, -s, mod) for k in range(1, p)) % mod


def verify_lemma_1_dual_B(max_n: int = 35) -> int:
    """Verify Lemma 1 (Dual binomial identity for B(n)) and the forward-difference identity."""
    checks = 0
    # Forward-difference identity: sum_{m=0}^d (-1)^(d-m) C(d,m) C(a+m, n) = C(a, n-d)
    for n in range(12):
        for a in range(n, n + 8):
            for d in range(n + 1):
                lhs = sum(((-1) ** (d - m)) * math.comb(d, m) * math.comb(a + m, n) for m in range(d + 1))
                rhs = math.comb(a, n - d)
                assert lhs == rhs, f"Forward diff failed at n={n}, a={a}, d={d}"
                checks += 1
    # Dual B(n) identity
    for n in range(max_n + 1):
        assert apery_B(n) == apery_B_dual(n), f"Dual B failed at n={n}"
        checks += 1
    return checks


def verify_lemma_2_harmonic(primes: List[int]) -> int:
    """Verify Lemma 2 (Elementary harmonic congruences for primes p >= 7)."""
    checks = 0
    for p in primes:
        if p < 7:
            continue
        mod5 = p ** 5
        mod4 = p ** 4
        mod2 = p ** 2
        H1 = H_mod(p, 1, mod5)
        H2 = H_mod(p, 2, mod5)
        H3 = H_mod(p, 3, mod5)
        H4 = H_mod(p, 4, mod5)
        # (1) p | H_s for s = 1, 2, 3, 4
        for s, val in [(1, H1), (2, H2), (3, H3), (4, H4)]:
            assert val % p == 0, f"p | H_{s} failed at p={p}"
            checks += 1
        # (2) p^2 | H_3
        assert H3 % mod2 == 0, f"p^2 | H_3 failed at p={p}"
        checks += 1
        # (3) 2*H1 + p*H2 == 0 (mod p^4), p^2 | H1, and 2*p*H1 == -p^2*H2 (mod p^5)
        assert (2 * H1 + p * H2) % mod4 == 0, f"2H1 + pH2 mod p^4 failed at p={p}"
        assert H1 % mod2 == 0, f"p^2 | H1 failed at p={p}"
        assert (2 * p * H1 + p * p * H2) % mod5 == 0, f"2pH1 + p^2 H2 mod p^5 failed at p={p}"
        checks += 3
        # Exact per-term rational identity: 1/k + 1/(p-k) + p/k^2 + p^2/k^3 + p^3/k^4 = p^4/(k^4(p-k))
        if p <= 23:
            for k in range(1, p):
                lhs = (
                    Fraction(1, k)
                    + Fraction(1, p - k)
                    + Fraction(p, k ** 2)
                    + Fraction(p ** 2, k ** 3)
                    + Fraction(p ** 3, k ** 4)
                )
                rhs = Fraction(p ** 4, (k ** 4) * (p - k))
                assert lhs == rhs
                checks += 1
        # (4) S_{2,2} == 0 (mod p) and S_{3,1} == 0 (mod p)
        h1_p = 0
        h2_p = 0
        S22 = 0
        S31 = 0
        for k in range(1, p):
            ik = pow(k, -1, p)
            ik2 = (ik * ik) % p
            S22 = (S22 + h2_p * ik2) % p
            S31 = (S31 + h1_p * ik2 * ik) % p
            h1_p = (h1_p + ik) % p
            h2_p = (h2_p + ik2) % p
        assert S22 == 0, f"S22 mod p failed at p={p}"
        assert S31 == 0, f"S31 mod p failed at p={p}"
        checks += 2
    return checks


def verify_lemma_3_central_binom(primes: List[int]) -> int:
    """Verify Lemma 3: C(a*p, p) == a - a^2*(a-1)/2 * W (mod p^5) for p >= 7, a = 1..5."""
    checks = 0
    for p in primes:
        if p < 7:
            continue
        mod5 = p ** 5
        H2 = H_mod(p, 2, mod5)
        W = (p * p * H2) % mod5
        for a in range(1, 6):
            lhs = math.comb(a * p, p) % mod5
            rhs = (a - exact_div(a * a * (a - 1), 2) * W) % mod5
            assert lhs == rhs, f"C({a}*p, p) mod p^5 failed at p={p}"
            checks += 1
        # Check finite differences (2) and (3)
        fd3 = (-3 * math.comb(p, p) + 3 * math.comb(2 * p, p) - math.comb(3 * p, p)) % mod5
        fd4 = (
            4 * math.comb(p, p)
            - 6 * math.comb(2 * p, p)
            + 4 * math.comb(3 * p, p)
            - math.comb(4 * p, p)
        ) % mod5
        assert fd3 == (3 * W) % mod5, f"fd3 failed at p={p}"
        assert fd4 == 0, f"fd4 failed at p={p}"
        checks += 2
    return checks


def verify_lemma_4_gx_identities(primes: List[int]) -> int:
    """Verify Lemma 4: g(x) polynomial identities, weight-4 triple harmonic sum, and 2*p^3*S_{2,1} == 3*W (mod p^5)."""
    checks = 0
    for p in primes:
        if p < 7:
            continue
        mod5 = p ** 5
        mod2 = p ** 2
        H2 = H_mod(p, 2, mod5)
        W = (p * p * H2) % mod5
        # Verify exact polynomial coefficients g_k = (-1)^k * C(p,k) / p
        g = [0] + [((-1) ** k) * exact_div(math.comb(p, k), p) for k in range(1, p)]
        # Verify [x^p] g(x)^4 == 0 (mod p) and [x^p] g(x)^3 == 3*H2/p (mod p^2)
        g_mod2 = [c % mod2 for c in g]
        g2 = [0] * p
        for i in range(1, p):
            for j in range(1, p - i):
                g2[i + j] = (g2[i + j] + g_mod2[i] * g_mod2[j]) % mod2
        xp_g3 = sum(g2[m] * g_mod2[p - m] for m in range(2, p)) % mod2
        xp_g4 = sum((g2[m] % p) * (g2[p - m] % p) for m in range(2, p - 1)) % p
        assert xp_g4 == 0, f"[x^p] g^4 mod p failed at p={p}"
        assert (p ** 3 * xp_g3) % mod5 == (3 * W) % mod5, f"p^3 [x^p] g^3 != 3W at p={p}"
        checks += 2

        # Verify harmonic sums: sum H_{m-1}^2 / m^2 == 0 (mod p), sum e2(m-1)/m^2 == 0 (mod p), 2*p^3*S21 == 3*W (mod p^5)
        h1_p = 0
        e2_p = 0
        sum_h1sq = 0
        sum_e2 = 0
        h1_m2 = 0
        S21_m2 = 0
        for m in range(1, p):
            im_p = pow(m, -1, p)
            im2_p = (im_p * im_p) % p
            sum_h1sq = (sum_h1sq + h1_p * h1_p * im2_p) % p
            sum_e2 = (sum_e2 + e2_p * im2_p) % p
            e2_p = (e2_p + h1_p * im_p) % p
            h1_p = (h1_p + im_p) % p

            im_2 = pow(m, -1, mod2)
            S21_m2 = (S21_m2 + h1_m2 * im_2 * im_2) % mod2
            h1_m2 = (h1_m2 + im_2) % mod2

        assert sum_h1sq == 0, f"sum H_{{m-1}}^2/m^2 mod p failed at p={p}"
        assert sum_e2 == 0, f"sum e2(m-1)/m^2 mod p failed at p={p}"
        assert (2 * (p ** 3) * S21_m2) % mod5 == (3 * W) % mod5, f"2*p^3*S21 != 3W at p={p}"
        checks += 3
    return checks


def verify_theorem_1_master(primes: List[int]) -> int:
    """Verify Theorem 1 (all 4 coupled Apéry congruences mod p^5) for primes p >= 5."""
    checks = 0
    for p in primes:
        if p < 5:
            continue
        mod5 = p ** 5
        H2 = H_mod(p, 2, mod5)
        W = (p * p * H2) % mod5
        Ap = apery_A(p)
        Am = apery_A(p - 1)
        Bp = apery_B(p)
        Bm = apery_B(p - 1)
        assert Am % mod5 == (1 + W) % mod5, f"A(p-1) != 1+W at p={p}"
        assert Ap % mod5 == (5 - 7 * W) % mod5, f"A(p) != 5-7W at p={p}"
        assert (2 * Bm) % mod5 == (2 + 5 * W) % mod5, f"2B(p-1) != 2+5W at p={p}"
        assert (2 * Bp) % mod5 == (6 - 5 * W) % mod5, f"2B(p) != 6-5W at p={p}"
        checks += 4
    return checks


def verify_corollary_2_bala_table(primes: List[int]) -> int:
    """Verify all 12 rows C1(a)-C6(b) of Bala's Oct 27, 2022 table at r=1 (including p=3 where claimed)."""
    checks = 0
    # Verify parity of B(n) (hence 2 | B(n) + B(n - 1) for C2(a))
    for n in range(30):
        assert apery_B(n) % 2 == 1, f"B({n}) is not odd"
        checks += 1
    # Each entry: (label, fn, p_min)
    rows: List[Tuple[str, Callable[[int], int], int]] = [
        ("C1(a) A212334 (12*a)", lambda n: apery_A(n) + 7 * apery_A(n - 1), 3),
        ("C1(b) A357507", lambda n: (apery_A(n) ** 5) * (apery_A(n - 1) ** 7), 3),
        ("C2(a) A352655", lambda n: exact_div(apery_B(n) + apery_B(n - 1), 2), 5),
        ("C2(b) A357506", lambda n: (apery_B(n) ** 3) * apery_B(n - 1), 3),
        ("C3(a) A357567", lambda n: 5 * apery_A(n) - 14 * apery_B(n), 5),
        ("C3(b) A357567 Conj 3", lambda n: (3 ** 42) * (apery_A(n) ** 25) - (5 ** 25) * (apery_B(n) ** 42), 3),
        ("C4(a) A357956", lambda n: 5 * apery_A(n - 1) - 2 * apery_B(n - 1), 5),
        ("C4(b) A357957", lambda n: (apery_A(n - 1) ** 5) - (apery_B(n - 1) ** 2), 5),
        ("C5(a) A357958", lambda n: 5 * apery_A(n) + 14 * apery_B(n - 1), 5),
        ("C5(b) A357958 Conj 3", lambda n: (apery_A(n) ** 25) * (apery_B(n - 1) ** 14), 5),
        ("C6(a) A357959", lambda n: 5 * apery_A(n - 1) + 2 * apery_B(n), 5),
        ("C6(b) A357960", lambda n: (apery_A(n - 1) ** 5) * (apery_B(n) ** 6), 3),
    ]
    for label, fn, p_min in rows:
        u1 = fn(1)
        for p in primes:
            if p < p_min:
                continue
            mod5 = p ** 5
            assert (fn(p) - u1) % mod5 == 0, f"{label} failed at p={p}"
            checks += 1
    # Also verify exact A212334(n) = (A(n) + 7A(n-1))/12 divisibility and congruence for p >= 5
    for n in range(1, 20):
        exact_div(apery_A(n) + 7 * apery_A(n - 1), 12)
        checks += 1
    for p in primes:
        if p >= 5:
            val = exact_div(apery_A(p) + 7 * apery_A(p - 1), 12)
            assert (val - 1) % (p ** 5) == 0
            checks += 1
    # Rational quotient forms C3(b) and C4(b) in Z_(p) for p >= 5 (with explicit unit checks)
    for p in primes:
        if p >= 5:
            mod5 = p ** 5
            assert apery_B(p) % p != 0 and apery_B(p - 1) % p != 0
            # C3(b): A(p)^25 / B(p)^42 == 5^25 / 3^42 (mod p^5)
            q_c3 = Fraction(apery_A(p) ** 25, apery_B(p) ** 42) - Fraction(5 ** 25, 3 ** 42)
            assert q_c3.denominator % p != 0 and q_c3.numerator % mod5 == 0
            # C4(b): A(p-1)^5 / B(p-1)^2 == 1 (mod p^5)
            q_c4 = Fraction(apery_A(p - 1) ** 5, apery_B(p - 1) ** 2) - 1
            assert q_c4.denominator % p != 0 and q_c4.numerator % mod5 == 0
            checks += 3
    return checks


def verify_theorem_3_disproof() -> int:
    """Verify Lemma 5 (3-adic block congruences) and Theorem 3 (disproof of A357567 Conj 4)."""
    checks = 0
    # Lemma 5: exact product identities and mod 3^(i+1) congruences for i = 1..4
    for i in range(1, 5):
        N = 3 ** (i - 1)
        mod = 3 ** (i + 1)
        for m in range(N + 1):
            lhs_prod = math.prod((3 * a + 1) * (3 * a + 2) for a in range(m))
            rhs_prod1 = math.prod((3 * N - 3 * a - 1) * (3 * N - 3 * a - 2) for a in range(m))
            rhs_prod2 = math.prod((3 * N + 3 * a + 1) * (3 * N + 3 * a + 2) for a in range(m))
            assert lhs_prod * math.comb(3 * N, 3 * m) == rhs_prod1 * math.comb(N, m)
            assert lhs_prod * math.comb(3 * N + 3 * m, 3 * m) == rhs_prod2 * math.comb(N + m, m)
            assert (math.comb(3 * N, 3 * m) - math.comb(N, m)) % mod == 0
            assert (math.comb(3 * N + 3 * m, 3 * m) - math.comb(N + m, m)) % mod == 0
            checks += 4
        # Part (3): 3^i | C(3^i, k) for 1 <= k < 3^i, 3 not| k
        for k in range(1, 3 * N):
            if k % 3 != 0:
                assert math.comb(3 * N, k) % (3 * N) == 0
                checks += 1

    # Stabilization mod 81 and exact v_3(u(3^i)) = 45 for i = 1, 2, 3, 4
    for i in range(1, 5):
        n = 3 ** i
        an = apery_A(n)
        bn = apery_B(n)
        assert an % 81 == 68, f"A(3^{i}) mod 81 != 68"
        assert bn % 81 == 66, f"B(3^{i}) mod 81 != 66"
        u_val = (3 ** 42) * (an ** 25) - (5 ** 25) * (bn ** 42)
        assert vp(u_val, 3) == 45, f"v_3(u(3^{i})) != 45"
        checks += 3

    # Verify algebraic residue 68^25 - 5^25 * 22^42 == 27 (mod 81)
    assert (pow(68, 25, 81) - pow(5, 25, 81) * pow(22, 42, 81)) % 81 == 27
    # Verify (y + 27*t)^3 == y^3 (mod 81) for all y in 0..26, t in 0..2
    for y in range(27):
        for t in range(3):
            assert pow(y + 27 * t, 3, 81) == pow(y, 3, 81)
            checks += 1
    checks += 1
    return checks


def apery_AB_mod_pe(n: int, p: int, E: int) -> Tuple[int, int]:
    """Exact modular evaluator for (A(n) mod p^E, B(n) mod p^E) using prime-factor tracking.

    Maintains each binomial coefficient in exact p-adic factored form u * p^e with
    gcd(u, p) = 1 and integer exponent e >= 0 (never truncated), reducing u mod p^E.
    """
    assert n >= 0 and is_prime(p) and E >= 1
    mod = p ** E
    u1, e1 = 1, 0
    u2, e2 = 1, 0
    sum_A = 1 % mod
    sum_B = 1 % mod
    for k in range(n):
        num1 = n - k
        while num1 % p == 0:
            num1 = exact_div(num1, p)
            e1 += 1
        den = k + 1
        den_e = 0
        while den % p == 0:
            den = exact_div(den, p)
            den_e += 1
        e1 -= den_e
        assert e1 >= 0
        inv_den = pow(den, -1, mod)
        u1 = (u1 * (num1 % mod) * inv_den) % mod

        num2 = n + k + 1
        while num2 % p == 0:
            num2 = exact_div(num2, p)
            e2 += 1
        e2 -= den_e
        assert e2 >= 0
        u2 = (u2 * (num2 % mod) * inv_den) % mod

        c1 = 0 if e1 >= E else (u1 * pow(p, e1, mod)) % mod
        c2 = 0 if e2 >= E else (u2 * pow(p, e2, mod)) % mod
        c1_sq = (c1 * c1) % mod
        sum_A = (sum_A + c1_sq * ((c2 * c2) % mod)) % mod
        sum_B = (sum_B + c1_sq * c2) % mod
    return sum_A, sum_B


def u_vp_from_mod(A_mod: int, B_mod: int, p: int, E: int) -> int:
    """Exact p-adic valuation v_p(3^42 * A^25 - 5^25 * B^42) from residues mod p^E,
    when the valuation is strictly less than 42 + E (for p=3 with 3 | B) or 25 + (E-1) (for p=5 with 5 | A).
    """
    mod = p ** E
    if p == 3:
        if B_mod % 3 == 0:
            assert E >= 2
            b_mod = exact_div(B_mod, 3)
            # b mod 3^(E-1) uniquely determines b^3 mod 3^E (since 2E-1 >= E and 3E-3 >= E for E >= 2),
            # hence b^42 = (b^3)^14 mod 3^E.
            w_mod = (pow(A_mod, 25, mod) - pow(5, 25, mod) * pow(b_mod, 42, mod)) % mod
            assert w_mod != 0, f"v_3(u) >= 42 + {E}; modulus too small to determine exact valuation"
            return 42 + vp(w_mod, 3)
        u_mod = (pow(3, 42, mod) * pow(A_mod, 25, mod) - pow(5, 25, mod) * pow(B_mod, 42, mod)) % mod
        assert u_mod != 0, f"v_3(u) >= E={E}; modulus too small to determine exact valuation"
        return vp(u_mod, 3)
    if p == 5:
        if A_mod % 5 == 0:
            assert E >= 2
            # a mod 5^(E-1) determines a^5 mod 5^E (for E >= 2), hence a^25 mod 5^E;
            # thus w_mod mod 5^E is exact!
            a_lift = exact_div(A_mod, 5)
            w_mod = (pow(3, 42, mod) * pow(a_lift, 25, mod) - pow(B_mod, 42, mod)) % mod
            assert w_mod != 0, f"v_5(u) >= 25 + {E}; modulus too small"
            return 25 + vp(w_mod, 5)
        u_mod = (pow(3, 42, mod) * pow(A_mod, 25, mod) - pow(5, 25, mod) * pow(B_mod, 42, mod)) % mod
        assert u_mod != 0, f"v_5(u) >= E={E}"
        return vp(u_mod, 5)
    raise ValueError(f"Unsupported prime p={p}")


def verify_theorem_4_characterization() -> int:
    """Verify Lemmas 6-7, FiniteBaseCertificate, Theorem 4 (S_58), and minimal counterexample 46875."""
    checks = 0

    # 0. Cross-check apery_AB_mod_pe against full exact apery_A / apery_B on small n
    for n in [1, 3, 5, 9, 15, 25, 45, 75, 125, 225]:
        an = apery_A(n)
        bn = apery_B(n)
        for p, E in [(3, 4), (5, 9)]:
            am, bm = apery_AB_mod_pe(n, p, E)
            mod = p ** E
            assert am == an % mod, f"A({n}) mod {p}^{E} mismatch"
            assert bm == bn % mod, f"B({n}) mod {p}^{E} mismatch"
            checks += 2

    # 1. Lemma 6: General 3-adic block congruences for m * 3^i and Lucas mod 3 for A(n)
    for m in [1, 2, 5, 7, 25]:
        for i in [1, 2, 3]:
            if m * (3 ** i) > 250:
                continue
            N = m * (3 ** (i - 1))
            mod = 3 ** (i + 1)
            for r in range(N + 1):
                lhs_prod = math.prod((3 * a + 1) * (3 * a + 2) for a in range(r))
                rhs_prod1 = math.prod((3 * N - 3 * a - 1) * (3 * N - 3 * a - 2) for a in range(r))
                rhs_prod2 = math.prod((3 * N + 3 * a + 1) * (3 * N + 3 * a + 2) for a in range(r))
                assert lhs_prod * math.comb(3 * N, 3 * r) == rhs_prod1 * math.comb(N, r)
                assert lhs_prod * math.comb(3 * N + 3 * r, 3 * r) == rhs_prod2 * math.comb(N + r, r)
                assert (math.comb(3 * N, 3 * r) - math.comb(N, r)) % mod == 0
                assert (math.comb(3 * N + 3 * r, 3 * r) - math.comb(N + r, r)) % mod == 0
                checks += 4
            for k in range(1, 3 * N):
                if k % 3 != 0:
                    assert math.comb(3 * N, k) % (3 ** i) == 0
                    checks += 1
            K3 = min(2 * i, i + 1)
            modK3 = 3 ** K3
            assert (apery_A(3 * N) - apery_A(N)) % modK3 == 0
            assert (apery_B(3 * N) - apery_B(N)) % modK3 == 0
            checks += 2

    for n in range(61):
        assert apery_A(n) % 3 == ((-1) ** n) % 3
        checks += 1

    # 2. Lemma 7: General 5-adic block congruences for m * 5^j
    for t in range(1, 6):
        N = 5 * t
        mod125N = 125 * N
        for x in range(12):
            base = (5 * x + 1) * (5 * x + 2) * (5 * x + 3) * (5 * x + 4)
            minus = (5 * N - 5 * x - 1) * (5 * N - 5 * x - 2) * (5 * N - 5 * x - 3) * (5 * N - 5 * x - 4)
            plus = (5 * N + 5 * x + 1) * (5 * N + 5 * x + 2) * (5 * N + 5 * x + 3) * (5 * N + 5 * x + 4)
            assert (minus - base) % mod125N == 0
            assert (plus - base) % mod125N == 0
            checks += 2

    for m in [1, 2, 3, 9]:
        for j in [1, 2]:
            if m * (5 ** j) > 225:
                continue
            N = m * (5 ** (j - 1))
            mod = 5 ** (j + 2)
            for r in range(N + 1):
                lhs_prod = math.prod((5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4) for a in range(r))
                rhs_prod1 = math.prod(
                    (5 * N - 5 * a - 1) * (5 * N - 5 * a - 2) * (5 * N - 5 * a - 3) * (5 * N - 5 * a - 4)
                    for a in range(r)
                )
                rhs_prod2 = math.prod(
                    (5 * N + 5 * a + 1) * (5 * N + 5 * a + 2) * (5 * N + 5 * a + 3) * (5 * N + 5 * a + 4)
                    for a in range(r)
                )
                assert lhs_prod * math.comb(5 * N, 5 * r) == rhs_prod1 * math.comb(N, r)
                assert lhs_prod * math.comb(5 * N + 5 * r, 5 * r) == rhs_prod2 * math.comb(N + r, r)
                assert (math.comb(5 * N, 5 * r) - math.comb(N, r)) % mod == 0
                assert (math.comb(5 * N + 5 * r, 5 * r) - math.comb(N + r, r)) % mod == 0
                checks += 4
            for k in range(1, 5 * N):
                if k % 5 != 0:
                    assert math.comb(5 * N, k) % (5 ** j) == 0
                    checks += 1
            K5 = min(2 * j, j + 2)
            modK5 = 5 ** K5
            assert (apery_A(5 * N) - apery_A(N)) % modK5 == 0
            assert (apery_B(5 * N) - apery_B(N)) % modK5 == 0
            checks += 2

    # 3. FiniteBaseCertificate fields (exact verification matching A357567Characterization.lean)
    # 3a. Mod 81 base cases for j=1,2 and i=1,2
    expected_mod81 = {15: (23, 48), 45: (23, 48), 75: (50, 6), 225: (50, 6)}
    for n, (ea, eb) in expected_mod81.items():
        an, bn = apery_A(n), apery_B(n)
        assert an % 81 == ea and bn % 81 == eb
        u_val = (3 ** 42) * (an ** 25) - (5 ** 25) * (bn ** 42)
        assert vp(u_val, 3) == 45
        checks += 3
    assert (pow(23, 25, 81) - pow(5, 25, 81) * pow(exact_div(48, 3), 42, 81)) % 81 == 54
    assert (pow(50, 25, 81) - pow(5, 25, 81) * pow(exact_div(6, 3), 42, 81)) % 81 == 54
    checks += 2

    # 3b. 3 | B(5^j) for j <= 2 and 9 | B(5^j) for j in {3..9} (3..6 in FiniteBaseCertificate, 7..9 extra tail!)
    for j in range(3):
        _, b3 = apery_AB_mod_pe(5 ** j, 3, 4)
        assert b3 % 3 == 0 and b3 % 9 != 0, f"Expected v_3(B(5^{j})) == 1"
        checks += 1
    for j in range(3, 10):
        _, b3 = apery_AB_mod_pe(5 ** j, 3, 4)
        assert b3 % 9 == 0, f"Expected 9 | B(5^{j})"
        checks += 1

    # 3c. v_5(u(5^j)) = 33 for j = 1..5 and exact residues mod 5^9 at j = 6
    for j in range(1, 6):
        a5, b5 = apery_AB_mod_pe(5 ** j, 5, 10)
        assert a5 % 5 == 0
        assert u_vp_from_mod(a5, b5, 5, 10) == 33
        checks += 2
    a5_6, b5_6 = apery_AB_mod_pe(5 ** 6, 5, 9)
    assert a5_6 == 303380 and b5_6 == 245628
    a_div5 = exact_div(a5_6, 5)
    assert a_div5 == 60676
    w6_mod = (pow(3, 42, 5 ** 9) * pow(a_div5, 25, 5 ** 9) - pow(b5_6, 42, 5 ** 9)) % (5 ** 9)
    assert w6_mod == 781250 and vp(w6_mod, 5) == 8
    checks += 4

    # 3d. Columns i in {1,3,4,5,7,8,9} at j=1: v_5(u(3^i * 5)) = 25
    for i in [1, 3, 4, 5, 7, 8, 9]:
        n = (3 ** i) * 5
        a5, b5 = apery_AB_mod_pe(n, 5, 4)
        assert a5 % 5 == 0
        assert u_vp_from_mod(a5, b5, 5, 4) == 25
        checks += 2

    # 3e. Columns i in {2,6} at j=1,2: v_5(u(3^i * 5^j)) = 29
    for i in [2, 6]:
        for j in [1, 2]:
            n = (3 ** i) * (5 ** j)
            a5, b5 = apery_AB_mod_pe(n, 5, 6)
            assert a5 % 5 == 0
            assert u_vp_from_mod(a5, b5, 5, 6) == 29
            checks += 2

    # 4. Directly verify all 45 elements of S_58 with n <= 100000 plus (492075, 9, 2) (46/58;
    # the remaining 12 elements 151875 <= n <= 20503125 are proved unconditionally via Lemmas 6-7 + FiniteBaseCertificate)
    # together with all non-S_58 elements of A003593 <= 100000 (including boundary 46875, 59049, 78125).
    def in_S58(i: int, j: int) -> bool:
        return (i == 0 and j <= 6) or (1 <= i <= 8 and j <= 5) or (i == 9 and j <= 2)

    S58_pairs = [(i, j) for i in range(10) for j in range(7) if in_S58(i, j)]
    assert len(S58_pairs) == 58
    checks += 1

    # Check every A003593 number n = 3^i * 5^j <= 100000 (except n=1 where u(1)=0), plus 492075 = 3^9 * 5^2
    a003593 = sorted(
        (3 ** i * 5 ** j, i, j)
        for i in range(12)
        for j in range(8)
        if 3 ** i * 5 ** j <= 100000
    )
    a003593.append((492075, 9, 2))
    for n, i, j in a003593:
        if n == 1:
            assert (3 ** 42) * (apery_A(1) ** 25) - (5 ** 25) * (apery_B(1) ** 42) == 0
            checks += 1
            continue
        if i == 0:
            v3_ok = True
        else:
            a3, b3 = apery_AB_mod_pe(n, 3, 4)
            v3_u = u_vp_from_mod(a3, b3, 3, 4)
            v3_ok = (v3_u >= 5 * i)
        if j == 0:
            v5_ok = True
        else:
            a5, b5 = apery_AB_mod_pe(n, 5, 10)
            v5_u = u_vp_from_mod(a5, b5, 5, 10)
            v5_ok = (v5_u >= 5 * j)
        holds = v3_ok and v5_ok
        assert holds == in_S58(i, j), f"Mismatch at n={n} (i={i}, j={j}): holds={holds}, in_S58={in_S58(i, j)}"
        if n < 46875:
            assert holds, f"Expected n={n} < 46875 to satisfy n^5 | u(n)"
        elif n == 46875:
            assert not holds, "Expected n=46875 to fail"
        checks += 1

    # Explicit minimal counterexample n = 46875 = 3 * 5^6 check: v_3 = 42 >= 5, v_5 = 25 < 30
    a5_min, b5_min = apery_AB_mod_pe(46875, 5, 4)
    assert u_vp_from_mod(a5_min, b5_min, 5, 4) == 25
    checks += 1

    # 5. Negative controls for Theorem 4
    # - i=1, j=6 fails 5^30 (v_5 = 25)
    assert not in_S58(1, 6)
    # - i=2, j=6 fails 5^30 (v_5 = 29 < 30)
    a5_26, b5_26 = apery_AB_mod_pe((3 ** 2) * (5 ** 6), 5, 6)
    assert u_vp_from_mod(a5_26, b5_26, 5, 6) == 29
    # - i=9, j=3 fails 3^45 (v_3 = 42 < 45)
    a3_93, b3_93 = apery_AB_mod_pe((3 ** 9) * (5 ** 3), 3, 4)
    assert u_vp_from_mod(a3_93, b3_93, 3, 4) == 42
    # - i=10, j=0 fails 3^50 (v_3 = 45 < 50)
    assert u_vp_from_mod(*apery_AB_mod_pe(3 ** 10, 3, 4), 3, 4) == 45
    # - i=0, j=7 fails 5^35 (v_5 = 33 < 35)
    assert u_vp_from_mod(*apery_AB_mod_pe(5 ** 7, 5, 10), 5, 10) == 33
    checks += 5

    return checks


def verify_negative_controls() -> int:
    """Explicit negative controls confirming sharpness of hypotheses."""
    checks = 0
    # 1. Sharpness of p >= 5 for C2(a), C3(a), C4(a), C4(b), C5(a), C5(b), C6(a): fail mod 3^5 at p = 3
    fail_at_3 = [
        lambda n: exact_div(apery_B(n) + apery_B(n - 1), 2),
        lambda n: 5 * apery_A(n) - 14 * apery_B(n),
        lambda n: 5 * apery_A(n - 1) - 2 * apery_B(n - 1),
        lambda n: (apery_A(n - 1) ** 5) - (apery_B(n - 1) ** 2),
        lambda n: 5 * apery_A(n) + 14 * apery_B(n - 1),
        lambda n: (apery_A(n) ** 25) * (apery_B(n - 1) ** 14),
        lambda n: 5 * apery_A(n - 1) + 2 * apery_B(n),
    ]
    for fn in fail_at_3:
        assert (fn(3) - fn(1)) % (3 ** 5) != 0, "Expected failure at p=3 mod 3^5"
        checks += 1

    # 2. Sharpness of modulus p^5: for p = 7, all 12 rows fail mod p^6
    p = 7
    mod6 = p ** 6
    all_rows = [
        lambda n: apery_A(n) + 7 * apery_A(n - 1),
        lambda n: (apery_A(n) ** 5) * (apery_A(n - 1) ** 7),
        lambda n: exact_div(apery_B(n) + apery_B(n - 1), 2),
        lambda n: (apery_B(n) ** 3) * apery_B(n - 1),
        lambda n: 5 * apery_A(n) - 14 * apery_B(n),
        lambda n: (3 ** 42) * (apery_A(n) ** 25) - (5 ** 25) * (apery_B(n) ** 42),
        lambda n: 5 * apery_A(n - 1) - 2 * apery_B(n - 1),
        lambda n: (apery_A(n - 1) ** 5) - (apery_B(n - 1) ** 2),
        lambda n: 5 * apery_A(n) + 14 * apery_B(n - 1),
        lambda n: (apery_A(n) ** 25) * (apery_B(n - 1) ** 14),
        lambda n: 5 * apery_A(n - 1) + 2 * apery_B(n),
        lambda n: (apery_A(n - 1) ** 5) * (apery_B(n) ** 6),
    ]
    for fn in all_rows:
        assert (fn(p) - fn(1)) % mod6 != 0, "Expected sharpness (failure mod 7^6)"
        checks += 1

    # 3. Primality is necessary: composite n = 25 fails mod n^5 for C2(a)
    c2a = lambda n: exact_div(apery_B(n) + apery_B(n - 1), 2)
    assert (c2a(25) - c2a(1)) % (25 ** 5) != 0
    checks += 1

    # 4. Perturbed coefficients break cancellation (e.g. A(p) + 6*A(p-1) fails mod p^4 at p = 7)
    assert ((apery_A(7) + 6 * apery_A(6)) - (apery_A(1) + 6 * apery_A(0))) % (7 ** 4) != 0
    checks += 1

    # 5. Lemma 2(1) fails for p = 5 at s = 4 (p - 1 = 4 divides 4)
    assert H_mod(5, 4, 5) != 0
    checks += 1
    return checks


def main() -> int:
    primes = primes_up_to(67)
    total = 0
    c1 = verify_lemma_1_dual_B(35)
    print(f"[PASS] Lemma 1 (Dual binomial identity for B(n)): {c1} exact checks")
    total += c1

    c2 = verify_lemma_2_harmonic(primes)
    print(f"[PASS] Lemma 2 (Elementary harmonic congruences, p <= 67): {c2} exact checks")
    total += c2

    c3 = verify_lemma_3_central_binom(primes)
    print(f"[PASS] Lemma 3 (Generalized central binomials C(ap,p) mod p^5, p <= 67): {c3} exact checks")
    total += c3

    c4 = verify_lemma_4_gx_identities(primes)
    print(f"[PASS] Lemma 4 (g(x) multiple harmonic identities, p <= 67): {c4} exact checks")
    total += c4

    c5 = verify_theorem_1_master(primes)
    print(f"[PASS] Theorem 1 (Master Apéry mod p^5 congruences, 5 <= p <= 67): {c5} exact checks")
    total += c5

    c6 = verify_corollary_2_bala_table(primes)
    print(f"[PASS] Corollary 2 (All 12 Bala rows C1(a)-C6(b), p <= 67): {c6} exact checks")
    total += c6

    c7 = verify_theorem_3_disproof()
    print(f"[PASS] Theorem 3 (Lemma 5 + A357567 Conj 4 disproof, v_3(u(3^i))=45): {c7} exact checks")
    total += c7

    c8 = verify_theorem_4_characterization()
    print(f"[PASS] Theorem 4 (Lemmas 6-7 + S_58 characterization + min counterexample 46875): {c8} exact checks")
    total += c8

    c9 = verify_negative_controls()
    print(f"[PASS] Negative controls (p=3, mod p^6, composite, perturbed, p=5 s=4): {c9} exact checks")
    total += c9

    print(f"\nALL CHECKS PASSED ({total} total exact checks, zero floating-point operations).")
    return total


if __name__ == "__main__":
    main()
