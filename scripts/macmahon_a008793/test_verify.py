"""Pytest suite for OEIS A008793 MacMahon box plane partitions supercongruence."""

from fractions import Fraction
import pytest

from verify import (
    T_exact_mod,
    a_mod_from_exponents,
    exact_div,
    hyperfactorial,
    hyperfactorial_coprime,
    macmahon_a,
    macmahon_a_product,
    run_all_checks,
    vp,
)


def test_exact_div_assertions():
    assert exact_div(20, 4) == 5
    with pytest.raises(AssertionError):
        exact_div(21, 4)
    with pytest.raises(AssertionError):
        exact_div(20, 0)


def test_a_mod_from_exponents_crosscheck():
    for n in range(0, 10):
        val = macmahon_a(n)
        for p in [2, 3, 5, 7]:
            mod_exp = 6
            mod = p ** mod_exp
            v_e, u_e = a_mod_from_exponents(n, p, mod_exp)
            assert v_e == vp(val, p)
            lhs = ((p ** v_e) * u_e) % mod if v_e < mod_exp else 0
            assert lhs == val % mod
    # Also verify T_exact_mod symmetry on M = 5, u = 1..4 mod 625
    assert (T_exact_mod(5, 1, 625) * T_exact_mod(5, 4, 625)) % 625 == 126
    assert (T_exact_mod(5, 2, 625) * T_exact_mod(5, 3, 625)) % 625 == 501


def test_oeis_a008793_initial_values():
    expected = [1, 2, 20, 980, 232848, 267227532, 1478619421136]
    for n, val in enumerate(expected):
        assert macmahon_a(n) == val
        frac = macmahon_a_product(n)
        assert frac == Fraction(val, 1)


def test_exact_cleared_identity():
    for p in [2, 3, 5]:
        for N in [1, 2, 3]:
            lhs = macmahon_a(p * N) * (hyperfactorial_coprime(2 * p * N, p) ** 3)
            rhs = (
                (macmahon_a(N) ** p)
                * (hyperfactorial_coprime(p * N, p) ** 3)
                * hyperfactorial_coprime(3 * p * N, p)
            )
            assert lhs == rhs


def test_supercongruence_all_primes_small_cases():
    for p in [2, 3, 5, 7, 11]:
        for n in [1, 2, 3, p]:
            for r in [1, 2]:
                if n * (p ** r) > 80:
                    continue
                N1 = n * (p ** r)
                N0 = n * (p ** (r - 1))
                me = 4 * r + 1
                mod = p ** me
                v1, u1 = a_mod_from_exponents(N1, p, me)
                v0, u0 = a_mod_from_exponents(N0, p, me)
                assert v1 == p * v0
                val1 = ((p ** v1) * u1) % mod if v1 < me else 0
                val0p = pow((p ** v0) * u0, p, mod) if p * v0 < me else 0
                assert (val1 - val0p) % (p ** (4 * r)) == 0


def test_sharpness_and_negative_controls():
    # Sharpness at p=5, n=1, r=1: a(5) - a(1)^5 = 267227532 - 32 = 267227500 = 5^4 * 427564
    diff_5 = macmahon_a(5) - (macmahon_a(1) ** 5)
    assert diff_5 % (5 ** 4) == 0
    assert diff_5 % (5 ** 5) != 0

    # Sharpness at p=3, n=1, r=1: a(3) - a(1)^3 = 980 - 8 = 972 = 3^5 * 4
    diff_3 = macmahon_a(3) - (macmahon_a(1) ** 3)
    assert diff_3 % (3 ** 5) == 0
    assert diff_3 % (3 ** 6) != 0

    # Sharpness at p=2, n=1, r=1: a(2) - a(1)^2 = 20 - 4 = 16 = 2^4
    diff_2 = macmahon_a(2) - (macmahon_a(1) ** 2)
    assert diff_2 % (2 ** 4) == 0
    assert diff_2 % (2 ** 5) != 0

    # Non-prime m=4 failure: a(4) - a(1)^4 = 232832 not div by 4^4 = 256
    assert (macmahon_a(4) - (macmahon_a(1) ** 4)) % (4 ** 4) != 0

    # Non-symmetric plane partition perturbation (p x p x (p + 1)) fails mod p^4 at p = 3, 5
    def rect_box_pp(a: int, b: int, c: int) -> int:
        num = hyperfactorial(a) * hyperfactorial(b) * hyperfactorial(c) * hyperfactorial(a + b + c)
        den = hyperfactorial(a + b) * hyperfactorial(b + c) * hyperfactorial(c + a)
        return exact_div(num, den)

    assert (rect_box_pp(5, 5, 6) - (rect_box_pp(1, 1, 2) ** 5)) % (5 ** 4) != 0
    assert (rect_box_pp(3, 3, 4) - (rect_box_pp(1, 1, 2) ** 3)) % (3 ** 4) != 0


def test_full_verify_script():
    total = run_all_checks()
    assert total >= 3000
