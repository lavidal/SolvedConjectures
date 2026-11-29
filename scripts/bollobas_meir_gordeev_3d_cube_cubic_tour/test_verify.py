"""Automated pytest suite and negative controls for verify.py."""
from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify  # noqa: E402


def test_constant_brackets() -> None:
    c = verify.check_constants()
    assert c["s2_lo"] ** 2 < 2 < c["s2_hi"] ** 2
    assert c["s3_lo"] ** 2 < 3 < c["s3_hi"] ** 2
    assert c["s6_lo"] ** 2 < 6 < c["s6_hi"] ** 2
    assert c["pi_machin_lb"] > c["pi_lo"]


def test_sqrt_rat_bounds() -> None:
    assert verify.sqrt_rat_lb(Fraction(0)) == 0
    assert verify.sqrt_rat_ub(Fraction(0)) == 0
    for q in [Fraction(1), Fraction(2), Fraction(3), Fraction(9, 16), Fraction(7, 13)]:
        lb = verify.sqrt_rat_lb(q, scale=10**7)
        ub = verify.sqrt_rat_ub(q, scale=10**7)
        assert lb <= ub
        assert lb * lb <= q <= ub * ub


def test_volume_helpers_consistency() -> None:
    c = verify.check_constants()
    pi_lo = c["pi_lo"]
    # When R >= sqrt(3)*L, [-L,L]^3 cap B_R(0) = [-L,L]^3 of volume 8*L^3
    L = Fraction(1, 2)
    vol_cube_ub = verify.lens_vol_ub(L, Fraction(1), N=40, scale=10**6)
    assert vol_cube_ub >= 8 * (L ** 3)
    assert vol_cube_ub <= 8 * (L ** 3) + Fraction(1, 1000)

    # Interior ball inside [-L, L]^3: lower bound <= 4/3 * pi * r^3
    Q = 1000
    r_n = 200  # r = 0.2
    L_n = 500  # L = 0.5
    lb_int = verify.ball_lens_lb_int(0, 0, 0, r_n, Q, L_n, None, K=20)
    pi_ub = Fraction(3141593, 1000000)
    exact_ball_ub = Fraction(4, 3) * pi_ub * (Fraction(r_n, Q) ** 3)
    exact_ball_lb = Fraction(4, 3) * pi_lo * (Fraction(r_n, Q) ** 3)
    lb_frac = Fraction(lb_int, Q ** 3)
    assert lb_frac <= exact_ball_ub
    assert lb_frac > Fraction(84, 100) * exact_ball_lb
    lb_frac_40 = Fraction(verify.ball_lens_lb_int(0, 0, 0, r_n, Q, L_n, None, K=40), Q ** 3)
    assert lb_frac_40 <= exact_ball_ub
    assert lb_frac_40 > Fraction(92, 100) * exact_ball_lb
    assert lb_frac_40 >= lb_frac

    # Disjoint ball returns 0
    assert verify.ball_lens_lb_int(900, 0, 0, 100, Q, L_n, None, K=10) == 0


def test_upper_bound_certificate_passes() -> None:
    res = verify.verify_upper_bound_certificate()
    assert res["bound_ub"] == Fraction(2321939220567163, 37500000000000)
    assert res["bound_ub"] < Fraction(62, 1)
    assert res["checked_boxes"] == 14953


def test_upper_bound_negative_controls() -> None:
    # c0 below 12*sqrt(2)/pi must fail interior density check
    with pytest.raises(AssertionError, match="req_density_ub"):
        verify.verify_upper_bound_certificate(c0=Fraction(5, 1))

    # c1 too small must fail 4D branch-and-bound certification
    with pytest.raises(AssertionError, match="Certification failed"):
        verify.verify_upper_bound_certificate(c0=Fraction(551, 100), c1=Fraction(4, 1))


def test_vertex_lower_bounds_and_negative_control() -> None:
    res = verify.verify_vertex_lower_bounds()
    c = verify.check_constants()
    assert res["alt4_lb"] == 8 * c["s2_lo"]
    assert res["alt4_ub"] == 8 * c["s2_hi"]
    assert res["best_by_k"][8] == 8

    with pytest.raises(ValueError, match="Unexpected squared distance"):
        verify.exact_cubic_tour_bounds_on_cube_vertices([(0, 0, 0), (2, 0, 0), (0, 1, 0)])


def test_obtuse_s2_tour_witness() -> None:
    res = verify.verify_obtuse_s2_tour_witness()
    assert res["obtuse_counts"] == [5]
    assert res["best_s2"] == 45430
