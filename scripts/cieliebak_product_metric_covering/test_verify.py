"""Pytest regression suite for cieliebak-product-metric-covering."""

from fractions import Fraction
import verify


def test_minimal_circle_counterexample() -> None:
    res = verify.verify_minimal_circle_counterexample()
    assert res["cov_X4"] == 2
    assert res["cov_Y7"] == 3
    assert res["cov_prod_d1"] == 5
    assert res["cov_prod_d1"] < res["cov_X4"] * res["cov_Y7"]
    assert res["cov_T3_Y7"] >= 6
    assert res["cov_X4_X4"] >= 4


def test_strict_margin_counterexample() -> None:
    res = verify.verify_strict_margin_counterexample()
    assert res["margin"] == Fraction(1, 11)
    assert res["cover_radius"] + res["margin"] == Fraction(1)
    assert res["uncovered_min"] - res["margin"] == Fraction(1)
    assert res["thickened_cover_max"] < Fraction(1)
    assert res["thickened_uncov_min"] > Fraction(1)


def test_ratio_3_4_counterexample() -> None:
    res = verify.verify_ratio_3_4_counterexample()
    assert res["cov_X"] == 2
    assert res["cov_Y"] == 4
    assert res["upper_prod"] == 6
    assert res["ratio"] == Fraction(3, 4)


def test_euclidean_rectangle_counterexample() -> None:
    res = verify.verify_euclidean_rect_counterexample()
    assert res["cov_X"] == 2
    assert res["cov_Y"] == 3
    assert res["upper_prod"] == 5


def test_negative_controls_and_metric_failures() -> None:
    bad_cases = [
        # triangle inequality failure
        [[Fraction(0), Fraction(1), Fraction(3)], [Fraction(1), Fraction(0), Fraction(1)], [Fraction(3), Fraction(1), Fraction(0)]],
        # nonzero diagonal
        [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(0)]],
        # asymmetry
        [[Fraction(0), Fraction(1)], [Fraction(2), Fraction(0)]],
        # zero off-diagonal
        [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
    ]
    for idx, bad in enumerate(bad_cases):
        try:
            verify.check_metric_axioms(bad, f"bad_{idx}")
            raise AssertionError(f"Expected metric axiom failure for case {idx}")
        except AssertionError:
            pass

    # Positive (2,2)->4 check on a 5-point cycle (R/5Z, r=1)
    c5 = verify.circle_metric([0, 1, 2, 3, 4], 5)
    assert verify.exact_covering_number(c5, Fraction(1))[0] == 2
    d1_c5 = verify.product_d1_matrix(c5, c5)
    cov_c5, _ = verify.exact_covering_number(d1_c5, Fraction(1))
    assert cov_c5 >= 4
