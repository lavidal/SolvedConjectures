"""
Automated pytest suite for javaheri-cyclic-arrangement-inequality verification.
Includes positive controls, negative controls, equality controls, and zero-float AST audit.
"""

import ast
from fractions import Fraction
import json
import os
import pytest

import verify


@pytest.fixture(scope="module")
def certs():
    cert_path = os.path.join(os.path.dirname(__file__), "sos_certificates.json")
    with open(cert_path, "r") as f:
        return json.load(f)


def test_zero_floats_in_verify_ast():
    verify_path = os.path.join(os.path.dirname(__file__), "verify.py")
    with open(verify_path, "r") as f:
        tree = ast.parse(f.read(), filename=verify_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal found in verify.py: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            pytest.fail("Call/reference to float() found in verify.py")


def test_counterexamples_and_symbolic():
    verify.verify_counterexamples()
    verify.verify_symbolic_variations()


def test_sos_12_n6(certs):
    verify.verify_12_n6(certs["1_2_n6"])


def test_sos_13_n4(certs):
    verify.verify_13_n4(certs["1_3_n4"])


def test_sos_22_n5(certs):
    verify.verify_22_n5(certs["2_2_n5"])


def test_spot_evaluations_exact_rationals():
    # (1,2) n=6 holds even on mixed-sign rational inputs!
    for x in [
        [1, 1, 1, 1, 1, 1],
        [2, 5, 1, 3, 7, 4],
        [-3, 2, -1, 4, -5, 1],
        [Fraction(1, 2), Fraction(-3, 4), Fraction(5, 3), 0, 2, -1],
    ]:
        lhs = sum(x) * sum(x[i] * (x[(i + 1) % 6] ** 2) for i in range(6))
        rhs = sum(v ** 2 for v in x) ** 2
        if len(set(x)) == 1:
            assert rhs - lhs == 0
        else:
            assert rhs - lhs > 0

    # (1,3) n=4 in y_i >= 0
    for y in [
        [3, 3, 3, 3],
        [1, 2, 4, 3],
        [0, 1, 2, 3],
        [Fraction(3, 5), Fraction(7, 4), Fraction(2, 3), Fraction(1, 2)],
    ]:
        lhs = sum(v ** 2 for v in y) * sum((y[i] ** 2) * (y[(i + 1) % 4] ** 6) for i in range(4))
        rhs = sum(v ** 5 for v in y) ** 2
        if len(set(y)) == 1:
            assert rhs - lhs == 0
        else:
            assert rhs - lhs > 0

    # (2,2) n=5 in y_i >= 0
    for y in [
        [2, 2, 2, 2, 2],
        [1, 2, 3, 4, 5],
        [1, 0, 2, 0, 3],
        [Fraction(1, 3), Fraction(1, 2), 1, Fraction(3, 2), Fraction(2, 5)],
    ]:
        lhs = sum(v ** 2 for v in y) * sum((y[i] ** 4) * (y[(i + 1) % 5] ** 4) for i in range(5))
        rhs = sum(v ** 5 for v in y) ** 2
        if len(set(y)) == 1:
            assert rhs - lhs == 0
        else:
            assert rhs - lhs > 0


def test_negative_controls(certs):
    # 1. Constant vectors must yield 0 excess (not false positives)
    lhs, rhs = verify.check_integer_ineq([5, 5, 5], 2, 9)
    assert lhs == rhs
    lhs, rhs = verify.check_integer_ineq([7, 7, 7, 7], 1, 4)
    assert lhs == rhs

    # 2. exact_ldlt rejects non-symmetric matrix
    with pytest.raises(AssertionError):
        verify.exact_ldlt([[Fraction(1), Fraction(2)], [Fraction(0), Fraction(5)]])

    # 3. exact_ldlt rejects indefinite / singular matrix
    with pytest.raises(AssertionError):
        verify.exact_ldlt([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(4)]])
    with pytest.raises(AssertionError):
        verify.exact_ldlt([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(3)]])

    # 4. Perturbed certificates must fail polynomial identity / subspace checks
    bad_cert_12 = json.loads(json.dumps(certs["1_2_n6"]))
    bad_cert_12["H_exact"][0][0][0] += 1
    with pytest.raises(AssertionError):
        verify.verify_12_n6(bad_cert_12)

    bad_u_12 = json.loads(json.dumps(certs["1_2_n6"]))
    bad_u_12["U_rat"][0][0][0] += 1
    with pytest.raises(AssertionError):
        verify.verify_12_n6(bad_u_12)

    bad_cert_13 = json.loads(json.dumps(certs["1_3_n4"]))
    bad_cert_13["H0"][0][0][0] += 1
    with pytest.raises(AssertionError):
        verify.verify_13_n4(bad_cert_13)

    bad_cert_22 = json.loads(json.dumps(certs["2_2_n5"]))
    bad_cert_22["H0"][0][0][0] += 1
    with pytest.raises(AssertionError):
        verify.verify_22_n5(bad_cert_22)

    # 5. Reverse Cauchy-Schwarz failure for n=2 when (a,b) violates (a+b-1)^2 <= 8ab, e.g. (1, 10)
    assert (1 + 10 - 1) ** 2 == 100 > 80 == 8 * 1 * 10
    lhs_fail, rhs_fail = verify.check_integer_ineq([4, 5], 1, 10)  # c = 6
    assert lhs_fail > rhs_fail
