"""Unit and negative-control test suite for verify.py."""

import sys
from pathlib import Path
import unittest
from fractions import Fraction

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify


class TestStackSortingFiberVerification(unittest.TestCase):
    def test_theorem1_question92_negative_results(self):
        res = verify.verify_theorem1_question92()
        self.assertEqual(res["s1_to_7_fibers"], 420)
        self.assertEqual(res["Q_n11"], [1, 60, 660, 2200, 2310])
        self.assertEqual(res["sturm_Q_n11"], (2, 4))
        self.assertEqual(res["Q_n12"], [350, 3640, 9828, 8008])
        self.assertLess(res["cubic_disc_n12"], 0)
        self.assertEqual(res["P1_N9_k1"], [0, 0, 0, 680, 825, 300, 27])
        self.assertEqual(res["Q_T434"], [14, 1232, 20574, 106416, 173208])

    def test_theorem1_explicit_subtrees(self):
        ch3 = [[], [0], [1], [2]]
        P3 = verify.eval_forest_open_xy(ch3, {0}, [3], {v: [0, 1] for v in range(4)}, {v: [0, 1] for v in range(4)})
        self.assertEqual(P3, [[0, 0, 0, 0, 14], [0, 0, 0, 20], [0, 0, 15], [0, 6], [1]])
        ch5 = [[], [0]]
        P5 = verify.eval_forest_open_xy(ch5, {0}, [1], {v: [1] for v in range(2)}, {v: [1] for v in range(2)})
        self.assertEqual(P5, [[1], [2], [1]])

    def test_theorem2_jacobi_and_r2(self):
        res = verify.verify_theorem2_jacobi_and_r2()
        self.assertEqual(res["max_m_bridge"], 20)
        self.assertEqual(res["max_d_identities"], 16)
        self.assertEqual(res["r2_exhaustive_bound"], 12)
        self.assertEqual(res["d3_pos_terms"], 25)
        self.assertEqual(res["d4_pos_terms"], 169)

    def test_theorem2_d2_quadratic_remainder(self):
        R = verify.get_R_jacobi_table(10)
        t1 = [Fraction(0), Fraction(1)]
        for p in range(6):
            for q in range(6):
                gp1 = verify.G_pqd(p, q, 1, R)
                gp2 = verify.G_pqd(p, q, 2, R)
                c1 = 3 * (Fraction(1, p + 4) - Fraction(1, q + 4))
                c2 = Fraction(q + 1, q + 4) + Fraction(p + 1, p + 4)
                rhs = verify.poly_add(
                    verify.poly_mul(R[p + 1], R[q + 1]),
                    verify.poly_add(
                        [c1 * x for x in verify.poly_mul(t1, verify.poly_mul(R[p], R[q + 1]))],
                        [-c2 * x for x in verify.poly_mul(R[p], R[q])],
                    ),
                )
                self.assertEqual(verify.poly_rem_frac(verify.poly_add(gp2, [-x for x in rhs]), gp1), [])

    def test_theorem2_jacobi_intermediate_steps(self):
        P22 = verify.get_P22_table(14)
        R = verify.get_R_jacobi_table(14)
        om = [Fraction(1), Fraction(0), Fraction(-1)]
        t1 = [Fraction(0), Fraction(1)]
        for d in range(1, 12):
            lhs = verify.poly_mul(om, [Fraction(2 * d + 4) * x for x in verify.poly_deriv(P22[d])])
            rhs = verify.poly_add(
                [Fraction(-d * (2 * d + 4)) * x for x in verify.poly_mul(t1, P22[d])],
                [Fraction(2 * (d + 2) ** 2) * x for x in P22[d - 1]],
            )
            self.assertEqual(lhs, rhs)
            lhs2 = verify.poly_add(
                [Fraction(2 * (d + 1) * (d + 5)) * x for x in P22[d + 1]],
                [Fraction(2 * d + 6) * x for x in verify.poly_mul(om, verify.poly_deriv(P22[d]))],
            )
            rhs2 = [Fraction((d + 5) * (2 * d + 6)) * x for x in verify.poly_mul(t1, P22[d])]
            self.assertEqual(lhs2, rhs2)
            p11_d1 = [Fraction(d + 2) * x for x in R[d + 1]]
            self.assertEqual(verify.poly_deriv(p11_d1), [Fraction(d + 4, 2) * x for x in P22[d]])

    def test_theorem3_paths_and_R(self):
        res = verify.verify_theorem3_paths_and_R()
        self.assertEqual(res["max_p_legendre"], 9)
        self.assertEqual(res["max_q_pathstar"], 8)
        self.assertEqual(res["max_pqd_tree"], 5)

    def test_s8_sample_fiber(self):
        pi8 = verify.west_s([3, 1, 2, 5, 4, 7, 6, 8])
        gam8 = verify.eval_Gamma_from_perm(pi8)
        des8 = verify.count_descents(pi8)
        self.assertTrue(verify.is_negative_real_rooted_exact(gam8))
        self.assertTrue(verify.is_strictly_negative_real_rooted_exact(gam8[des8:]))
        self.assertTrue(verify.is_log_concave_no_internal_zeros(gam8))

    def test_sturm_and_exact_algebra_edge_cases(self):
        # Repeated real roots: (z + 1)^2 (z + 2)^3
        p_rep = verify.poly_mul(verify.poly_mul([1, 2, 1], [8, 12, 6, 1]), [1])
        self.assertEqual(verify.sturm_distinct_real_root_count(p_rep), (2, 2))
        self.assertTrue(verify.is_real_rooted_exact(p_rep))
        self.assertTrue(verify.is_strictly_negative_real_rooted_exact(p_rep))
        # Repeated root + complex pair: (z + 1)^2 (z^2 + 1)
        p_rep_cplx = verify.poly_mul([1, 2, 1], [1, 0, 1])
        self.assertEqual(verify.sturm_distinct_real_root_count(p_rep_cplx), (1, 3))
        self.assertFalse(verify.is_real_rooted_exact(p_rep_cplx))
        # Root at zero: z^2 (z + 1)
        p_zero = [0, 0, 1, 1]
        self.assertEqual(verify.sturm_distinct_real_root_count(p_zero), (2, 2))
        self.assertTrue(verify.is_negative_real_rooted_exact(p_zero))
        self.assertFalse(verify.is_strictly_negative_real_rooted_exact(p_zero))
        # Degree <= 2
        self.assertTrue(verify.is_real_rooted_exact([]))
        self.assertTrue(verify.is_real_rooted_exact([5]))
        self.assertTrue(verify.is_real_rooted_exact([3, 2]))
        self.assertTrue(verify.is_real_rooted_exact([1, 2, 1]))
        self.assertFalse(verify.is_real_rooted_exact([1, 1, 1]))
        # GCD & exact division checks
        self.assertEqual(verify.poly_gcd_int([2, 4, 2], [4, 4]), [1, 1])
        self.assertEqual(verify.poly_exact_div_int([2, 4, 2], [2, 2]), [1, 1])
        with self.assertRaises(AssertionError):
            verify.poly_exact_div_int([1, 0, 1], [1, 1])
        with self.assertRaises(AssertionError):
            verify.poly_exact_div_int([1, 2, 1], [2, 2])  # non-integer quotient 1/2 + 1/2 z
        with self.assertRaises(AssertionError):
            verify.sturm_distinct_real_root_count([1.0, 2.0, 1.0])
        with self.assertRaises(AssertionError):
            verify.build_T_pqd(1, 1, 0)
        # Strict interlacing direction checks
        self.assertTrue(verify.strictly_interlaces_exact([2, 1], [1, 1]))
        self.assertFalse(verify.strictly_interlaces_exact([1, 2], [1, 1]))
        self.assertFalse(verify.strictly_interlaces_exact([1, 1], [1, 1]))

    def test_negative_controls(self):
        self.assertTrue(verify.verify_negative_controls())
        self.assertFalse(verify.is_real_rooted_exact([1, 1, 1]))
        self.assertTrue(verify.is_real_rooted_exact([-1, 0, 1]))
        self.assertFalse(verify.is_negative_real_rooted_exact([-1, 0, 1]))
        self.assertFalse(verify.is_log_concave_no_internal_zeros([1, 0, 1]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
