"""Automated regression tests for Conjecture 21 and Problem 25 (chordal case)."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify


class TestZombieDamageChordalBound(unittest.TestCase):
    def test_solvers_known_families(self):
        self.assertEqual(verify.solve_damage_game(verify.path_adj(5), zombie=True, cap=0), 0)
        for n in range(2, 8):
            d = verify.solve_damage_game(verify.path_adj(n), zombie=False)
            z = verify.solve_damage_game(verify.path_adj(n), zombie=True)
            self.assertEqual(d, n // 2 - 1)
            self.assertEqual(z, n // 2 - 1)
        self.assertEqual(verify.solve_damage_game(verify.cycle_adj(4), zombie=False), 1)
        self.assertEqual(verify.solve_damage_game(verify.cycle_adj(4), zombie=True), 2)
        self.assertEqual(verify.solve_damage_game(verify.cycle_adj(5), zombie=False), 2)
        self.assertEqual(verify.solve_damage_game(verify.cycle_adj(5), zombie=True), 5)

    def test_G3_counterexample(self):
        g3, _, _, _ = verify.build_Gt(3)
        self.assertEqual(len(g3), 12)
        self.assertTrue(verify.is_connected(g3))
        self.assertTrue(verify.is_chordal(g3))
        self.assertTrue(verify.check_ball_convexity(g3))
        self.assertTrue(verify.check_lemma_2(g3))
        verify.check_lemmas_3_4_5(g3)
        D3 = verify.find_min_cds(g3)
        self.assertEqual(len(D3), 3)
        d3 = verify.solve_damage_game(g3, zombie=False)
        z3 = verify.solve_damage_game(g3, zombie=True)
        self.assertEqual(d3, 2)
        self.assertEqual(z3, 2)
        self.assertGreater(z3, len(D3) // 2)
        verify.verify_Gt_survivor_strategy_dfs(3)
        self.assertLessEqual(verify.verify_greedy_cds_strategy(g3, D3), 2)

    def test_G4_and_G5_counterexamples(self):
        g4, _, _, _ = verify.build_Gt(4)
        self.assertEqual(len(g4), 44)
        self.assertTrue(verify.is_connected(g4))
        self.assertTrue(verify.is_chordal(g4))
        self.assertTrue(verify.check_lemma_2(g4))
        self.assertEqual(verify.solve_damage_game(g4, zombie=False, cap=3), 3)
        self.assertEqual(verify.solve_damage_game(g4, zombie=True, cap=3), 3)
        verify.verify_Gt_survivor_strategy_dfs(4)
        self.assertLessEqual(verify.verify_greedy_cds_strategy(g4, [0, 1, 2, 3]), 3)

        g5, _, _, _ = verify.build_Gt(5)
        self.assertEqual(len(g5), 210)
        self.assertTrue(verify.is_connected(g5))
        self.assertTrue(verify.is_chordal(g5))
        verify.verify_Gt_survivor_strategy_dfs(5)
        self.assertLessEqual(verify.verify_greedy_cds_strategy(g5, [0, 1, 2, 3, 4]), 4)

    def test_exhaustive_chordal_lemmas_upto_8(self):
        by_n = verify.generate_connected_chordal_upto(8)
        for n in range(1, 9):
            for g in by_n[n]:
                self.assertTrue(verify.check_ball_convexity(g))
                self.assertTrue(verify.check_lemma_2(g))
                verify.check_lemmas_3_4_5(g)
                self.assertEqual(
                    verify.solve_damage_game(g, zombie=False),
                    verify.solve_damage_game(g, zombie=True),
                )
                D = verify.find_min_cds(g)
                self.assertLessEqual(verify.verify_greedy_cds_strategy(g, D), len(D) - 1)

    def test_negative_controls(self):
        c4 = verify.cycle_adj(4)
        self.assertFalse(verify.is_chordal(c4))
        self.assertFalse(verify.check_ball_convexity(c4))
        self.assertFalse(verify.check_lemma_2(c4))
        with self.assertRaises(AssertionError):
            verify.check_lemmas_3_4_5(c4, False, True, False)
        with self.assertRaises(AssertionError):
            verify.check_lemmas_3_4_5(c4, False, False, True)
        with self.assertRaises(AssertionError):
            verify.verify_greedy_cds_strategy(c4, verify.find_min_cds(c4))
        self.assertLess(
            verify.solve_damage_game(c4, zombie=False),
            verify.solve_damage_game(c4, zombie=True),
        )
        c5 = verify.cycle_adj(5)
        self.assertFalse(verify.is_chordal(c5))
        self.assertFalse(verify.check_lemma_2(c5))
        with self.assertRaises(AssertionError):
            verify.check_lemmas_3_4_5(c5, True, False, False)
        with self.assertRaises(AssertionError):
            verify.verify_greedy_cds_strategy(c5, verify.find_min_cds(c5))
        c6 = verify.cycle_adj(6)
        self.assertFalse(verify.is_chordal(c6))
        self.assertFalse(verify.check_ball_convexity(c6))
        self.assertFalse(verify.check_lemma_2(c6))
        with self.assertRaises(AssertionError):
            verify.check_lemmas_3_4_5(c6, True, False, False)
        with self.assertRaises(AssertionError):
            verify.check_lemmas_3_4_5(c6, False, True, False)
        with self.assertRaises(AssertionError):
            verify.check_lemmas_3_4_5(c6, False, False, True)
        with self.assertRaises(AssertionError):
            verify.verify_greedy_cds_strategy(c6, verify.find_min_cds(c6))
        k23 = verify.complete_bipartite_adj(2, 3)
        self.assertFalse(verify.is_chordal(k23))
        self.assertFalse(verify.check_ball_convexity(k23))
        self.assertFalse(verify.check_lemma_2(k23))
        self.assertEqual(verify.solve_damage_game(k23, zombie=False), 1)
        self.assertEqual(verify.solve_damage_game(k23, zombie=True), 3)


if __name__ == "__main__":
    unittest.main()
