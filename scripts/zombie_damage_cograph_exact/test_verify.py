"""Pytest regression suite for Conjecture 20 of Davila (arXiv:2607.16382) on cographs."""
import importlib.util
from pathlib import Path
import pytest

_VERIFY_PATH = Path(__file__).resolve().parent / "verify.py"
_SPEC = importlib.util.spec_from_file_location("zombie_cograph_verify", _VERIFY_PATH)
_MOD = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_MOD)


def test_known_families():
    for n in range(2, 9):
        adj = [0] * n
        for i in range(n - 1):
            adj[i] |= 1 << (i + 1)
            adj[i + 1] |= 1 << i
        val, _, _, _ = _MOD.solve_exact_predamaged(adj)
        assert val == n // 2 - 1

    for n in range(3, 9):
        adj = [0] * n
        for i in range(n):
            adj[i] |= 1 << ((i + 1) % n)
            adj[(i + 1) % n] |= 1 << i
        val, _, _, _ = _MOD.solve_exact_predamaged(adj)
        assert val == (0 if n == 3 else (2 if n == 4 else n))

    for parts in [(2, 2), (2, 3), (3, 3), (2, 2, 2), (2, 3, 4)]:
        g = _MOD.join_graphs([[0] * p for p in parts])
        val, _, _, _ = _MOD.solve_exact_predamaged(g)
        s = sorted(parts)
        assert val == s[0] + s[1] - 2


def test_cograph_lemmas_and_exact_n_le_9():
    _, _, cnu = _MOD.generate_cographs(9)
    for n in range(4, 10):
        for cocomps, g in cnu[n]:
            _MOD.check_lemmas_1_3_4(g)
            qs = sorted(_MOD.q_val(h) for h in cocomps)
            val, _, _, _ = _MOD.solve_exact_predamaged(g)
            assert val == qs[0] + qs[1]


def test_theorem_a_and_b_all_subsets_n_le_8():
    _, _, cnu = _MOD.generate_cographs(8)
    for n in range(4, 9):
        for cocomps, g in cnu[n]:
            qs = sorted(_MOD.q_val(h) for h in cocomps)
            q1, ub = qs[0], qs[0] + qs[1]
            _, F_by_mask, pair_idx, _ = _MOD.solve_exact_predamaged(g)
            for M in range(1 << n):
                Fm = F_by_mask[M]
                for z0 in range(n):
                    best_any = max(Fm[pair_idx[z0][s0]] for s0 in range(n) if pair_idx[z0][s0] >= 0)
                    assert best_any >= ub
                    if M.bit_count() < q1:
                        best_undam = max(
                            Fm[pair_idx[z0][s0]]
                            for s0 in range(n)
                            if not ((M >> s0) & 1) and pair_idx[z0][s0] >= 0
                        )
                        assert best_undam >= 2 * q1 - M.bit_count()


def test_constructive_strategy_dfs_n_le_10():
    _, _, cnu = _MOD.generate_cographs(10)
    for n in range(4, 11):
        for _, g in cnu[n]:
            _MOD.verify_constructive_dfs(g, check_all_D=(n <= 7))


def test_deep_cotree_gadgets():
    K1 = [0]
    K2bar = [0, 0]
    K3bar = [0, 0, 0]
    K4bar = [0, 0, 0, 0]
    C4 = _MOD.join_graphs([K2bar, K2bar])
    K1_C4 = _MOD.disjoint_union([K1, C4])
    C8 = _MOD.join_graphs([K3bar, K1_C4])
    H9 = _MOD.disjoint_union([C8, K1])
    H10 = _MOD.disjoint_union([C8, K2bar])
    for cocomps in [[H9, K3bar], [H9, K4bar], [H9, K1_C4], [H10, K4bar]]:
        g = _MOD.join_graphs(cocomps)
        _MOD.check_lemmas_1_3_4(g)
        qs = sorted(_MOD.q_val(h) for h in cocomps)
        ub = qs[0] + qs[1]
        val, _, _, _ = _MOD.solve_exact_predamaged(g, cap=ub)
        assert val == ub
        _MOD.verify_constructive_dfs(g, check_all_D=False)


def test_negative_controls():
    p4 = [2, 5, 10, 4]
    g_p4_p4 = _MOD.join_graphs([p4, p4])
    assert not _MOD.is_p4_free(g_p4_p4)
    val1, _, _, _ = _MOD.solve_exact_predamaged(g_p4_p4)
    assert val1 == 1 < 2

    p4_k1 = [2, 5, 10, 4, 0]
    g_p4k1 = _MOD.join_graphs([p4_k1, p4_k1])
    assert not _MOD.is_p4_free(g_p4k1)
    val2, _, _, _ = _MOD.solve_exact_predamaged(g_p4k1)
    assert val2 == 3 < 4

    # Universal vertex cograph
    univ = _MOD.join_graphs([[0], [0, 0, 0]])
    val_u, _, _, _ = _MOD.solve_exact_predamaged(univ)
    assert val_u == 0


def test_full_verify_script():
    _MOD.run_all_checks()
