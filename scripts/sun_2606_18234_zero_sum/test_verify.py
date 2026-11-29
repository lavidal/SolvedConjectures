import math
import pytest

from verify import (
    MODULAR_S2_4_K17,
    MODULAR_S2_5_K23,
    MODULAR_T2_5_K21,
    build_hypercube_avoider,
    build_t2_avoider,
    check_avoider_bruteforce,
    check_avoider_dp,
    check_conj11_i_exact,
    check_s1_exact,
    check_s2_3_exact,
    check_w2_2_exact,
    is_consistent_mod_n,
)


def test_theorem1_hypercube_bruteforce_and_dp():
    for r, n in [(2, 2), (2, 3), (2, 4), (3, 2)]:
        s = build_hypercube_avoider(r, n)
        assert len(s) == 2 * (2**r - 1) * (n - 1)
        _, bad = check_avoider_bruteforce(n, s)
        assert bad == 0

    for n in range(2, 9):
        assert check_avoider_dp(n, build_hypercube_avoider(2, n)) == 0
    for n in (2, 3, 4):
        assert check_avoider_dp(n, build_hypercube_avoider(3, n)) == 0


def test_theorem2_unimodular_t2():
    t5 = build_t2_avoider(5)
    assert len(t5) == 24
    _, bad5 = check_avoider_bruteforce(5, t5, require_coprime=True)
    assert bad5 == 0

    for n in (5, 7, 11, 13, 17, 19, 25):
        tn = build_t2_avoider(n)
        assert len(tn) == 6 * n - 6
        assert check_avoider_dp(n, tn, require_coprime=True) == 0


def test_modular_avoiders_exact():
    z4, b4 = check_avoider_bruteforce(4, MODULAR_S2_4_K17)
    assert z4 == 156 and b4 == 0

    z5, b5 = check_avoider_bruteforce(5, MODULAR_S2_5_K23)
    assert z5 > 0 and b5 == 0

    zt5, bt5 = check_avoider_bruteforce(5, MODULAR_T2_5_K21, require_coprime=True)
    assert zt5 == 1096 and bt5 == 0


def test_howell_consistency_edge_cases():
    # Single-RHS cases over Z/4Z
    assert is_consistent_mod_n([[2]], [[2]], 1, 4) is True
    assert is_consistent_mod_n([[2]], [[1]], 1, 4) is False
    assert is_consistent_mod_n([[2, 1], [0, 2]], [[1], [1]], 2, 4) is False
    assert is_consistent_mod_n([[2, 2], [1, 1]], [[0], [1]], 2, 4) is False

    # Multi-RHS (num_rhs=2) with best_v > 0 extra-row propagation over Z/4Z and Z/9Z
    assert is_consistent_mod_n([[2, 2], [0, 2]], [[2, 0], [0, 2]], 2, 4) is True
    assert is_consistent_mod_n([[2, 2], [0, 2]], [[2, 0], [0, 1]], 2, 4) is False
    assert is_consistent_mod_n([[3, 3], [0, 6]], [[3, 6], [6, 3]], 2, 9) is True
    assert is_consistent_mod_n([[3, 3], [0, 6]], [[3, 1], [6, 3]], 2, 9) is False


def test_small_case_certificates():
    cnt, witness = check_s2_3_exact()
    assert cnt == 112 and witness is None

    cnt_w2, witness_w2 = check_w2_2_exact()
    assert cnt_w2 == 21 and witness_w2 is None

    cnt_4_full, witness_4_full = check_s1_exact(4, 9, use_lemma21=False)
    assert cnt_4_full == 30 and witness_4_full is None

    expected_s1 = {4: 6, 5: 35, 6: 674}
    for n in (4, 5, 6):
        _, w2n = check_s1_exact(n, 2 * n)
        assert w2n is not None
        cnt_n, w2n1 = check_s1_exact(n, 2 * n + 1)
        assert cnt_n == expected_s1[n] and w2n1 is None

    expected_c11 = {3: 1, 4: 10, 5: 35, 6: 515}
    for n in (3, 4, 5, 6):
        cnt_c, wc = check_conj11_i_exact(n)
        assert cnt_c == expected_c11[n] and wc is None


def test_negative_controls():
    # Adding 1 extra copy of (1, 0) to S_2(4) breaks avoidance
    broken = build_hypercube_avoider(2, 4) + [(1, 0)]
    _, bad = check_avoider_bruteforce(4, broken)
    assert bad > 0

    # Coprime requirement fails for T_2(3) since coordinates include multiples of 3
    t3 = build_t2_avoider(3)
    assert any(math.gcd(c, 3) != 1 for v in t3 for c in v)
    with pytest.raises(AssertionError):
        check_avoider_dp(3, t3, require_coprime=True)
