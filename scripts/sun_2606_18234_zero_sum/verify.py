"""
Exact deterministic verifier for:
  Disproof of Zhi-Wei Sun's Conjecture 1.2 (arXiv:2606.18234),
  Exponential Hypercube Lower Bounds for s_r(n) and t_2(n),
  and Exact Small-Case Certifications via Howell Normal Form.

Policy: 100% exact integer / modular arithmetic (zero floating-point operations).
"""

import itertools
import math
import random
import time


# ---------------------------------------------------------------------------
# 1. Exact Brute-Force & DP Avoiders Checkers
# ---------------------------------------------------------------------------

def check_avoider_bruteforce(
    n: int,
    vecs: list[tuple[int, ...]],
    require_coprime: bool = False,
    subset_sizes: tuple[int, ...] | None = None,
) -> tuple[int, int]:
    """
    Exhaustively checks all subsets of vecs whose cardinality is in subset_sizes
    (defaults to (n,)).
    Asserts all vectors are nonzero mod n (and all coordinates coprime to n if require_coprime).
    Returns (num_zero_mod_n, num_bad_not_zero_mod_n2).
    """
    if subset_sizes is None:
        subset_sizes = (n,)
    assert n >= 2 and len(vecs) >= min(subset_sizes)
    r = len(vecs[0])
    n2 = n * n
    for v in vecs:
        assert len(v) == r
        assert any(c % n != 0 for c in v), f"Vector {v} is zero mod {n}"
        if require_coprime:
            assert all(math.gcd(c, n) == 1 for c in v), f"Vector {v} not coprime to {n}"

    zero_mod_n = 0
    bad = 0
    for sz in subset_sizes:
        for comb in itertools.combinations(vecs, sz):
            sums = [sum(comb[i][d] for i in range(sz)) for d in range(r)]
            if all(s % n == 0 for s in sums):
                zero_mod_n += 1
                if any(s % n2 != 0 for s in sums):
                    bad += 1
    return zero_mod_n, bad


def check_avoider_dp(n: int, vecs: list[tuple[int, ...]], require_coprime: bool = False) -> int:
    """
    Exact reachable-sums DP modulo n^2 for subset sizes 0..n (all integer tuples).
    Returns the number of distinct reachable bad sums in (nZ/n^2Z)^r \\ {0}.
    """
    assert n >= 2 and len(vecs) >= n
    r = len(vecs[0])
    n2 = n * n
    for v in vecs:
        assert len(v) == r
        assert any(c % n != 0 for c in v), f"Vector {v} is zero mod {n}"
        if require_coprime:
            assert all(math.gcd(c, n) == 1 for c in v), f"Vector {v} not coprime to {n}"

    dp: list[set[tuple[int, ...]]] = [set() for _ in range(n + 1)]
    dp[0].add((0,) * r)
    for v in vecs:
        vm = tuple(c % n2 for c in v)
        for c in range(n, 0, -1):
            prev_set = dp[c - 1]
            cur_set = dp[c]
            for prev in prev_set:
                cur_set.add(tuple((prev[d] + vm[d]) % n2 for d in range(r)))

    bad_sums = 0
    for s in dp[n]:
        if all(x % n == 0 for x in s) and any(x != 0 for x in s):
            bad_sums += 1
    return bad_sums


def build_hypercube_avoider(r: int, n: int) -> list[tuple[int, ...]]:
    """Constructs S_r(n) of length 2*(2^r - 1)*(n - 1) from Theorem 1."""
    er = [v for v in itertools.product((0, 1), repeat=r) if any(v)]
    neg_er = [tuple(-x for x in v) for v in er]
    return (er + neg_er) * (n - 1)


def build_t2_avoider(n: int) -> list[tuple[int, int]]:
    """Constructs T_2(n) = A(S_2(n)) of length 6*(n - 1) from Theorem 2, A = [[1,1],[1,2]]."""
    s2 = build_hypercube_avoider(2, n)
    return [(x + y, x + 2 * y) for (x, y) in s2]


# ---------------------------------------------------------------------------
# 2. Exact Howell Normal Form Solver over Z/nZ (Proposition 3)
# ---------------------------------------------------------------------------

def factor_prime_powers(n: int) -> list[tuple[int, int]]:
    res = []
    d = 2
    temp = n
    while d * d <= temp:
        if temp % d == 0:
            pe = 1
            while temp % d == 0:
                temp //= d
                pe *= d
            res.append((d, pe))
        d += 1
    if temp > 1:
        res.append((temp, temp))
    return res


def is_consistent_mod_pe(rows_A: list[list[int]], rows_B: list[list[int]], num_vars: int, p: int, pe: int) -> bool:
    """
    Decides whether A x_c == B_c (mod p^e) has a solution for every RHS column c
    in B, using exact Howell normal form reduction over Z/p^e Z.
    """
    if not rows_A:
        return True
    num_rhs = len(rows_B[0])
    M = [[x % pe for x in a] + [y % pe for y in b] for a, b in zip(rows_A, rows_B)]
    r = 0
    for col in range(num_vars):
        best_i = -1
        best_v = -1
        for i in range(r, len(M)):
            val = M[i][col]
            if val != 0:
                v = 0
                t = val
                while t % p == 0:
                    t //= p
                    v += 1
                if best_i == -1 or v < best_v:
                    best_v = v
                    best_i = i
                    if v == 0:
                        break
        if best_i == -1:
            continue
        M[r], M[best_i] = M[best_i], M[r]
        pv = p ** best_v
        unit = (M[r][col] // pv) % pe
        inv = pow(unit, -1, pe)
        M[r] = [(x * inv) % pe for x in M[r]]
        for i in range(r + 1, len(M)):
            if M[i][col] != 0:
                factor = M[i][col] // pv
                row_r = M[r]
                row_i = M[i]
                for j in range(col, num_vars + num_rhs):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % pe
        if best_v > 0:
            mult = pe // pv
            extra = [(x * mult) % pe for x in M[r]]
            if any(extra[j] != 0 for j in range(col + 1, num_vars)):
                M.append(extra)
            elif any(extra[j] != 0 for j in range(num_vars, num_vars + num_rhs)):
                return False
        r += 1
    for i in range(r, len(M)):
        assert all(M[i][j] == 0 for j in range(num_vars))
        if any(M[i][j] != 0 for j in range(num_vars, num_vars + num_rhs)):
            return False
    return True


def is_consistent_mod_n(rows_A: list[list[int]], rows_B: list[list[int]], num_vars: int, n: int) -> bool:
    if not rows_A:
        return True
    for p, pe in factor_prime_powers(n):
        if not is_consistent_mod_pe(rows_A, rows_B, num_vars, p, pe):
            return False
    return True


# ---------------------------------------------------------------------------
# 3. Exhaustive Profile Enumeration & Certification Helpers
# ---------------------------------------------------------------------------

def _unit_reduced_s1_profiles(n: int, k: int, max_mult: int) -> list[tuple[int, ...]]:
    """
    Generates all nonzero-residue multiplicity profiles (m(1), ..., m(n-1)) summing to k
    with 0 <= m(r) <= max_mult, canonicalized modulo (Z/nZ)^*.
    """
    profiles: list[tuple[int, ...]] = []

    def gen(idx: int, rem: int, cur: list[int]) -> None:
        if idx == n - 1:
            if rem == 0:
                profiles.append(tuple(cur))
            return
        for c in range(min(max_mult, rem) + 1):
            cur.append(c)
            gen(idx + 1, rem - c, cur)
            cur.pop()

    gen(0, k, [])
    units = [u for u in range(1, n) if math.gcd(u, n) == 1]
    seen: set[tuple[int, ...]] = set()
    uniq: list[tuple[int, ...]] = []
    for p in profiles:
        canon = min(tuple(p[((r * u) % n) - 1] for r in range(1, n)) for u in units)
        if canon not in seen:
            seen.add(canon)
            uniq.append(p)
    return uniq


def _check_1d_subset_sizes(
    n: int,
    k: int,
    subset_sizes: tuple[int, ...],
    max_mult: int | None = None,
) -> tuple[int, tuple[int, ...] | None]:
    """
    Exhaustively tests whether an avoider of length k exists for 1-D sums in
    subset_sizes, using Howell normal form over Z/nZ.
    """
    bound = n if max_mult is None else max_mult
    uniq = _unit_reduced_s1_profiles(n, k, bound)
    for prof in uniq:
        elems = []
        for r_idx, cnt in enumerate(prof):
            elems.extend([r_idx + 1] * cnt)
        rows_A = []
        rows_B = []
        for sz in subset_sizes:
            for comb in itertools.combinations(range(k), sz):
                rsum = sum(elems[i] for i in comb)
                if rsum % n == 0:
                    row = [0] * k
                    for i in comb:
                        row[i] = 1
                    rows_A.append(row)
                    rows_B.append([(-(rsum // n)) % n])
        if is_consistent_mod_n(rows_A, rows_B, k, n):
            return len(uniq), prof
    return len(uniq), None


def check_s1_exact(n: int, k: int, use_lemma21: bool = True) -> tuple[int, tuple[int, ...] | None]:
    """Exhaustively tests s_1(n) at length k (with or without Lemma 2.1 bound m(r) <= n)."""
    max_mult = n if use_lemma21 else k
    return _check_1d_subset_sizes(n, k, (n,), max_mult=max_mult)


def check_conj11_i_exact(n: int) -> tuple[int, tuple[int, ...] | None]:
    """Exhaustively checks v5 Conjecture 1.1(i) for n (k = 2n-1, |I| in {n, n+1})."""
    return _check_1d_subset_sizes(n, 2 * n - 1, (n, n + 1), max_mult=n)


def check_s2_3_exact() -> tuple[int, tuple[int, ...] | None]:
    """
    Exhaustively certifies s_2(3) <= 13 by checking all multiplicity profiles
    in {0,1,2,3}^8 summing to 13 that survive the triple-3 obstruction (Theorem 1.4(i)).
    """
    V = [(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)]
    valid_profiles = []
    for m in itertools.product(range(4), repeat=8):
        if sum(m) != 13:
            continue
        ok = True
        for i in range(8):
            if m[i] == 3:
                for j in range(8):
                    if j == i or m[j] == 0:
                        continue
                    for l in range(j + 1, 8):
                        if l == i or m[l] == 0:
                            continue
                        if (V[i][0] + V[j][0] + V[l][0]) % 3 == 0 and (V[i][1] + V[j][1] + V[l][1]) % 3 == 0:
                            ok = False
                            break
                    if not ok:
                        break
            if not ok:
                break
        if ok:
            valid_profiles.append(m)

    for m in valid_profiles:
        elems = []
        for i, cnt in enumerate(m):
            elems.extend([V[i]] * cnt)
        rows_A = []
        rows_B = []
        for comb in itertools.combinations(range(13), 3):
            sx = sum(elems[i][0] for i in comb)
            sy = sum(elems[i][1] for i in comb)
            if sx % 3 == 0 and sy % 3 == 0:
                row = [0] * 13
                for i in comb:
                    row[i] = 1
                rows_A.append(row)
                rows_B.append([(-(sx // 3)) % 3, (-(sy // 3)) % 3])
        if is_consistent_mod_n(rows_A, rows_B, 13, 3):
            return len(valid_profiles), m
    return len(valid_profiles), None


def check_w2_2_exact() -> tuple[int, tuple[int, int, int] | None]:
    """
    Exhaustively certifies w_2(2) <= 5 across all 21 multiplicity profiles
    of length 5 over (Z/2Z)^2 \\ {(0,0)} via Howell normal form over Z/2Z.
    Also verifies the 4-element lower-bound avoider [(1,0), (-1,0), (0,1), (0,-1)].
    """
    lb_vecs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    _, lb_bad = check_avoider_bruteforce(2, lb_vecs, subset_sizes=(1, 2, 3, 4))
    assert lb_bad == 0

    V = [(0, 1), (1, 0), (1, 1)]
    profiles = []
    for c0 in range(6):
        for c1 in range(6 - c0):
            c2 = 5 - c0 - c1
            profiles.append((c0, c1, c2))
    assert len(profiles) == 21

    for prof in profiles:
        elems = [V[0]] * prof[0] + [V[1]] * prof[1] + [V[2]] * prof[2]
        rows_A = []
        rows_B = []
        for sz in (2, 3, 4, 5):
            for comb in itertools.combinations(range(5), sz):
                sx = sum(elems[i][0] for i in comb)
                sy = sum(elems[i][1] for i in comb)
                if sx % 2 == 0 and sy % 2 == 0:
                    row = [0] * 5
                    for i in comb:
                        row[i] = 1
                    rows_A.append(row)
                    rows_B.append([(-(sx // 2)) % 2, (-(sy // 2)) % 2])
        if is_consistent_mod_n(rows_A, rows_B, 5, 2):
            return len(profiles), prof
    return len(profiles), None


# Non-trivial modular-cancellation avoiders discovered via Howell SA
MODULAR_S2_4_K17 = [
    (8, 10), (5, 5), (5, 5), (5, 5), (6, 5), (6, 5), (6, 5), (2, 6),
    (2, 3), (2, 3), (2, 3), (3, 0), (3, 0), (3, 0), (3, 3), (3, 3), (3, 3),
]

MODULAR_S2_5_K23 = [
    (4, 7), (0, 1), (4, 7), (4, 21), (4, 21), (21, 23), (21, 9), (21, 9),
    (0, 1), (0, 1), (4, 21), (21, 23), (0, 1), (0, 4), (0, 4), (0, 4),
    (0, 4), (21, 23), (21, 23), (4, 7), (4, 7), (21, 9), (4, 21),
]

MODULAR_T2_5_K21 = [
    (8, 22), (6, 8), (6, 8), (4, 8), (4, 8), (8, 22), (3, 4), (6, 8),
    (1, 4), (4, 8), (3, 4), (1, 4), (6, 8), (1, 4), (3, 4), (11, 1),
    (1, 4), (4, 8), (8, 22), (8, 22), (3, 4),
]


def main() -> None:
    t0 = time.time()
    checks = 0

    # 1. Theorem 1: S_r(n) of length 2*(2^r - 1)*(n - 1)
    for r, n in [(2, 2), (2, 3), (2, 4), (3, 2)]:
        s = build_hypercube_avoider(r, n)
        assert len(s) == 2 * (2**r - 1) * (n - 1)
        _, bad = check_avoider_bruteforce(n, s)
        assert bad == 0
        checks += 1
    for n in range(2, 11):
        s = build_hypercube_avoider(2, n)
        assert len(s) == 6 * n - 6
        assert check_avoider_dp(n, s) == 0
        checks += 1
    for n in range(2, 6):
        s = build_hypercube_avoider(3, n)
        assert len(s) == 14 * n - 14
        assert check_avoider_dp(n, s) == 0
        checks += 1
    for n in (2, 3):
        s = build_hypercube_avoider(4, n)
        assert len(s) == 30 * n - 30
        assert check_avoider_dp(n, s) == 0
        checks += 1
    print("[PASS] Theorem 1: Hypercube avoiders S_r(n) verified (brute-force + DP).", flush=True)

    # 2. Theorem 2: T_2(n) = A(S_2(n)) for gcd(n, 6) == 1
    assert 1 * 2 - 1 * 1 == 1
    assert (1 * 2 + 1 * (-1), 1 * (-1) + 1 * 1) == (1, 0)
    assert (1 * 2 + 2 * (-1), 1 * (-1) + 2 * 1) == (0, 1)
    t5 = build_t2_avoider(5)
    assert len(t5) == 24
    _, bad5 = check_avoider_bruteforce(5, t5, require_coprime=True)
    assert bad5 == 0
    checks += 1
    for n in (5, 7, 11, 13, 17, 19, 25):
        tn = build_t2_avoider(n)
        assert len(tn) == 6 * n - 6
        assert check_avoider_dp(n, tn, require_coprime=True) == 0
        checks += 1
    print("[PASS] Theorem 2: Unimodular avoiders T_2(n) verified for gcd(n,6)=1.", flush=True)

    # 3. Non-trivial modular-cancellation avoiders (brute force)
    z4, b4 = check_avoider_bruteforce(4, MODULAR_S2_4_K17, require_coprime=False)
    assert z4 == 156 and b4 == 0
    z5, b5 = check_avoider_bruteforce(5, MODULAR_S2_5_K23, require_coprime=False)
    assert z5 > 0 and b5 == 0
    zt5, bt5 = check_avoider_bruteforce(5, MODULAR_T2_5_K21, require_coprime=True)
    assert zt5 == 1096 and bt5 == 0
    checks += 3
    print("[PASS] Modular-cancellation avoiders verified by exact C(k,n) brute force.", flush=True)

    # 4. Howell solver unit check against brute force (150 2-RHS systems over Z/4Z, Z/6Z, Z/9Z)
    rng = random.Random(20261129)
    for n in (4, 6, 9):
        for _ in range(50):
            m = rng.randint(1, 5)
            A = [[rng.randrange(n) for _ in range(4)] for _ in range(m)]
            B = [[rng.randrange(n), rng.randrange(n)] for _ in range(m)]
            got = is_consistent_mod_n(A, B, 4, n)
            exp0 = any(
                all(sum(A[i][j] * x[j] for j in range(4)) % n == B[i][0] for i in range(m))
                for x in itertools.product(range(n), repeat=4)
            )
            exp1 = any(
                all(sum(A[i][j] * x[j] for j in range(4)) % n == B[i][1] for i in range(m))
                for x in itertools.product(range(n), repeat=4)
            )
            assert got == (exp0 and exp1)
            checks += 1
    print("[PASS] Howell normal form solver verified against brute force (150 2-RHS systems).", flush=True)

    # 5. Exhaustive small-case certifications
    cnt_2_3, witness_2_3 = check_s2_3_exact()
    assert cnt_2_3 == 112 and witness_2_3 is None
    cnt_w2, witness_w2 = check_w2_2_exact()
    assert cnt_w2 == 21 and witness_w2 is None
    cnt_4_full, witness_4_full = check_s1_exact(4, 9, use_lemma21=False)
    assert cnt_4_full == 30 and witness_4_full is None
    checks += 3

    expected_s1_counts = {4: 6, 5: 35, 6: 674, 7: 1794}
    for n in (4, 5, 6, 7):
        _, w_good = check_s1_exact(n, 2 * n)
        assert w_good is not None  # negative control: 2n admits an avoider!
        cnt_bad, w_bad = check_s1_exact(n, 2 * n + 1)
        assert cnt_bad == expected_s1_counts[n] and w_bad is None
        checks += 2

    expected_c11_counts = {3: 1, 4: 10, 5: 35, 6: 515, 7: 1176}
    for n in (3, 4, 5, 6, 7):
        cnt_c, wc = check_conj11_i_exact(n)
        assert cnt_c == expected_c11_counts[n] and wc is None
        checks += 1
    print("[PASS] Exhaustive Howell certificates: s_2(3)=13, w_2(2)=5, s_1(4..7)=2n+1, Conj 1.1(i) n=3..7.", flush=True)

    # 6. Negative controls
    bad_s = build_hypercube_avoider(2, 4) + [(1, 0)]
    assert check_avoider_dp(4, bad_s) > 0
    _, bad_cnt = check_avoider_bruteforce(4, bad_s)
    assert bad_cnt > 0
    t3 = build_t2_avoider(3)
    assert any(math.gcd(c, 3) != 1 for v in t3 for c in v)
    checks += 3
    print("[PASS] Negative controls passed.", flush=True)

    print(f"\nALL CHECKS PASSED ({checks} total exact checks in {time.time() - t0:.2f}s, zero floats).")


if __name__ == "__main__":
    main()
