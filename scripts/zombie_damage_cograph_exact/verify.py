"""Exact deterministic verifier for Conjecture 20 of Davila (arXiv:2607.16382) on cographs.

Uses pure Python integer and bitmask arithmetic (zero floats, zero external dependencies).
Checks:
  1. Exact minimax solver validation against known theorems (P_n, C_n, K_{n1,...,nk}, Prop. 2).
  2. Lemmas 1, 3, and 4 exhaustively on all connected universal-free cographs n <= 10.
  3. Exact minimax verification of zdmg(G) = q(H_(1)) + q(H_(2)) on all n <= 9 (361 graphs).
  4. Theorem A & Theorem B exact table + constructive strategy DFS for ALL 2^n subsets D on n <= 7
     and D = 0 on all n <= 10 (1,141 graphs).
  5. Gadget / deep-cotree stress tests up to n = 14.
  6. Negative controls: non-cograph joins P4 + P4 and (P4 u K1) + (P4 u K1), universal vertex,
     and the C8 pre-damaged undamaged-s0 tightness example.
"""
from collections import deque
import itertools


def all_pairs_dist(adj):
    """Exact unweighted shortest-path distance matrix via BFS."""
    n = len(adj)
    dist = [[n + 1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[s][u] + 1
            mask = adj[u]
            while mask:
                lsb = mask & -mask
                v = lsb.bit_length() - 1
                mask ^= lsb
                if dist[s][v] > du:
                    dist[s][v] = du
                    q.append(v)
    return dist


def connected_components(adj):
    """Return sorted vertex lists of connected components of adj."""
    n = len(adj)
    vis = [False] * n
    comps = []
    for i in range(n):
        if not vis[i]:
            comp = []
            dq = deque([i])
            vis[i] = True
            while dq:
                u = dq.popleft()
                comp.append(u)
                m = adj[u]
                while m:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    m ^= lsb
                    if not vis[v]:
                        vis[v] = True
                        dq.append(v)
            comps.append(sorted(comp))
    return comps


def induced_subgraph(adj, verts):
    """Return induced adjacency bitmask list on `verts`."""
    sub = [0] * len(verts)
    for i, v in enumerate(verts):
        m = adj[v]
        sm = 0
        for j, u in enumerate(verts):
            if (m >> u) & 1:
                sm |= 1 << j
        sub[i] = sm
    return sub


def cocomponents(adj):
    """Return list of (vertex_list, induced_adj) for the co-components of adj."""
    n = len(adj)
    all_mask = (1 << n) - 1
    comp_adj = [all_mask ^ adj[u] ^ (1 << u) for u in range(n)]
    groups = connected_components(comp_adj)
    return [(verts, induced_subgraph(adj, verts)) for verts in groups]


def has_universal(adj):
    """Check whether adj has a vertex adjacent to all other vertices."""
    n = len(adj)
    return any(m.bit_count() == n - 1 for m in adj)


def q_val(adj):
    """Compute q(H) = n(H) - 1 - Delta(H)."""
    n = len(adj)
    delta = max(m.bit_count() for m in adj)
    return n - 1 - delta


def is_p4_free(adj):
    """Brute-force check that adj contains no induced P4."""
    n = len(adj)
    for a in range(n):
        for b in range(n):
            if b == a or not ((adj[a] >> b) & 1):
                continue
            for c in range(n):
                if c == a or c == b or not ((adj[b] >> c) & 1) or ((adj[a] >> c) & 1):
                    continue
                for d in range(n):
                    if d in (a, b, c):
                        continue
                    if ((adj[c] >> d) & 1) and not ((adj[a] >> d) & 1) and not ((adj[b] >> d) & 1):
                        return False
    return True


def disjoint_union(graphs):
    n_tot = sum(len(g) for g in graphs)
    adj = [0] * n_tot
    offset = 0
    for g in graphs:
        m = len(g)
        for u in range(m):
            adj[offset + u] = g[u] << offset
        offset += m
    return adj


def join_graphs(graphs):
    n_tot = sum(len(g) for g in graphs)
    adj = [0] * n_tot
    all_mask = (1 << n_tot) - 1
    offset = 0
    for g in graphs:
        m = len(g)
        block_mask = ((1 << m) - 1) << offset
        outside_mask = all_mask ^ block_mask
        for u in range(m):
            adj[offset + u] = (g[u] << offset) | outside_mask
        offset += m
    return adj


def generate_cographs(max_n):
    """Generate all non-isomorphic cographs up to max_n via canonical cotree multisets."""
    conn = {1: [[0]]}
    disc = {1: []}
    conn_no_univ = {1: []}

    def multiset_partitions(total, parts_by_size, min_size=1):
        results = []

        def size_parts(rem, min_s, current):
            if rem == 0:
                if sum(c for _, c in current) >= 2:
                    choices_per_size = [
                        itertools.combinations_with_replacement(parts_by_size[s], c)
                        for s, c in current
                    ]
                    for prod in itertools.product(*choices_per_size):
                        merged = []
                        for tup in prod:
                            merged.extend(tup)
                        results.append(merged)
                return
            for s in range(min_s, rem + 1):
                if not parts_by_size.get(s):
                    continue
                max_c = rem // s
                for c in range(1, max_c + 1):
                    current.append((s, c))
                    size_parts(rem - c * s, s + 1, current)
                    current.pop()

        size_parts(total, min_size, [])
        return results

    for n in range(2, max_n + 1):
        disc_parts = multiset_partitions(n, conn, min_size=1)
        disc[n] = [disjoint_union(p) for p in disc_parts]

        co_pool = {1: conn[1]}
        for s in range(2, n):
            co_pool[s] = disc[s]
        conn_parts = multiset_partitions(n, co_pool, min_size=1)
        conn[n] = [join_graphs(p) for p in conn_parts]

        cnu_parts = multiset_partitions(n, disc, min_size=2)
        conn_no_univ[n] = [(p, join_graphs(p)) for p in cnu_parts]

    return conn, disc, conn_no_univ


def solve_exact_predamaged(adj, cap=None):
    """Exact least-fixed-point minimax solver for pre-damaged zombie damage game (G, D).

    If cap is None, solves exact values for all masks M in 0..2^n-1.
    If cap is an integer, computes min(value, cap) exactly for D = 0.
    Returns (zdmg_value, F_by_mask, pair_idx, pairs_ge2).
    """
    n = len(adj)
    dist = all_pairs_dist(adj)
    all_mask = (1 << n) - 1
    neighbors = [[] for _ in range(n)]
    closed_neighbors = [adj[u] | (1 << u) for u in range(n)]
    for u in range(n):
        m = adj[u]
        nb = []
        while m:
            lsb = m & -m
            nb.append(lsb.bit_length() - 1)
            m ^= lsb
        neighbors[u] = nb

    pairs_ge2 = [(z, s) for z in range(n) for s in range(n) if dist[z][s] >= 2]
    zmoves = [[None] * n for _ in range(n)]
    for z, s in pairs_ge2:
        zmoves[z][s] = [zp for zp in neighbors[z] if dist[zp][s] == dist[z][s] - 1]

    active_zp_s = sorted({(zp, s) for z, s in pairs_ge2 for zp in zmoves[z][s]})
    surv_moves = {}
    for zp, s in active_zp_s:
        cand = closed_neighbors[s] & (all_mask ^ closed_neighbors[zp])
        lst = []
        while cand:
            lsb = cand & -cand
            lst.append(lsb.bit_length() - 1)
            cand ^= lsb
        surv_moves[(zp, s)] = lst

    pair_idx = [[-1] * n for _ in range(n)]
    for i, (z, s) in enumerate(pairs_ge2):
        pair_idx[z][s] = i
    num_p = len(pairs_ge2)
    g_idx_map = {pair: i for i, pair in enumerate(active_zp_s)}
    num_g = len(active_zp_s)
    z_trans = [[g_idx_map[(zp, s)] for zp in zmoves[z][s]] for (z, s) in pairs_ge2]
    s_trans = [[pair_idx[zp][sp] for sp in surv_moves[(zp, s)]] for (zp, s) in active_zp_s]
    g_s_vertex = [s for (_, s) in active_zp_s]

    top = n if cap is None or cap >= n else cap
    F_by_mask = {}
    top_vec = [top] * num_p
    by_pop = [[] for _ in range(top)]
    for M in range(all_mask + 1):
        bc = M.bit_count()
        if bc < top:
            by_pop[bc].append(M)
        elif bc == top:
            F_by_mask[M] = top_vec

    for k in range(top - 1, -1, -1):
        for M in by_pop[k]:
            G_cur = [k] * num_g
            in_m_g = []
            for gi in range(num_g):
                s = g_s_vertex[gi]
                if (M >> s) & 1:
                    if s_trans[gi]:
                        in_m_g.append(gi)
                else:
                    M2 = M | (1 << s)
                    F2 = F_by_mask[M2]
                    best = k + 1
                    for fi in s_trans[gi]:
                        v = F2[fi]
                        if v > best:
                            best = v
                    G_cur[gi] = best

            F_cur = [k] * num_p
            while True:
                changed = False
                for pi in range(num_p):
                    best_z = top + 1
                    for gi in z_trans[pi]:
                        v = G_cur[gi]
                        if v < best_z:
                            best_z = v
                    if best_z > F_cur[pi]:
                        F_cur[pi] = best_z
                        changed = True
                if not changed or not in_m_g:
                    break
                changed_g = False
                for gi in in_m_g:
                    best_s = k
                    for fi in s_trans[gi]:
                        v = F_cur[fi]
                        if v > best_s:
                            best_s = v
                    if best_s > G_cur[gi]:
                        G_cur[gi] = best_s
                        changed_g = True
                if not changed_g:
                    break

            F_by_mask[M] = F_cur

    F0 = F_by_mask[0]
    best_z = top + 1
    for z0 in range(n):
        worst_s = 0
        for s0 in range(n):
            pi = pair_idx[z0][s0]
            if pi >= 0 and F0[pi] > worst_s:
                worst_s = F0[pi]
        if worst_s < best_z:
            best_z = worst_s
    return best_z, F_by_mask, pair_idx, pairs_ge2


class SurvivorStrategy:
    """Explicit recursive survivor strategy realizing Theorem A and Theorem B."""

    def __init__(self, adj):
        self.adj = adj
        self.n = len(adj)
        self.cc = cocomponents(adj)
        self.vert_to_cc = [0] * self.n
        self.cc_q = []
        self.comp_info = []
        self.vert_to_comp = [None] * self.n
        for k, (verts, hadj) in enumerate(self.cc):
            self.cc_q.append(q_val(hadj))
            for v in verts:
                self.vert_to_cc[v] = k
            comps = connected_components(hadj)
            c_list = []
            for ci, local_verts in enumerate(comps):
                orig_verts = [verts[u] for u in local_verts]
                cadj = induced_subgraph(adj, orig_verts)
                hu = has_universal(cadj)
                child = None if hu else SurvivorStrategy(cadj)
                c_list.append((orig_verts, hu, child))
                for li, ov in enumerate(orig_verts):
                    self.vert_to_comp[ov] = (k, ci, li)
            self.comp_info.append(c_list)
        qs = sorted(self.cc_q)
        self.q1, self.q2 = qs[0], qs[1]
        self.T = self.q1 + self.q2
        self.cc_masks = [sum(1 << v for v in verts) for verts, _ in self.cc]
        self.comp_masks = [
            [sum(1 << v for v in orig_verts) for (orig_verts, _, _) in c_list]
            for c_list in self.comp_info
        ]

    def _choose_in_A_entry(self, z, D):
        k, ci, li = self.vert_to_comp[z]
        H_mask = self.cc_masks[k]
        C_mask = self.comp_masks[k][ci]
        R_mask = H_mask ^ C_mask
        undam_R = R_mask & ~D
        if undam_R:
            s = (undam_R & -undam_R).bit_length() - 1
            return s, ("top", None)

        D_k = D & H_mask
        D_C = D & C_mask
        d_k = D_k.bit_count()
        d_C = D_C.bit_count()
        orig_verts, hu, child = self.comp_info[k][ci]
        if d_k < self.cc_q[k]:
            assert not hu
            d_out_C = (D & ~C_mask).bit_count()
            if d_out_C + 2 * child.q1 - d_C >= self.T:
                D_local = 0
                for idx_v, ov in enumerate(orig_verts):
                    if (D >> ov) & 1:
                        D_local |= 1 << idx_v
                s_local, c_state = child.init_B(li, D_local)
                s_global = orig_verts[s_local]
                assert not ((D >> s_global) & 1)
                return s_global, ("child", (k, ci, c_state))

        s = (R_mask & -R_mask).bit_length() - 1
        return s, ("top", None)

    def init_A(self, z0, D):
        s0, sub = self._choose_in_A_entry(z0, D)
        return s0, ("A", sub)

    def init_B(self, z0, D):
        assert D.bit_count() < self.q1
        k, ci, li = self.vert_to_comp[z0]
        H_mask = self.cc_masks[k]
        C_mask = self.comp_masks[k][ci]
        R_mask = H_mask ^ C_mask
        undam_R = R_mask & ~D
        if undam_R:
            s0 = (undam_R & -undam_R).bit_length() - 1
            return s0, ("B_top", None)
        orig_verts, hu, child = self.comp_info[k][ci]
        assert not hu
        D_local = 0
        for idx_v, ov in enumerate(orig_verts):
            if (D >> ov) & 1:
                D_local |= 1 << idx_v
        s_local, c_state = child.init_B(li, D_local)
        s0 = orig_verts[s_local]
        assert not ((D >> s0) & 1)
        return s0, ("B_child", (k, ci, c_state))

    def step(self, state, z_new, s_old, D_before_damage):
        D_after = D_before_damage | (1 << s_old)
        mode, sub = state
        if mode == "A":
            kind, info = sub
            if kind == "top":
                assert self.vert_to_cc[z_new] != self.vert_to_cc[s_old]
                s_new, new_sub = self._choose_in_A_entry(z_new, D_after)
                return s_new, ("A", new_sub), D_after
            k, ci, c_state = info
            C_mask = self.comp_masks[k][ci]
            if not ((C_mask >> z_new) & 1):
                assert self.vert_to_cc[z_new] != k
                s_new, new_sub = self._choose_in_A_entry(z_new, D_after)
                return s_new, ("A", new_sub), D_after
            orig_verts, _, child = self.comp_info[k][ci]
            li_z = self.vert_to_comp[z_new][2]
            li_s = self.vert_to_comp[s_old][2]
            D_local_before = 0
            for idx_v, ov in enumerate(orig_verts):
                if (D_before_damage >> ov) & 1:
                    D_local_before |= 1 << idx_v
            s_new_local, new_c_state, _ = child.step(c_state, li_z, li_s, D_local_before)
            s_new = orig_verts[s_new_local]
            return s_new, ("A", ("child", (k, ci, new_c_state))), D_after
        if mode == "B_top":
            assert self.vert_to_cc[z_new] != self.vert_to_cc[s_old]
            s_new, new_sub = self._choose_in_A_entry(z_new, D_after)
            return s_new, ("A", new_sub), D_after
        if mode == "B_child":
            k, ci, c_state = sub
            C_mask = self.comp_masks[k][ci]
            if not ((C_mask >> z_new) & 1):
                assert self.vert_to_cc[z_new] != k
                s_new, new_sub = self._choose_in_A_entry(z_new, D_after)
                return s_new, ("A", new_sub), D_after
            orig_verts, _, child = self.comp_info[k][ci]
            li_z = self.vert_to_comp[z_new][2]
            li_s = self.vert_to_comp[s_old][2]
            D_local_before = 0
            for idx_v, ov in enumerate(orig_verts):
                if (D_before_damage >> ov) & 1:
                    D_local_before |= 1 << idx_v
            s_new_local, new_c_state, _ = child.step(c_state, li_z, li_s, D_local_before)
            s_new = orig_verts[s_new_local]
            return s_new, ("B_child", (k, ci, new_c_state)), D_after
        raise ValueError(mode)


def verify_constructive_dfs(adj, check_all_D=False):
    """Verify SurvivorStrategy against ALL legal zombie move trees (no cycles, no capture before target)."""
    n = len(adj)
    strat = SurvivorStrategy(adj)

    def check_game(z0, D0, mode):
        if mode == "A":
            s0, st0 = strat.init_A(z0, D0)
            req = strat.T
        else:
            s0, st0 = strat.init_B(z0, D0)
            req = 2 * strat.q1 - D0.bit_count()
            assert not ((D0 >> s0) & 1)

        memo_ok = set()

        def dfs(z, s, D, st, on_stack):
            if D.bit_count() >= req:
                return
            key = (z, s, D, st)
            if key in memo_ok:
                return
            assert key not in on_stack, f"Cycle detected below target {req}: {key}"
            assert z != s and not ((adj[z] >> s) & 1), f"Captured before reaching target {req}"
            on_stack.add(key)
            common = adj[z] & adj[s]
            assert common != 0
            for zp in range(n):
                if (common >> zp) & 1:
                    s_new, st_new, D_new = strat.step(st, zp, s, D)
                    assert s_new == s or ((adj[s] >> s_new) & 1)
                    assert s_new != zp
                    dfs(zp, s_new, D_new, st_new, on_stack)
            on_stack.remove(key)
            memo_ok.add(key)

        dfs(z0, s0, D0, st0, set())

    for z0 in range(n):
        check_game(z0, 0, "A")
    if check_all_D:
        for D0 in range(1 << n):
            for z0 in range(n):
                check_game(z0, D0, "A")
                if D0.bit_count() < strat.q1:
                    check_game(z0, D0, "B")


def check_lemmas_1_3_4(adj):
    """Verify Lemmas 1, 3, and 4 directly on connected universal-free cograph `adj`."""
    n = len(adj)
    assert is_p4_free(adj) and not has_universal(adj)
    cc = cocomponents(adj)
    assert len(cc) >= 2
    dist = all_pairs_dist(adj)
    for i in range(n):
        for j in range(i + 1, n):
            assert dist[i][j] in (1, 2)
            if (adj[i] >> j) & 1:
                assert dist[i][j] == 1
            else:
                assert dist[i][j] == 2

    cc_id = [0] * n
    for k, (verts, hadj) in enumerate(cc):
        assert len(connected_components(hadj)) >= 2
        assert q_val(hadj) >= 1
        for v in verts:
            cc_id[v] = k

    for k, (verts, hadj) in enumerate(cc):
        qk = q_val(hadj)
        comps = connected_components(hadj)
        for local_comp in comps:
            orig_comp = [verts[u] for u in local_comp]
            R_len = len(verts) - len(orig_comp)
            assert R_len >= 1
            cadj = induced_subgraph(adj, orig_comp)
            if has_universal(cadj):
                assert qk <= R_len
            else:
                c_cc = cocomponents(cadj)
                q1c = min(q_val(sub) for _, sub in c_cc)
                assert len(orig_comp) - 1 - max(m.bit_count() for m in cadj) == q1c
                assert qk <= R_len + q1c
                # Lemma 4: distances inside C and exit vertices outside C
                cdist = all_pairs_dist(cadj)
                cset = set(orig_comp)
                for ia, a in enumerate(orig_comp):
                    for ib, b in enumerate(orig_comp):
                        if a != b and not ((adj[a] >> b) & 1):
                            assert cdist[ia][ib] == 2 and dist[a][b] == 2
                    m = adj[a]
                    for v in range(n):
                        if ((m >> v) & 1) and v not in cset:
                            assert cc_id[v] != k


def run_all_checks():
    total_checks = 0

    # 1. Validate exact minimax solver on known theorems from arXiv:2607.16382
    def path_adj(n):
        adj = [0] * n
        for i in range(n - 1):
            adj[i] |= 1 << (i + 1)
            adj[i + 1] |= 1 << i
        return adj

    def cycle_adj(n):
        adj = path_adj(n)
        adj[0] |= 1 << (n - 1)
        adj[n - 1] |= 1 << 0
        return adj

    def comp_multi_adj(parts):
        return join_graphs([[0] * p for p in parts])

    for n in range(2, 9):
        val, _, _, _ = solve_exact_predamaged(path_adj(n))
        assert val == n // 2 - 1
        total_checks += 1
    for n in range(3, 9):
        val, _, _, _ = solve_exact_predamaged(cycle_adj(n))
        exp = 0 if n == 3 else (2 if n == 4 else n)
        assert val == exp
        total_checks += 1
    for parts in [(2, 2), (2, 3), (3, 3), (2, 2, 2), (2, 3, 3), (3, 4)]:
        val, _, _, _ = solve_exact_predamaged(comp_multi_adj(parts))
        s = sorted(parts)
        assert val == s[0] + s[1] - 2
        total_checks += 1
    print(f"[1/6] Known families (paths, cycles, complete multipartite): {total_checks} checks OK")

    # 2. Universal-free cographs n <= 10: Lemmas 1, 3, 4 + exact minimax (n<=9) + constructive DFS (n<=10)
    conn, _, cnu = generate_cographs(10)
    cograph_checks = 0
    for n in range(2, 8):
        for g in conn[n]:
            val, _, _, _ = solve_exact_predamaged(g)
            assert (val == 0) == has_universal(g)
            cograph_checks += 1

    for n in range(4, 11):
        for cocomps, g in cnu[n]:
            check_lemmas_1_3_4(g)
            qs = sorted(q_val(h) for h in cocomps)
            ub = qs[0] + qs[1]
            if n <= 9:
                val, F_by_mask, pair_idx, _ = solve_exact_predamaged(g)
                assert val == ub
                if n <= 7:
                    # Exhaustively verify Theorem A (all M) and Theorem B (|M| < q1) on exact minimax table
                    q1 = qs[0]
                    for M in range(1 << n):
                        Fm = F_by_mask[M]
                        for z0 in range(n):
                            best_any = max((Fm[pair_idx[z0][s0]] for s0 in range(n) if pair_idx[z0][s0] >= 0), default=0)
                            assert best_any >= ub
                            if M.bit_count() < q1:
                                best_undam = max(
                                    (Fm[pair_idx[z0][s0]] for s0 in range(n) if not ((M >> s0) & 1) and pair_idx[z0][s0] >= 0),
                                    default=0,
                                )
                                assert best_undam >= 2 * q1 - M.bit_count()
            verify_constructive_dfs(g, check_all_D=(n <= 7))
            cograph_checks += 1
    total_checks += cograph_checks
    print(f"[2/6] Exhaustive cographs (n<=9 exact minimax, n<=7 all 2^n D, n<=10 constructive DFS): {cograph_checks} checks OK")

    # 3. Verify Theorem A & B on exact tables for all 81 n = 8 cographs (all 256 subsets D each)
    n8_checks = 0
    for cocomps, g in cnu[8]:
        qs = sorted(q_val(h) for h in cocomps)
        q1, ub = qs[0], qs[0] + qs[1]
        _, F_by_mask, pair_idx, _ = solve_exact_predamaged(g)
        for M in range(1 << 8):
            Fm = F_by_mask[M]
            for z0 in range(8):
                best_any = max(Fm[pair_idx[z0][s0]] for s0 in range(8) if pair_idx[z0][s0] >= 0)
                assert best_any >= ub
                if M.bit_count() < q1:
                    best_undam = max(
                        Fm[pair_idx[z0][s0]] for s0 in range(8) if not ((M >> s0) & 1) and pair_idx[z0][s0] >= 0
                    )
                    assert best_undam >= 2 * q1 - M.bit_count()
        n8_checks += 1
    total_checks += n8_checks
    print(f"[3/6] Exhaustive Theorem A & B exact tables on all {n8_checks} n=8 cographs (256 subsets each): OK")

    # 4. Gadget / deep-cotree tests up to n = 14
    K1 = [0]
    K2bar = [0, 0]
    K3bar = [0, 0, 0]
    K4bar = [0, 0, 0, 0]
    C4 = join_graphs([K2bar, K2bar])
    K1_C4 = disjoint_union([K1, C4])
    C8 = join_graphs([K3bar, K1_C4])
    H9 = disjoint_union([C8, K1])
    H10 = disjoint_union([C8, K2bar])
    gadgets = [
        [H9, K2bar],
        [H9, K3bar],
        [H9, K4bar],
        [H9, K1_C4],
        [H10, K3bar],
        [H10, K4bar],
    ]
    for cocomps in gadgets:
        g = join_graphs(cocomps)
        check_lemmas_1_3_4(g)
        qs = sorted(q_val(h) for h in cocomps)
        ub = qs[0] + qs[1]
        val, _, _, _ = solve_exact_predamaged(g, cap=ub)
        assert val == ub
        verify_constructive_dfs(g, check_all_D=False)
        total_checks += 1
    print(f"[4/6] Deep-cotree gadget stress tests (n=11..14): {len(gadgets)} graphs OK")

    # 5. Negative controls
    p4 = [2, 5, 10, 4]
    assert not is_p4_free(p4)
    g_p4_p4 = join_graphs([p4, p4])
    assert not is_p4_free(g_p4_p4) and not has_universal(g_p4_p4)
    cc1 = cocomponents(g_p4_p4)
    qs1 = sorted(q_val(h) for _, h in cc1)
    val1, _, _, _ = solve_exact_predamaged(g_p4_p4)
    assert qs1 == [1, 1] and val1 == 1 < 2  # Strictly below q1 + q2

    p4_k1 = [2, 5, 10, 4, 0]
    g_p4k1 = join_graphs([p4_k1, p4_k1])
    cc2 = cocomponents(g_p4k1)
    qs2 = sorted(q_val(h) for _, h in cc2)
    val2, _, _, _ = solve_exact_predamaged(g_p4k1)
    assert qs2 == [2, 2] and val2 == 3 < 4  # Strictly below q1 + q2

    # Undamaged-s0 necessity control on C8: M = {K1 in K1 u C4} gives undamaged best = 3 < 4 = q1+q2, == 2*q1 - |M|
    _, F_c8, pidx_c8, _ = solve_exact_predamaged(C8)
    # In C8 = K3bar (0,1,2) + (K1 (3) u C4 (4,5,6,7)): M = 1<<3, z0 = 4
    M_k1 = 1 << 3
    best_undam_c8 = max(F_c8[M_k1][pidx_c8[4][s0]] for s0 in range(8) if not ((M_k1 >> s0) & 1) and pidx_c8[4][s0] >= 0)
    best_any_c8 = max(F_c8[M_k1][pidx_c8[4][s0]] for s0 in range(8) if pidx_c8[4][s0] >= 0)
    assert best_undam_c8 == 3 and best_any_c8 == 4
    total_checks += 3
    print("[5/6] Negative controls (P4+P4, (P4 u K1)+(P4 u K1), C8 undamaged-s0 tightness): OK")

    print(f"[6/6] ALL CHECKS PASSED ({total_checks} exact verification units, zero floating-point arithmetic).")


if __name__ == "__main__":
    run_all_checks()
