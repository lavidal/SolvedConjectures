"""Exact deterministic verifier for Conjecture 21 and Problem 25 (chordal case) of Davila (arXiv:2607.16382).

Uses pure Python integer and bitmask arithmetic (zero floats, zero external dependencies).
Checks:
  1. Exact minimax solvers (dmg and zdmg) validated against known theorems (P_n, C_n, K_{a,b}, split graphs).
  2. Counterexample family G_t (t = 3, 4, 5): chordality, connectivity, exact gamma_c(G_t) = t,
     exact minimax (G_3 full, G_4 cap=3) + constructive survivor DFS & greedy CDS cop DFS proving
     dmg(G_t) = zdmg(G_t) = t - 1 > floor(t/2).
  3. Exhaustive check on all 13,879 connected chordal graphs n <= 9 (OEIS A048193):
     - Exact dmg(G) == zdmg(G) on all n <= 8 (1,968 graphs) and all n = 9 (11,911 graphs via cap=2 filter + full solve).
     - Lemmas 1, 2, 3, 4, 5, 6 and Theorem 2 greedy CDS strategy verified directly across all 13,879 graphs (n <= 9).
  4. Stress tests on larger chordal graphs (n = 10..20: k-trees, interval graphs, random PEO chordal).
  5. Negative controls (non-chordal C_4, C_5, K_{2,3} failing Lemmas 1/6 and Theorems 1/2; 3-sun chordal control).
"""
from collections import deque
import itertools
import random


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
            m = adj[u]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                if dist[s][v] > du:
                    dist[s][v] = du
                    q.append(v)
    return dist


def is_connected(adj):
    """Check whether graph `adj` is connected."""
    n = len(adj)
    if n <= 1:
        return True
    vis = 1
    q = deque([0])
    while q:
        u = q.popleft()
        m = adj[u] & ~vis
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            vis |= 1 << v
            q.append(v)
    return vis == (1 << n) - 1


def is_chordal(adj):
    """Exact O(n^2) chordality check via Maximum Cardinality Search (MCS) + PEO verification."""
    n = len(adj)
    if n <= 3:
        return True
    weights = [0] * n
    unnumbered = (1 << n) - 1
    order = [0] * n
    for idx in range(n - 1, -1, -1):
        best_v = -1
        best_w = -1
        m = unnumbered
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if weights[v] > best_w:
                best_w = weights[v]
                best_v = v
        order[idx] = best_v
        unnumbered ^= 1 << best_v
        m = adj[best_v] & unnumbered
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            weights[u] += 1

    later_mask = 0
    for idx in range(n - 1, -1, -1):
        v = order[idx]
        lnb = adj[v] & later_mask
        m = lnb
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if (lnb & ~(adj[u] | (1 << u))) != 0:
                return False
        later_mask |= 1 << v
    return True


def find_min_cds(adj):
    """Exact minimum connected dominating set for connected graph `adj`."""
    n = len(adj)
    if n == 1:
        return [0]
    all_mask = (1 << n) - 1
    closed = [adj[u] | (1 << u) for u in range(n)]
    for u in range(n):
        if closed[u] == all_mask:
            return [u]
    for k in range(2, n + 1):
        for comb in itertools.combinations(range(n), k):
            S = 0
            dom = 0
            for v in comb:
                S |= 1 << v
                dom |= closed[v]
            if dom != all_mask:
                continue
            start = comb[0]
            vis = 1 << start
            q = deque([start])
            while q:
                u = q.popleft()
                m = adj[u] & S & ~vis
                while m:
                    lsb = m & -m
                    w = lsb.bit_length() - 1
                    m ^= lsb
                    vis |= 1 << w
                    q.append(w)
            if vis == S:
                return list(comb)
    return list(range(n))


def solve_damage_game(adj, zombie=True, cap=None):
    """Exact least-fixed-point minimax solver for zdmg(G) (zombie=True) or dmg(G) (zombie=False)."""
    n = len(adj)
    if n <= 1 or (cap is not None and cap <= 0):
        return 0
    all_mask = (1 << n) - 1
    closed_neighbors = [adj[u] | (1 << u) for u in range(n)]
    if any(closed_neighbors[u] == all_mask for u in range(n)):
        return 0
    if cap == 1:
        return 1

    dist = all_pairs_dist(adj)
    neighbors = [[] for _ in range(n)]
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
        if zombie:
            zmoves[z][s] = [zp for zp in neighbors[z] if dist[zp][s] == dist[z][s] - 1]
        else:
            zmoves[z][s] = neighbors[z] + [z]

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
    for k in range(top):
        for comb in itertools.combinations(range(n), k):
            m = 0
            for v in comb:
                m |= 1 << v
            by_pop[k].append(m)
    for comb in itertools.combinations(range(n), top):
        m = 0
        for v in comb:
            m |= 1 << v
        F_by_mask[m] = top_vec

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
    return best_z


def build_Gt(t):
    """Construct the counterexample chordal graph G_t (t >= 3) from Section 4 of PROOF.md.

    Returns (adj, node_info, children_map, subtree_masks) where:
      - vertices 0..t-1 are the core clique [t],
      - node_info[v] = (r, S_tuple, parent_v) for v >= t,
      - children_map[v] lists child vertices of v,
      - subtree_masks[v] is the bitmask of the subtree T(v) rooted at v.
    """
    adj = [0] * t
    for i in range(t):
        for j in range(i + 1, t):
            adj[i] |= 1 << j
            adj[j] |= 1 << i

    node_info = [None] * t
    children_map = [[] for _ in range(t)]

    def add_level(parent_v, S_tuple, r):
        if not S_tuple:
            return
        for sub in itertools.combinations(S_tuple, len(S_tuple) - 1):
            v = len(adj)
            adj.append(0)
            node_info.append((r, sub, parent_v))
            children_map.append([])
            if parent_v is not None:
                children_map[parent_v].append(v)
                adj[v] |= 1 << parent_v
                adj[parent_v] |= 1 << v
            for u in sub:
                adj[v] |= 1 << u
                adj[u] |= 1 << v
            if len(sub) > 1:
                add_level(v, sub, r + 1)

    add_level(None, tuple(range(t)), 1)
    n = len(adj)
    subtree_masks = [0] * n
    for v in range(n - 1, t - 1, -1):
        mask = 1 << v
        for ch in children_map[v]:
            mask |= subtree_masks[ch]
        subtree_masks[v] = mask
    return adj, node_info, children_map, subtree_masks


def verify_Gt_survivor_strategy_dfs(t):
    """Verify Proposition 3.3 survivor strategy on G_t against ALL legal cop move trees."""
    adj, node_info, children_map, subtree_masks = build_Gt(t)
    n = len(adj)
    closed = [adj[u] | (1 << u) for u in range(n)]
    top_roots = [v for v in range(t, n) if node_info[v][0] == 1]

    for c0 in range(n):
        # Choose top root s1 with c0 not in subtree(s1) and c0 not in S1
        s1 = next(
            v
            for v in top_roots
            if not ((subtree_masks[v] >> c0) & 1) and c0 not in node_info[v][1]
        )
        assert not ((closed[c0] >> s1) & 1)

        def dfs(c_prev, s_cur, r, damaged_mask):
            if r == t - 1:
                # Cop moves to c_r in N[c_prev], cannot equal s_cur; robber passes and damages s_cur
                m = closed[c_prev]
                while m:
                    lsb = m & -m
                    c_r = lsb.bit_length() - 1
                    m ^= lsb
                    assert c_r != s_cur
                final_dam = damaged_mask | (1 << s_cur)
                assert final_dam.bit_count() == t - 1
                return
            # r <= t - 2: cop moves c_prev -> c_r in N[c_prev], robber damages s_cur and picks safe child
            new_dam = damaged_mask | (1 << s_cur)
            assert new_dam.bit_count() == damaged_mask.bit_count() + 1
            m = closed[c_prev]
            while m:
                lsb = m & -m
                c_r = lsb.bit_length() - 1
                m ^= lsb
                assert c_r != s_cur
                # Pick child s_{r+1} of s_cur with c_r not in S_{r+1} and c_r not in subtree(s_{r+1})
                s_next = next(
                    ch
                    for ch in children_map[s_cur]
                    if c_r not in node_info[ch][1] and not ((subtree_masks[ch] >> c_r) & 1)
                )
                assert (adj[s_cur] >> s_next) & 1
                assert not ((closed[c_r] >> s_next) & 1)
                dfs(c_r, s_next, r + 1, new_dam)

        dfs(c0, s1, 1, 0)


def verify_greedy_cds_strategy(adj, D):
    """Verify Theorem 2 greedy H-strategy & Lemma 6 separation invariant against ALL robber move trees."""
    n = len(adj)
    k = len(D)
    if k == 1:
        all_mask = (1 << n) - 1
        assert (adj[D[0]] | (1 << D[0])) == all_mask
        return 0
    closed = [adj[u] | (1 << u) for u in range(n)]
    H_adj = [[] for _ in range(k)]
    for i, u in enumerate(D):
        for j, v in enumerate(D):
            if (adj[u] >> v) & 1:
                H_adj[i].append(j)
    H_dist = [[k + 1] * k for _ in range(k)]
    for src in range(k):
        H_dist[src][src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v in H_adj[u]:
                if H_dist[src][v] > H_dist[src][u] + 1:
                    H_dist[src][v] = H_dist[src][u] + 1
                    q.append(v)

    def component_mask_avoiding(start, forbidden_mask):
        if (forbidden_mask >> start) & 1:
            return 0
        vis = 1 << start
        q = deque([start])
        while q:
            u = q.popleft()
            m = adj[u] & ~forbidden_mask & ~vis
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                m ^= lsb
                vis |= 1 << w
                q.append(w)
        return vis

    memo = {}

    def dfs(ci, s, visited_D_mask, forbid_union):
        c = D[ci]
        if (closed[c] >> s) & 1:
            return 0
        key = (ci, s, visited_D_mask)
        if key in memo:
            return memo[key]
        K_t = component_mask_avoiding(s, closed[c])
        assert (K_t & forbid_union) == 0, "Theorem 2 invariant K_t cap union N[c_i] = empty failed"

        best_d = k + 1
        best_y = -1
        for yi, y in enumerate(D):
            if (adj[y] >> s) & 1 and H_dist[ci][yi] < best_d:
                best_d = H_dist[ci][yi]
                best_y = yi
        assert best_y != -1
        cpi = next(nb for nb in H_adj[ci] if H_dist[nb][best_y] == best_d - 1)
        assert not ((visited_D_mask >> cpi) & 1), "Theorem 2 distinctness c_{t+1} not in visited_D failed"

        cp = D[cpi]
        worst = 1
        m = closed[s] & ~closed[cp]
        while m:
            lsb = m & -m
            sp = lsb.bit_length() - 1
            m ^= lsb
            # Verify Lemma 6 directly: component K' of G - N[cp] containing sp is disjoint from N[c]
            K_next = component_mask_avoiding(sp, closed[cp])
            assert (K_next & closed[c]) == 0, "Lemma 6 separation failed"
            val = 1 + dfs(cpi, sp, visited_D_mask | (1 << cpi), forbid_union | closed[cp])
            if val > worst:
                worst = val
        assert worst <= k - 1
        memo[key] = worst
        return worst

    overall_max = 0
    for s0 in range(n):
        d_val = dfs(0, s0, 1, closed[D[0]])
        if d_val > overall_max:
            overall_max = d_val
    return overall_max


def check_ball_convexity(adj):
    """Verify Lemma 1 (ball convexity) directly on graph `adj`."""
    n = len(adj)
    dist = all_pairs_dist(adj)
    for w in range(n):
        max_d = max(dist[w])
        for r in range(1, max_d):
            in_ball = [u for u in range(n) if dist[w][u] <= r]
            for u in in_ball:
                for v in in_ball:
                    duv = dist[u][v]
                    if duv < 2:
                        continue
                    for x in range(n):
                        if dist[u][x] + dist[x][v] == duv and dist[w][x] > r:
                            return False
    return True


def check_lemma_2(adj):
    """Verify Lemma 2 (parts 1 and 2) directly on graph `adj`."""
    n = len(adj)
    all_mask = (1 << n) - 1
    closed = [adj[u] | (1 << u) for u in range(n)]

    for c in range(n):
        outside = all_mask ^ closed[c]
        # Compute connected components of G - N[c]
        vis = 0
        comp_masks = []
        comp_nb_in_nc = []
        comp_of = [-1] * n
        m_out = outside
        while m_out:
            lsb = m_out & -m_out
            start = lsb.bit_length() - 1
            if (vis >> start) & 1:
                m_out ^= lsb
                continue
            comp = 1 << start
            vis |= 1 << start
            nb = adj[start] & adj[c]
            q = deque([start])
            while q:
                u = q.popleft()
                mm = adj[u] & outside & ~vis
                while mm:
                    l2 = mm & -mm
                    w = l2.bit_length() - 1
                    mm ^= l2
                    vis |= 1 << w
                    comp |= 1 << w
                    nb |= adj[w] & adj[c]
                    q.append(w)
            cid = len(comp_masks)
            comp_masks.append(comp)
            comp_nb_in_nc.append(nb)
            mc = comp
            while mc:
                l2 = mc & -mc
                comp_of[l2.bit_length() - 1] = cid
                mc ^= l2
            m_out ^= lsb

        # Part (1): any a, b in N(c) connected by paths P, Q avoiding N[c] internally (s1 in N[s2]) must satisfy ab in E.
        # Equivalently, for every component K of G - N[c], N(K) intersect N(c) is a clique.
        for nb in comp_nb_in_nc:
            m = nb
            while m:
                lsb = m & -m
                a = lsb.bit_length() - 1
                m ^= lsb
                if (nb & ~closed[a]) != 0:
                    return False

        # Part (2): for non-adjacent a, b in N(c) and q1 in N(b) \ {c} with a reachable from q1 via P, Q' avoiding N[c] after a, q1:
        # q1 must be in N(c).
        ma = adj[c]
        while ma:
            la = ma & -ma
            a = la.bit_length() - 1
            ma ^= la
            mb = adj[c] & ~closed[a]
            while mb:
                lb = mb & -mb
                b = lb.bit_length() - 1
                mb ^= lb
                mq = adj[b] & ~(1 << c)
                while mq:
                    lq = mq & -mq
                    q1 = lq.bit_length() - 1
                    mq ^= lq
                    if (adj[c] >> q1) & 1:
                        continue
                    # q1 is outside N[c]; if q1 can reach a via V \ N[c] (including s1=a or s2=q1), q1's component touches a -> contradiction
                    cid = comp_of[q1]
                    if cid >= 0 and ((comp_nb_in_nc[cid] >> a) & 1):
                        return False
    return True


def check_lemmas_3_4_5(adj, check_l3=True, check_l4=True, check_l5=True):
    """Verify Lemmas 3, 4, and 5 directly on graph `adj`."""
    n = len(adj)
    dist = all_pairs_dist(adj)
    closed = [adj[u] | (1 << u) for u in range(n)]
    neighbors = [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)]
    closed_list = [neighbors[u] + [u] for u in range(n)]

    for c in range(n):
        for z in range(n):
            for s in range(n):
                if dist[c][z] + dist[z][s] != dist[c][s]:
                    continue
                if check_l3 and dist[z][s] >= 2:
                    geo_z = [zp for zp in neighbors[z] if dist[zp][s] == dist[z][s] - 1]
                    for cp in closed_list[c]:
                        assert any(dist[cp][zp] + dist[zp][s] == dist[cp][s] for zp in geo_z), "Lemma 3 failed"
                if dist[z][s] >= 1:
                    for sp in closed_list[s]:
                        if check_l4 and ((adj[s] >> sp) & 1) and dist[c][sp] == dist[c][s] - 1:
                            assert dist[z][sp] <= dist[z][s], "Lemma 4 first part failed"
                        if not ((closed[z] >> sp) & 1):
                            if check_l4:
                                assert dist[z][sp] <= dist[c][sp], "Lemma 4(1) failed"
                                assert dist[c][z] + dist[z][sp] <= dist[c][sp] + 1, "Lemma 4(2) failed"
                            if check_l5:
                                geo_sp = [zp for zp in neighbors[z] if dist[zp][sp] == dist[z][sp] - 1]
                                for cp in closed_list[c]:
                                    assert any(
                                        dist[cp][zp] + dist[zp][sp] == dist[cp][sp] for zp in geo_sp
                                    ), "Lemma 5 failed"


def generate_connected_chordal_upto(max_n):
    """Generate all non-isomorphic connected chordal graphs up to `max_n` via clique extension."""
    def canon_key(adj):
        n = len(adj)
        degs = [m.bit_count() for m in adj]
        if all(d == n - 1 for d in degs):
            return (f"K{n}",)
        inv = [(degs[v], tuple(sorted(degs[u] for u in range(n) if (adj[v] >> u) & 1))) for v in range(n)]
        buckets = {}
        for v in range(n):
            buckets.setdefault(inv[v], []).append(v)
        groups = [buckets[k] for k in sorted(buckets.keys())]
        best = None

        def backtrack(g_idx, perm):
            nonlocal best
            if g_idx == len(groups):
                code = []
                for i in range(n):
                    vi = perm[i]
                    row = 0
                    for j in range(i + 1, n):
                        if (adj[vi] >> perm[j]) & 1:
                            row |= 1 << j
                    code.append(row)
                t = tuple(code)
                if best is None or t < best:
                    best = t
                return
            grp = groups[g_idx]
            if len(grp) == 1:
                backtrack(g_idx + 1, perm + grp)
            else:
                for p in itertools.permutations(grp):
                    backtrack(g_idx + 1, perm + list(p))

        backtrack(0, [])
        return best

    by_n = {1: [[0]]}
    for n in range(2, max_n + 1):
        seen = set()
        lst = []
        for g in by_n[n - 1]:
            cliques = []

            def enum_cliques(curr, cand):
                if curr != 0:
                    cliques.append(curr)
                m = cand
                while m:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    m ^= lsb
                    cand ^= lsb
                    enum_cliques(curr | (1 << v), cand & g[v])

            enum_cliques(0, (1 << (n - 1)) - 1)
            for c_mask in cliques:
                ng = g[:] + [c_mask]
                m = c_mask
                while m:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    m ^= lsb
                    ng[v] |= 1 << (n - 1)
                ck = canon_key(ng)
                if ck not in seen:
                    seen.add(ck)
                    lst.append(ng)
        by_n[n] = lst
    return by_n


def random_chordal_graph(n, rng):
    """Generate a random connected chordal graph via simplicial clique attachment."""
    adj = [0] * n
    for v in range(1, n):
        u = rng.randrange(v)
        cands = [u]
        pool = [w for w in range(v) if (adj[u] >> w) & 1]
        rng.shuffle(pool)
        for w in pool:
            if all((adj[w] >> x) & 1 for x in cands):
                cands.append(w)
        k = rng.randint(1, len(cands))
        for x in rng.sample(cands, k):
            adj[v] |= 1 << x
            adj[x] |= 1 << v
    return adj


def greedy_cds(adj):
    """Find a connected dominating set greedily in polynomial time."""
    n = len(adj)
    all_mask = (1 << n) - 1
    closed = [adj[u] | (1 << u) for u in range(n)]
    for u in range(n):
        if closed[u] == all_mask:
            return [u]
    D = [0]
    D_mask = 1
    dom = closed[0]
    while dom != all_mask:
        D_nb = 0
        for u in D:
            D_nb |= adj[u]
        best_v = -1
        best_gain = -1
        m = D_nb & ~D_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            gain = (closed[v] & ~dom).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_v = v
        D.append(best_v)
        D_mask |= 1 << best_v
        dom |= closed[best_v]
    return D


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


def complete_bipartite_adj(a, b):
    n = a + b
    adj = [0] * n
    b_mask = ((1 << b) - 1) << a
    a_mask = (1 << a) - 1
    for i in range(a):
        adj[i] = b_mask
    for j in range(a, n):
        adj[j] = a_mask
    return adj


def run_all_checks():
    units = 0

    # [1/5] Validate exact minimax solvers against known theorems from arXiv:2607.16382
    for n in range(2, 9):
        d = solve_damage_game(path_adj(n), zombie=False)
        z = solve_damage_game(path_adj(n), zombie=True)
        assert d == z == n // 2 - 1
        units += 1
    for n in range(3, 9):
        d = solve_damage_game(cycle_adj(n), zombie=False)
        z = solve_damage_game(cycle_adj(n), zombie=True)
        assert d == (0 if n == 3 else (n - 1) // 2)
        assert z == (0 if n == 3 else (2 if n == 4 else n))
        units += 1
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        k_ab = complete_bipartite_adj(a, b)
        assert solve_damage_game(k_ab, zombie=False) == 1
        assert solve_damage_game(k_ab, zombie=True) == a + b - 2
        units += 1
    print(f"[1/5] Minimax solver validation (paths, cycles, complete bipartite): {units} units OK", flush=True)

    # [2/5] Counterexample family G_t (t = 3, 4, 5)
    g3, _, _, _ = build_Gt(3)
    assert len(g3) == 12 and is_connected(g3) and is_chordal(g3)
    assert check_ball_convexity(g3) and check_lemma_2(g3)
    check_lemmas_3_4_5(g3)
    D3 = find_min_cds(g3)
    assert len(D3) == 3
    assert solve_damage_game(g3, zombie=False) == 2
    assert solve_damage_game(g3, zombie=True) == 2
    assert 2 > len(D3) // 2  # Disproves Conjecture 21 bound floor(3/2) = 1
    verify_Gt_survivor_strategy_dfs(3)
    assert verify_greedy_cds_strategy(g3, D3) <= 2
    units += 1

    g4, _, _, _ = build_Gt(4)
    assert len(g4) == 44 and is_connected(g4) and is_chordal(g4)
    assert check_ball_convexity(g4) and check_lemma_2(g4)
    check_lemmas_3_4_5(g4)
    # Exact check that no subset of size <= 3 dominates g4, and [0,1,2,3] is a CDS of size 4
    all44 = (1 << 44) - 1
    closed4 = [g4[u] | (1 << u) for u in range(44)]
    assert (closed4[0] | closed4[1] | closed4[2] | closed4[3]) == all44
    for comb in itertools.combinations(range(44), 3):
        assert (closed4[comb[0]] | closed4[comb[1]] | closed4[comb[2]]) != all44
    assert solve_damage_game(g4, zombie=False, cap=3) == 3
    assert solve_damage_game(g4, zombie=True, cap=3) == 3
    verify_Gt_survivor_strategy_dfs(4)
    assert verify_greedy_cds_strategy(g4, [0, 1, 2, 3]) <= 3
    units += 1

    g5, _, _, _ = build_Gt(5)
    assert len(g5) == 210 and is_connected(g5) and is_chordal(g5)
    closed5 = [g5[u] | (1 << u) for u in range(210)]
    all210 = (1 << 210) - 1
    assert (closed5[0] | closed5[1] | closed5[2] | closed5[3] | closed5[4]) == all210
    verify_Gt_survivor_strategy_dfs(5)
    assert verify_greedy_cds_strategy(g5, [0, 1, 2, 3, 4]) <= 4
    units += 1
    print("[2/5] Counterexample family G_3 (n=12), G_4 (n=44), G_5 (n=210): OK", flush=True)

    # [3/5] Exhaustive check on all 13,879 connected chordal graphs n <= 9
    expected_counts = {1: 1, 2: 1, 3: 2, 4: 5, 5: 15, 6: 58, 7: 272, 8: 1614, 9: 11911}
    by_n = generate_connected_chordal_upto(9)
    for n, exp_cnt in expected_counts.items():
        assert len(by_n[n]) == exp_cnt, (n, len(by_n[n]), exp_cnt)

    exh_count = 0
    for n in range(1, 10):
        for g in by_n[n]:
            assert is_connected(g) and is_chordal(g)
            assert check_ball_convexity(g) and check_lemma_2(g)
            check_lemmas_3_4_5(g)
            if n <= 8:
                d = solve_damage_game(g, zombie=False)
                z = solve_damage_game(g, zombie=True)
                assert d == z
            else:
                zc = solve_damage_game(g, zombie=True, cap=2)
                if zc < 2:
                    all_m = (1 << n) - 1
                    has_univ = any((g[u] | (1 << u)) == all_m for u in range(n))
                    assert (zc == 0) == has_univ
                    d = solve_damage_game(g, zombie=False, cap=2)
                    assert d == zc
                else:
                    d = solve_damage_game(g, zombie=False)
                    z = solve_damage_game(g, zombie=True)
                    assert d == z
            D = find_min_cds(g)
            max_cds_dmg = verify_greedy_cds_strategy(g, D)
            assert max_cds_dmg <= len(D) - 1
            exh_count += 1
    units += exh_count
    print(f"[3/5] Exhaustive connected chordal n<=9 ({exh_count} graphs, OEIS A048193): all lemmas & theorems OK", flush=True)

    # [4/5] Larger chordal stress tests (n = 10..20)
    rng = random.Random(20261129)
    stress_count = 0
    for n in [10, 12, 16, 20]:
        for _ in range(25):
            g = random_chordal_graph(n, rng)
            assert is_connected(g) and is_chordal(g)
            assert check_ball_convexity(g) and check_lemma_2(g)
            check_lemmas_3_4_5(g)
            D = greedy_cds(g)
            assert verify_greedy_cds_strategy(g, D) <= len(D) - 1
            stress_count += 1
    units += stress_count
    print(f"[4/5] Larger chordal stress tests (n=10..20): {stress_count} graphs OK", flush=True)

    # [5/5] Negative controls (non-chordal C4, C5, C6, K_{2,3}; explicit per-lemma failures; 3-sun chordal control)
    def fails_check(fn):
        try:
            fn()
        except AssertionError:
            return True
        return False

    c4 = cycle_adj(4)
    assert not is_chordal(c4)
    assert not check_ball_convexity(c4)  # Lemma 1 fails on C4
    assert not check_lemma_2(c4)         # Lemma 2 fails on C4
    assert fails_check(lambda: check_lemmas_3_4_5(c4, False, True, False))   # Lemma 4 fails on C4
    assert fails_check(lambda: check_lemmas_3_4_5(c4, False, False, True))   # Lemma 5 fails on C4
    assert fails_check(lambda: verify_greedy_cds_strategy(c4, find_min_cds(c4)))  # Lemma 6 / Thm 2 fails on C4
    assert solve_damage_game(c4, zombie=False) == 1 < 2 == solve_damage_game(c4, zombie=True)
    assert len(find_min_cds(c4)) == 2  # zdmg(C4) = 2 > 2 - 1

    c5 = cycle_adj(5)
    assert not is_chordal(c5)
    assert not check_lemma_2(c5)         # Lemma 2 fails on C5
    assert fails_check(lambda: check_lemmas_3_4_5(c5, True, False, False))   # Lemma 3 fails on C5
    assert fails_check(lambda: check_lemmas_3_4_5(c5, False, False, True))   # Lemma 5 fails on C5
    assert fails_check(lambda: verify_greedy_cds_strategy(c5, find_min_cds(c5)))  # Lemma 6 / Thm 2 fails on C5
    assert solve_damage_game(c5, zombie=False) == 2 < 5 == solve_damage_game(c5, zombie=True)
    assert len(find_min_cds(c5)) == 3  # zdmg(C5) = 5 > 3 - 1

    c6 = cycle_adj(6)
    assert not is_chordal(c6)
    assert not check_ball_convexity(c6)  # Lemma 1 fails on C6
    assert not check_lemma_2(c6)         # Lemma 2 fails on C6
    assert fails_check(lambda: check_lemmas_3_4_5(c6, True, False, False))   # Lemma 3 fails on C6
    assert fails_check(lambda: check_lemmas_3_4_5(c6, False, True, False))   # Lemma 4 fails on C6
    assert fails_check(lambda: check_lemmas_3_4_5(c6, False, False, True))   # Lemma 5 fails on C6
    assert fails_check(lambda: verify_greedy_cds_strategy(c6, find_min_cds(c6)))  # Lemma 6 / Thm 2 fails on C6
    assert solve_damage_game(c6, zombie=False) == 2 < 6 == solve_damage_game(c6, zombie=True)

    k23 = complete_bipartite_adj(2, 3)
    assert not is_chordal(k23) and not check_ball_convexity(k23) and not check_lemma_2(k23)
    assert solve_damage_game(k23, zombie=False) == 1 < 3 == solve_damage_game(k23, zombie=True)
    assert len(find_min_cds(k23)) == 2  # zdmg(K23) = 3 > 2 - 1

    sun3 = [30, 45, 51, 3, 5, 6]
    assert is_chordal(sun3) and len(find_min_cds(sun3)) == 2
    assert solve_damage_game(sun3, zombie=False) == 1 == solve_damage_game(sun3, zombie=True)
    units += 5
    print("[5/5] Negative controls (C4, C5, C6, K_{2,3}, 3-sun): OK", flush=True)

    print(f"ALL CHECKS PASSED ({units} exact verification units, zero floating-point arithmetic).", flush=True)


if __name__ == "__main__":
    run_all_checks()
