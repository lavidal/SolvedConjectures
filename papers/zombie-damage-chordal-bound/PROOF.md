# Equality of Cop and Zombie Damage Numbers and Sharp Connected-Domination Bounds on Chordal Graphs (`arXiv:2607.16382` Conjecture 21 & Problem 25)

**Targets:** Conjecture 21 and Problem 25 (chordal equality question) of Randy Davila, *The Zombie Damage Number of a Graph*, [`arXiv:2607.16382v1`](https://arxiv.org/abs/2607.16382) (July 2026).

> **Conjecture 21:** If $G$ is chordal (finite, simple, and connected), then
> $$\operatorname{dmg}(G) = \operatorname{zdmg}(G) \le \left\lfloor \frac{\gamma_c(G)}{2} \right\rfloor.$$
> Moreover, this bound is sharp.
>
> **Problem 25:** Characterize the connected graphs $G$ for which $\operatorname{zdmg}(G) = \operatorname{dmg}(G)$. In particular, determine whether every chordal graph satisfies this equality.

**Summary of Resolution:**
1. **Theorem 1 (Equality for All Chordal Graphs — Problem 25 & First Claim of Conjecture 21):** For every finite simple connected chordal graph $G$,
   $$\operatorname{dmg}(G) = \operatorname{zdmg}(G).$$
2. **Theorem 2 (Sharp Connected-Domination Upper Bound):** For every finite simple connected chordal graph $G$,
   $$\operatorname{dmg}(G) = \operatorname{zdmg}(G) \le \gamma_c(G) - 1.$$
3. **Theorem 3 (Disproof of Conjecture 21's $\lfloor \gamma_c(G)/2 \rfloor$ Bound & Sharpness of Theorem 2):** The upper bound $\operatorname{zdmg}(G) \le \lfloor \gamma_c(G)/2 \rfloor$ is **false** for connected chordal graphs. Specifically, there exists a 12-vertex connected chordal graph $G_3$ with $\gamma_c(G_3) = 3$ and $\operatorname{dmg}(G_3) = \operatorname{zdmg}(G_3) = 2 > 1 = \lfloor 3/2 \rfloor$, and more generally an infinite family $\{G_t\}_{t \ge 3}$ of finite simple connected chordal graphs satisfying
   $$\gamma_c(G_t) = t \qquad \text{and} \qquad \operatorname{dmg}(G_t) = \operatorname{zdmg}(G_t) = t - 1.$$
   In particular, $\operatorname{zdmg}(G_t) - \lfloor \gamma_c(G_t)/2 \rfloor = \lceil t/2 \rceil - 1 \to \infty$, $\operatorname{zdmg}(G_t)/\gamma_c(G_t) = (t-1)/t \to 1$, and Theorem 2 is sharp for every integer $\gamma_c(G) \ge 1$ ($K_1$ for $t=1$, $P_4$ for $t=2$, and $G_t$ for $t \ge 3$).

---

## 1. Preliminaries and Exact Game Rules

All graphs $G = (V(G), E(G))$ are finite, simple, and connected unless explicitly stated otherwise. For $u \in V(G)$, $N_G(u)$ denotes the open neighborhood of $u$ and $N_G[u] := N_G(u) \cup \{u\}$ its closed neighborhood (we drop the subscript $G$ when clear). For $u, v \in V(G)$, $d_G(u, v)$ (or $d(u, v)$) denotes the shortest-path distance in $G$, and $B_r(w) := \{u \in V(G) : d_G(u, w) \le r\}$ denotes the closed ball of radius $r \ge 0$ centered at $w$.

A graph $G$ is **chordal** if it contains no induced cycle of length at least $4$. Equivalently, $G$ admits a **perfect elimination ordering (PEO)** $(v_1, \dots, v_n)$ such that for each $i$, $N_G(v_i) \cap \{v_{i+1}, \dots, v_n\}$ is a clique. A **connected dominating set** of $G$ is a subset $D \subseteq V(G)$ such that $G[D]$ is connected and $\bigcup_{v \in D} N_G[v] = V(G)$; the **connected domination number** $\gamma_c(G)$ is the minimum cardinality of a connected dominating set of $G$.

In both the one-cop damage game (`dmg(G)`) and the zombie damage game (`zdmg(G)`):
- Initially, the pursuer chooses $p_0 \in V(G)$, and then the evader chooses $s_0 \in V(G)$.
- Play proceeds in rounds $t = 1, 2, \dots$. At the start of round $t$ with pursuer at $p$ and evader at $s$:
  - **Pursuer move:**
    - In `dmg(G)`, the cop moves to any $c' \in N_G[c]$ (passing $c' = c$ is allowed).
    - In `zdmg(G)`, if $z = s$ capture has already occurred; if $z \ne s$, the zombie must move to some $z' \in N_G(z)$ satisfying $d_G(z', s) = d_G(z, s) - 1$ (passing is forbidden).
    - Capture occurs if the pursuer occupies $s$ after its move (which happens immediately on the pursuer's turn whenever $d_G(p, s) \le 1$ at the start of the round, since $d_G(s, s) = 0$).
  - **Evader move:** If not captured (so $p' \ne s$), the evader moves to some $s' \in N_G[s]$ (passing $s' = s$ is allowed), and the vertex $s$ becomes **damaged**. Repeated visits to an already damaged vertex do not increase the count.
- The pursuer minimizes and the evader maximizes the total number of distinct damaged vertices; the game values are $\operatorname{dmg}(G)$ and $\operatorname{zdmg}(G)$. Because every legal zombie strategy is a legal cop strategy, Proposition 2 of `arXiv:2607.16382` gives $\operatorname{dmg}(G) \le \operatorname{zdmg}(G)$ for all connected $G$.

---

## 2. Proof of Theorem 1 ($\operatorname{dmg}(G) = \operatorname{zdmg}(G)$ for Connected Chordal Graphs)

We prove $\operatorname{zdmg}(G) \le \operatorname{dmg}(G)$ by coupling a zombie $z$ to an optimal cop $c$ via five elementary metric lemmas for chordal graphs.

### Lemma 1 (Ball Convexity in Chordal Graphs)
*Let $G$ be a connected chordal graph, $w \in V(G)$, and $r \ge 1$. If $u, v \in B_r(w)$, then every shortest $u$--$v$ path in $G$ lies entirely in $B_r(w)$.*

*Proof.* Suppose for contradiction that there exists a counterexample $(G, w, r, P)$ where $P = (x_0, x_1, \dots, x_m)$ is a shortest $x_0$--$x_m$ path with $x_0, x_m \in B_r(w)$ and $d(x_i, w) > r$ for some $0 < i < m$. Choose a counterexample minimizing $r \ge 1$, and subject to $r$, minimizing $m \ge 2$.

By minimality of $m$, every internal vertex $x_1, \dots, x_{m-1}$ satisfies $d(x_i, w) \ge r + 1$ (otherwise $P$ splits at an internal vertex in $B_r(w)$ into two strictly shorter paths, one of which violates the claim). Moreover $d(x_0, w) = d(x_m, w) = r$, since if $d(x_0, w) \le r - 1$ then $d(x_1, w) \le d(x_0, w) + 1 \le r$, a contradiction.

Choose neighbors $y_0 \in N(x_0)$ and $y_m \in N(x_m)$ with $d(y_0, w) = d(y_m, w) = r - 1$ (if $r = 1$, then $y_0 = y_m = w$). Let $R$ be a shortest $y_0$--$y_m$ path in $G$ (if $r = 1$, $R = (w)$ has length $0$). By minimality of $r$ when $r \ge 2$ (and trivially when $r = 1$), every vertex $q \in V(R)$ satisfies $d(q, w) \le r - 1$.

Because every internal vertex $x_i$ ($1 \le i \le m - 1$) satisfies $d(x_i, w) \ge r + 1$, no vertex of $V(R)$ can equal or be adjacent to any $x_i$ ($1 \le i \le m - 1$); furthermore $V(R) \cap \{x_0, x_m\} = \emptyset$ since $d(x_0, w) = d(x_m, w) = r$. In the induced subgraph $H := G[V(R) \cup \{x_0, x_m\}]$, the vertices $x_0$ and $x_m$ are connected via the walk $x_0 - y_0 - R - y_m - x_m$, so let $P'$ be a shortest $x_0$--$x_m$ path in $H$. Since $P$ is a shortest path in $G$ of length $m \ge 2$, we have $x_0 x_m \notin E(G)$, so $P'$ is an induced path in $G$ of length at least $2$ whose internal vertices all lie in $V(R)$. Because $P$ is also an induced path in $G$ and no internal vertex of $P'$ is adjacent to any internal vertex of $P$, the union $P \cup P'$ is an induced cycle in $G$ of length $m + |E(P')| \ge 2 + 2 = 4$, contradicting that $G$ is chordal. $\blacksquare$

### Lemma 2 (Chordal Triangle-Corner Adjacency Lemma)
*Let $G$ be a connected chordal graph, $c \in V(G)$, and $a, b \in N_G(c)$ with $a \ne b$. Suppose $P = (a = p_0, p_1, \dots, p_\ell = s_1)$ ($\ell \ge 0$) and $Q = (b = q_0, q_1, \dots, q_m = s_2)$ ($m \ge 0$) are paths in $G$ such that $s_1 \in N_G[s_2]$ and $d(c, p_j) \ge 2$ for all $j \ge 1$.*
1. *If $d(c, q_j) \ge 2$ for all $j \ge 1$, then $a b \in E(G)$.*
2. *If $m \ge 1$, $q_1 \ne c$ (i.e., $d(c, q_1) \ge 1$), $d(c, q_j) \ge 2$ for all $j \ge 2$, and $a b \notin E(G)$, then $q_1 \in N_G(c) \cap N_G(b)$.*

*Proof.* Assume $a b \notin E(G)$. Because $s_1 \in N[s_2]$, the induced subgraph $G[V(P) \cup V(Q)]$ connects $a$ and $b$. Let $R = (a = r_0, r_1, \dots, r_t = b)$ be a shortest $a$--$b$ path in $G[V(P) \cup V(Q)]$. Since $a b \notin E(G)$, $t \ge 2$ and $R$ is an induced path in $G$. Note that $c \notin V(R)$ because $a, b \in N(c)$, $d(c, p_j) \ge 2$ for $j \ge 1$, and either $d(c, q_j) \ge 2$ for all $j \ge 1$ (in part (1)) or $q_1 \ne c$ and $d(c, q_j) \ge 2$ for $j \ge 2$ (in part (2)).

If $c$ had no neighbor among the internal vertices $r_1, \dots, r_{t-1}$ of $R$, then $c - r_0 - r_1 - \dots - r_t - c$ would be an induced cycle of length $t + 2 \ge 4$, impossible. Let $r_i$ ($1 \le i \le t - 1$) be the first internal vertex of $R$ adjacent to $c$, and symmetrically let $r_k$ ($1 \le k \le t - 1$) be the last internal vertex of $R$ adjacent to $c$. If $i \ge 2$, then $c - r_0 - r_1 - \dots - r_i - c$ would be an induced cycle of length $i + 2 \ge 4$, impossible; hence $i = 1$, so $r_1 \in N(c) \cap N(a)$. Symmetrically, if $k \le t - 2$, then $c - r_k - \dots - r_t - c$ would be an induced cycle of length $(t - k) + 2 \ge 4$, impossible; hence $k = t - 1$, so $r_{t-1} \in N(c) \cap N(b)$.

In part (1), every vertex of $(V(P) \cup V(Q)) \setminus \{a, b\}$ has distance at least $2$ from $c$, contradicting $r_1 \in N(c)$ ($r_1 \ne a, b$ since $1 \le i \le t - 1$). Thus $a b \in E(G)$.

In part (2), the only vertex of $(V(P) \cup V(Q)) \setminus \{a, b\}$ that can lie in $N(c)$ is $q_1$. Hence $r_{t-1} = q_1$, giving $q_1 \in N(c) \cap N(b)$. $\blacksquare$

### Lemma 3 (Pursuer Geodesic Step)
*Let $G$ be a connected chordal graph, and let $u, w, v \in V(G)$ satisfy $d(u, w) + d(w, v) = d(u, v)$ with $d(w, v) \ge 2$. Then for every $u' \in N_G[u]$, there exists $w' \in N_G(w)$ with $d(w', v) = d(w, v) - 1$ such that*
$$d(u', w') + d(w', v) = d(u', v).$$

*Proof.* Set $k := d(u, w) \ge 0$ and $d := d(w, v) \ge 2$, so $D := d(u, v) = k + d$. Note that $d(u', v) \in \{D - 1, D, D + 1\}$. If $d(u', v) = D + 1$, then any $w' \in N(w)$ with $d(w', v) = d - 1$ satisfies $d(u', w') \le 1 + k + 1 = k + 2$, so $d(u', w') + d(w', v) \le k + d + 1 = d(u', v)$ and equality holds by the triangle inequality. Thus we assume $d(u', v) \in \{D - 1, D\}$, and we prove the claim by induction on $k \ge 0$.

- **Base case $k = 0$ ($u = w$, $D = d \ge 2$):**
  - If $d(u', v) = d - 1$, then $u' \in N(u) = N(w)$, so taking $w' := u'$ gives $d(u', w') + d(w', v) = 0 + (d - 1) = d(u', v)$.
  - If $u' = u$, any $w' \in N(u)$ with $d(w', v) = d - 1$ gives $d(u, w') + d(w', v) = 1 + (d - 1) = d$.
  - If $u' \in N(u)$ and $d(u', v) = d$: let $P = (u, p_1, \dots, p_d = v)$ be a shortest $u$--$v$ path and $Q = (u', q_1, \dots, q_d = v)$ a shortest $u'$--$v$ path. If $p_1 \in N[u']$ (note $p_1 \ne u'$ since $d(p_1, v) = d - 1 \ne d$), then $w' := p_1 \in N(u)$ satisfies $d(w', v) = d - 1$ and $d(u', w') = 1$, giving $1 + (d - 1) = d$. Otherwise, $u' p_1 \notin E(G)$. Set $P' := (p'_0, \dots, p'_{d-1})$ with $p'_j := p_{j+1}$, which satisfies $d(u, p'_j) = j + 1 \ge 2$ for all $j \ge 1$, while $Q$ has $d \ge 2$ edges, $q_1 \ne u$ (since $d(q_1, v) = d - 1 < d = d(u, v)$), and $d(u, q_j) \ge d - (d - j) = j \ge 2$ for all $j \ge 2$. Applying Lemma 2(2) at $c = u$ with $a = p_1$, $b = u'$, $P'$, $Q$, and $s_1 = s_2 = v$ yields $q_1 \in N(u) \cap N(u')$. Since $d(q_1, v) = d - 1$, taking $w' := q_1$ gives $d(u', w') + d(w', v) = 1 + (d - 1) = d$.

- **Inductive step $k \ge 1$:** Let $x \in N(u)$ be the neighbor of $u$ on a shortest $u$--$w$ path, so $d(x, w) = k - 1$ and $d(x, v) = D - 1$ (since $d(u, v) = d(u, x) + d(x, w) + d(w, v)$). If $u' = u$, any $w' \in N(w)$ with $d(w', v) = d - 1$ lies on a shortest $u$--$v$ path, so $d(u, w') + d(w', v) = d(u, v)$. Assume $u' \in N(u)$.
  - **Subcase $d(u', v) = D - 1$:** Both $u'$ and $x$ lie in $N(u) \cap B_{D-1}(v)$, whereas $u \notin B_{D-1}(v)$. By Lemma 1 on $B_{D-1}(v)$, $u' - u - x$ cannot be a shortest path, so $u' \in N[x]$. Applying the induction hypothesis to $(x, w, v)$ (distance $k - 1$) with neighbor $u' \in N[x]$ yields $w' \in N(w)$ with $d(w', v) = d - 1$ and $d(u', w') + (d - 1) = d(u', v)$.
  - **Subcase $d(u', v) = D$:**
    - If $u' \in N(x)$, then $d(u', w) \le 1 + (k - 1) = k$. Any $w' \in N(w)$ with $d(w', v) = d - 1$ satisfies $d(u', w') \le k + 1$, so $d(u', w') + d(w', v) \le k + d = D = d(u', v)$ (equality holds).
    - If $u' \notin N(x)$ (and $u' \ne x$, as $d(u', v) = D \ne D - 1 = d(x, v)$), let $P = (x = p_0, p_1, \dots, p_{D-1} = v)$ be a shortest $x$--$v$ path and $Q = (u' = q_0, q_1, \dots, q_D = v)$ a shortest $u'$--$v$ path. Here $D \ge 3$, $q_1 \ne u$ (since $d(q_1, v) = D - 1 < D = d(u, v)$), $d(u, p_j) \ge D - (D - 1 - j) = j + 1 \ge 2$ for $j \ge 1$, and $d(u, q_j) \ge D - (D - j) = j \ge 2$ for $j \ge 2$. Applying Lemma 2(2) at $c = u$ with $a = x$, $b = u'$, and $s_1 = s_2 = v$ yields $q_1 \in N(u) \cap N(u')$ with $d(q_1, v) = D - 1$. Now $q_1, x \in N(u) \cap B_{D-1}(v)$ while $u \notin B_{D-1}(v)$, so Lemma 1 on $B_{D-1}(v)$ gives $q_1 \in N[x]$. Applying the induction hypothesis to $(x, w, v)$ with $q_1 \in N[x]$ yields $w' \in N(w)$ with $d(w', v) = d - 1$ and $d(q_1, w') = (D - 1) - (d - 1) = k$. Since $u' q_1 \in E(G)$, $d(u', w') \le k + 1$, so $d(u', w') + d(w', v) \le k + d = d(u', v)$, and equality holds. $\blacksquare$

### Lemma 4 (No Zombie Distance Increase on Cop-Closer Survivor Moves)
*Let $G$ be a connected chordal graph, and suppose $d(c, z) + d(z, s) = d(c, s)$ with $d(z, s) \ge 1$. If $s' \in N_G(s)$ satisfies $d(c, s') = d(c, s) - 1$, then $d(z, s') \le d(z, s)$.*

*Consequently, for every $s' \in N_G[s] \setminus N_G[z]$:*
1. $d(z, s') \le d(c, s')$, and
2. $d(c, z) + d(z, s') \le d(c, s') + 1$.

*Proof.* Set $k := d(c, z) \ge 0$ and $d := d(z, s) \ge 1$, so $d(c, s) = k + d$. If $k = 0$ ($z = c$), then $d(z, s') = d(c, s') = d - 1 < d$. Assume $k \ge 1$ and suppose for contradiction that $d(z, s') = d + 1$ while $d(c, s') = k + d - 1$. Let $P = (c = x_0, x_1, \dots, x_k = z, x_{k+1}, \dots, x_{k+d} = s)$ be a shortest $c$--$s$ path through $z$, and $Q = (c = y_0, y_1, \dots, y_{k+d-1} = s')$ a shortest $c$--$s'$ path.

Consider any $a \in \{k, k + 1, \dots, k + d\}$ and $b \in \{0, \dots, k + d - 1\}$:
- We cannot have $x_a = y_b$, because $x_a = y_b$ implies $b = d(c, y_b) = d(c, x_a) = a$ and hence $d(z, s') \le d(z, x_a) + d(y_a, s') = (a - k) + (k + d - 1 - a) = d - 1$, contradicting $d(z, s') = d + 1$.
- If $x_a y_b \in E(G)$, then $a = d(c, x_a) \le d(c, y_b) + 1 = b + 1$ (so $b \ge a - 1$), while $(d + 1) - (a - k) = d(z, s') - d(z, x_a) \le d(x_a, s') \le 1 + (k + d - 1 - b) = k + d - b$ (so $b \le a - 1$). Hence $x_a y_b \in E(G)$ is possible only when $b = a - 1$. Moreover, $x_{k+d} y_{k+d-1} = s s' \in E(G)$ (with $a = k + d, b = k + d - 1$), whereas $s y_{k+d-2} \notin E(G)$ since $d(c, s) = k + d$.

Notice also that $x_{a'} s' \notin E(G)$ for every $0 \le a' \le k + d - 1$: for $a' \ge k$ we saw $x_{a'} y_{k+d-1} \in E(G)$ would force $k + d - 1 = a' - 1$, impossible; for $a' < k$, $d(c, s') = k + d - 1$ implies $x_{a'} s' \notin E(G)$ unless $d = 1$ and $a' = k - 1$, in which case $x_{k-1} s' \in E(G)$ would create an induced $4$-cycle $x_{k-1} - z - s - s' - x_{k-1}$ (since $x_{k-1} s \notin E(G)$ as $d(c, s) = k + 1$, and $z s' \notin E(G)$ as $d(z, s') = 2$).

Among all pairs $(a, b) \in \{0, \dots, k + d - 1\} \times \{0, \dots, k + d - 2\}$ such that either $x_a = y_b$ or $x_a y_b \in E(G)$ (at least $(0, 0)$ exists since $x_0 = y_0 = c$), choose one maximizing $a$, and subject to $a$, maximizing $b$.
- If $x_a = y_b$ (so $a = b < k$), then $x_a - x_{a+1} - \dots - x_{k+d} (= s) - s' (= y_{k+d-1}) - y_{k+d-2} - \dots - y_a$ is an induced cycle of length $2(k + d - a) \ge 4$ by maximality of $a$ and $x_{a'} s' \notin E(G)$ for $a < a' < k + d$.
- If $x_a y_b \in E(G)$, then $x_a - x_{a+1} - \dots - s - s' - y_{k+d-2} - \dots - y_b - x_a$ is an induced cycle of length $(k + d - a) + 1 + (k + d - 1 - b) + 1 \ge 4$ by maximality of $(a, b)$ and $x_{a'} s' \notin E(G)$ for $a \le a' < k + d$.

In every case we obtain an induced cycle of length at least $4$, contradicting chordality. Thus $d(z, s') \le d(z, s)$.

For the consequence, let $s' \in N[s] \setminus N[z]$. If $s' = s$, (1) and (2) are immediate. Assume $s' \in N(s) \setminus N[z]$ (so $2 \le d(z, s') \le d + 1$). If $k = 0$, $d(z, s') = d(c, s')$ gives both (1) and (2). If $k \ge 1$:
- If $d(c, s') \ge k + d$, then $d(z, s') \le d + 1 \le k + d \le d(c, s')$ and $k + d(z, s') \le k + d + 1 \le d(c, s') + 1$.
- If $d(c, s') = k + d - 1$, the first part gives $d(z, s') \le d$, whence $d(z, s') \le d \le k + d - 1 = d(c, s')$ and $k + d(z, s') \le k + d = d(c, s') + 1$. $\blacksquare$

### Lemma 5 (One-Step Restoration After Survivor Move)
*Let $G$ be a connected chordal graph, and suppose $d(c, z) + d(z, s) = d(c, s)$ with $d(z, s) \ge 1$. Let $s' \in N_G[s] \setminus N_G[z]$. Then for every $c' \in N_G[c]$, there exists $z' \in N_G(z)$ with $d(z', s') = d(z, s') - 1$ such that*
$$d(c', z') + d(z', s') = d(c', s').$$

*Proof.* Set $k := d(c, z) \ge 0$ and $d := d(z, s) \ge 1$. Note that $s' \notin N[z]$ implies $d(z, s') \ge 2$. By Lemma 4, $d(z, s') \le d(c, s')$ and $k + d(z, s') \le d(c, s') + 1$. If $s' = s$ or $k + d(z, s') = d(c, s')$ (excess $0$), Lemma 3 applied to $(c, z, s')$ yields the conclusion directly.

Thus we assume $s' \in N(s) \setminus N[z]$ and excess $1$, i.e., $k + d(z, s') = d(c, s') + 1$ with $k \ge 1$. By Lemma 4, there are exactly two subcases:
- **Subcase 1:** $d(z, s') = d \ge 2$ and $d(c, s') = k + d - 1$.
- **Subcase 2:** $d(z, s') = d + 1 \ge 2$ and $d(c, s') = k + d$.

We prove the lemma by induction on $k \ge 1$ (including the $k = 0$ excess-$0$ base above). Let $x \in N(c)$ be the neighbor of $c$ on a shortest $c$--$z$ path, so $d(x, z) = k - 1$ and $d(x, s) = k + d - 1$, hence $d(x, z) + d(z, s) = d(x, s)$. By Lemma 4 applied to $(x, z, s, s')$, we have $d(z, s') \le d(x, s')$ and $(k - 1) + d(z, s') \le d(x, s') + 1$.

Let $c' \in N[c]$. Note first that if $d(c', s') = d(c, s') - 1$, then $c' \in N[x]$:
- In Subcase 1, $d(c', s') = k + d - 2 \implies d(c', s) \le k + d - 1$, so $d(c', s) = k + d - 1$. Both $c', x \in N(c) \cap B_{k+d-1}(s)$ while $c \notin B_{k+d-1}(s)$, so Lemma 1 gives $c' \in N[x]$.
- In Subcase 2, $d(c', s') = k + d - 1 \implies d(c', s) \in \{k + d - 1, k + d\}$. If $d(c', s) = k + d - 1$, Lemma 1 on $B_{k+d-1}(s)$ gives $c' \in N[x]$. If $d(c', s) = k + d$, let $Q = (c' = q_0, q_1, \dots, q_{k+d-1} = s')$ be a shortest $c'$--$s'$ path and $P = (x = p_0, p_1, \dots, p_{k+d-1} = s)$ a shortest $x$--$s$ path. For $j \ge 1$, $d(c, p_j) \ge (k + d) - (k + d - 1 - j) = j + 1 \ge 2$ and $d(c, q_j) \ge d(c, s') - (k + d - 1 - j) = j + 1 \ge 2$ (as $d(c, s') = k + d$). By Lemma 2(1) at $c$ (with $a = x, b = c', s_1 = s, s_2 = s'$), $c' \in N[x]$.

Now we handle every $c' \in N[c]$ in both subcases:
- **In Subcase 1 ($d(z, s') = d \ge 2$, $d(c, s') = k + d - 1$):** Since $d(x, s) = k + d - 1$ and $s' \in N(s)$ while $d(c, s') = k + d - 1$, we have $k + d - 2 \le d(x, s') \le k + d$. Let $Q = (c, q_1, \dots, q_{k+d-1} = s')$ be a shortest $c$--$s'$ path. Then $q_1 \in N(c)$ satisfies $d(q_1, s') = k + d - 2$, so $d(q_1, s) \le k + d - 1$, whence $d(q_1, s) = k + d - 1$ (since $d(c, s) = k + d$). By Lemma 1 on $B_{k+d-1}(s)$ (since $q_1, x \in N(c) \cap B_{k+d-1}(s)$ and $c \notin B_{k+d-1}(s)$), $q_1 \in N[x]$, giving $d(x, s') \le 1 + d(q_1, s') = k + d - 1$. Thus $d(x, s') \in \{k + d - 2, k + d - 1\}$, so $(x, z, s, s')$ satisfies the hypotheses of Lemma 5 at distance $k - 1$ (with excess $0$ or $1$).
  - If $c' \in N[x]$ (which includes $c' = c$ and any $c'$ with $d(c', s') = k + d - 2$), the induction hypothesis (or Lemma 3 if excess $0$) on $(x, z, s, s')$ at distance $k - 1$ gives $z' \in N(z)$ with $d(z', s') = d - 1$ and $d(c', z') + (d - 1) = d(c', s')$.
  - If $c' \in N(c) \setminus N[x]$ and $d(c', s') = k + d$, apply the induction hypothesis to $c \in N[x]$ to get $z^*$ with $d(z^*, s') = d - 1$ and $d(c, z^*) = k$; then $d(c', z^*) \le k + 1$, so $d(c', z^*) + (d - 1) \le k + d = d(c', s')$.
  - If $c' \in N(c) \setminus N[x]$ and $d(c', s') = k + d - 1$, then $k + d - 1 \le d(c', s) \le k + d$. Since $d(c', s) = k + d - 1$ would imply $c' \in N[x]$ by Lemma 1 on $B_{k+d-1}(s)$, we have $d(c', s) = k + d$. Let $Q = (c', q_1, \dots, q_{k+d-1} = s')$ be a shortest $c'$--$s'$ path and $P = (x, p_1, \dots, p_{k+d-1} = s)$ a shortest $x$--$s$ path. Since $k \ge 1, d \ge 2$, we have $k + d - 1 \ge 2$ and $q_1 \ne c$ (as $d(q_1, s') = k + d - 2 < k + d - 1 = d(c, s')$). For $j \ge 1$, $d(c, p_j) \ge j + 1 \ge 2$, and for $j \ge 2$, $d(c, q_j) \ge (k + d - 1) - (k + d - 1 - j) = j \ge 2$. By Lemma 2(2) at $c$ (with $a = x, b = c'$), $q_1 \in N(c) \cap N(c')$ with $d(q_1, s') = k + d - 2$. Then $d(q_1, s) = k + d - 1$, so Lemma 1 on $B_{k+d-1}(s)$ gives $q_1 \in N[x]$. Applying the induction hypothesis to $(x, z, s, s')$ at $q_1 \in N[x]$ yields $z' \in N(z)$ with $d(z', s') = d - 1$ and $d(q_1, z') = k - 1$; since $c' q_1 \in E(G)$, $d(c', z') \le k$, so $d(c', z') + (d - 1) \le k + d - 1 = d(c', s')$.

- **In Subcase 2 ($d(z, s') = d + 1 \ge 2$, $d(c, s') = k + d$):** Here $d(x, s) = k + d - 1$ implies $d(x, s') \le k + d$, and $d(c, s') = k + d$ implies $d(x, s') \ge k + d - 1$. Thus $d(x, s') \in \{k + d - 1, k + d\}$ (note that if $k = 1$, then $x = z$ has $d(x, s') = d + 1 = k + d$), so again $(x, z, s, s')$ satisfies the hypotheses of Lemma 5 at distance $k - 1$.
  - If $c' \in N[x]$ (which includes $c' = c$ and any $c'$ with $d(c', s') = k + d - 1$), the induction hypothesis on $(x, z, s, s')$ gives the desired $z' \in N(z)$.
  - If $c' \in N(c) \setminus N[x]$ and $d(c', s') = k + d + 1$, apply the induction hypothesis to $c \in N[x]$ to get $z^*$ with $d(z^*, s') = d$ and $d(c, z^*) = k$; then $d(c', z^*) \le k + 1$, so $d(c', z^*) + d \le k + d + 1 = d(c', s')$.
  - If $c' \in N(c) \setminus N[x]$ and $d(c', s') = k + d$, let $Q = (c', q_1, \dots, q_{k+d} = s')$ be a shortest $c'$--$s'$ path and $P = (x, p_1, \dots, p_{k+d-1} = s)$ a shortest $x$--$s$ path. Since $k + d \ge 2$ and $d(q_1, s') = k + d - 1 < k + d = d(c, s')$, we have $q_1 \ne c$. For $j \ge 1$, $d(c, p_j) \ge j + 1 \ge 2$, and for $j \ge 2$, $d(c, q_j) \ge (k + d) - (k + d - j) = j \ge 2$. By Lemma 2(2) at $c$ (with $a = x, b = c'$), $q_1 \in N(c) \cap N(c')$ with $d(q_1, s') = k + d - 1$. Note that $x \ne q_1$ because $q_1 \in N(c')$ while $c' \notin N[x]$. Let $Q' = (q_1 = q'_0, q'_1, \dots, q'_{k+d-1} = s')$ be a shortest $q_1$--$s'$ path. Since $d(c, s) = k + d$ and $d(c, s') = k + d$, for every $j \ge 1$ we have $d(c, p_j) \ge j + 1 \ge 2$ and $d(c, q'_j) \ge j + 1 \ge 2$. By Lemma 2(1) at $c$ (with $a = x, b = q_1, s_1 = s, s_2 = s'$), $q_1 \in N(x)$. Applying the induction hypothesis to $(x, z, s, s')$ at $q_1 \in N[x]$ yields $z' \in N(z)$ with $d(z', s') = d$ and $d(q_1, z') = k - 1$; since $c' q_1 \in E(G)$, $d(c', z') \le k$, so $d(c', z') + d \le k + d = d(c', s')$.

In all cases equality holds by the triangle inequality. $\blacksquare$

### Proof of Theorem 1
Fix an optimal cop strategy $\sigma_{\mathrm{cop}}$ for $\operatorname{dmg}(G)$ starting at $c_0 \in V(G)$. Place the zombie at $z_0 := c_0$. Against any survivor strategy, run a virtual copy of the cop game using $\sigma_{\mathrm{cop}}$ on the same survivor positions. Write $c, z, s$ for the virtual cop, zombie, and survivor positions at the start of round $t \ge 1$ (immediately before the pursuer move). We maintain the invariant:
1. $d(z, s) \le d(c, s)$; and
2. Either $t = 1$ (so $c = z$ and $d(c, z) + d(z, s) = d(c, s)$), or $t \ge 2$ and $s \in N[s_{\mathrm{prev}}] \setminus N[z]$ for the previous round's end-of-pursuer-turn triple $(c, z, s_{\mathrm{prev}})$ which satisfied $d(c, z) + d(z, s_{\mathrm{prev}}) = d(c, s_{\mathrm{prev}})$ and $d(z, s_{\mathrm{prev}}) \ge 1$.

This holds at $t = 1$. At round $t$:
- If $d(z, s) \le 1$, the zombie captures $s$ immediately on its move (or $z = s$ already), ending the game with no further damaged vertices.
- Otherwise $d(z, s) \ge 2$. By invariant (1), $d(c, s) \ge 2$, so $\sigma_{\mathrm{cop}}$ chooses a legal move $c \to c' \in N[c]$ with $c' \ne s$. By Lemma 3 (if $t = 1$) or Lemma 5 (if $t \ge 2$), the zombie has a legal move $z \to z' \in N(z)$ with $d(z', s) = d(z, s) - 1 \ge 1$ such that $d(c', z') + d(z', s) = d(c', s)$.
- The survivor now damages $s$ in both games and moves to some $s' \in N[s]$. If $s' \in N[z']$, then $d(z', s') \le 1$, so the zombie captures $s'$ on round $t + 1$ before $s'$ can be damaged (after which we may extend virtual play arbitrarily). If $s' \in N[s] \setminus N[z']$, Lemma 4 gives $d(z', s') \le d(c', s')$, preserving invariants (1) and (2) at the start of round $t + 1$.

Every vertex damaged against the zombie is therefore damaged in the virtual cop game, proving $\operatorname{zdmg}(G) \le \operatorname{dmg}(G)$. Combining with Proposition 2 of `arXiv:2607.16382` ($\operatorname{dmg}(G) \le \operatorname{zdmg}(G)$) gives $\operatorname{dmg}(G) = \operatorname{zdmg}(G)$. $\blacksquare$

---

## 3. Proof of Theorem 2 ($\operatorname{dmg}(G) = \operatorname{zdmg}(G) \le \gamma_c(G) - 1$)

We first prove a separation lemma for greedy moves along a connected dominating set $D$.

### Lemma 6 (Chordal CDS Separation Lemma)
*Let $G$ be a connected chordal graph, let $D \subseteq V(G)$ be a connected dominating set of $G$, and set $H := G[D]$. Suppose $c \in D$ and $s \in V(G) \setminus N_G[c]$. Let $y \in D \cap N_G(s)$ minimize $d_H(c, y)$, and let $c' \in N_H(c)$ be the first step of a shortest $c$--$y$ path in $H$. If $s' \in N_G[s] \setminus N_G[c']$, then the connected component $K'$ of $G - N_G[c']$ containing $s'$ is disjoint from $N_G[c]$.*

*Proof.* Let $P = (c = c_0, c_1, \dots, c_\ell = y)$ be a shortest $c$--$y$ path in $H$ with $c_1 = c'$ ($\ell \ge 1$). Because $P$ is a shortest path in the induced subgraph $H = G[D]$, $P$ is an induced path in $G$. By minimality of $\ell = d_H(c, y)$, we have $c_j \notin N_G(s)$ for all $0 \le j \le \ell - 1$.

Suppose for contradiction that $K' \cap N_G[c] \ne \emptyset$. Because $c \in N_G[c']$ (as $c' \in N_G(c)$), we have $c \notin K'$. Choose a shortest path $Q = (s' = q_0, q_1, \dots, q_r)$ inside $K'$ from $s'$ to a vertex $q_r \in K' \cap N_G(c)$. By minimality of $r$, $q_0, \dots, q_{r-1} \notin N_G(c)$ and $q_r \in N_G(c) \setminus N_G[c']$. Note $s \notin N_G[c]$ and $s \ne q_r$. Let $W = (s = w_0, w_1, \dots, w_m = q_r)$ be a shortest $s$--$q_r$ path in $G[V(Q) \cup \{s\}]$ (since $s \in N_G[s']$, this subgraph is connected; $W$ is an induced path of length $m \ge 1$ whose vertices $w_1, \dots, w_m$ lie in $V(Q) \subseteq K' \subseteq V(G) \setminus N_G[c']$, with $w_0, \dots, w_{m-1} \notin N_G(c)$ and $w_m \in N_G(c)$).

- If $\ell = 1$, then $c_1 = c' \in N_G(s)$ has no neighbor in $\{w_1, \dots, w_m\} \subseteq K'$, while $c_0$ is adjacent to $c_1$ and $w_m$ and to none of $w_0, \dots, w_{m-1}$. Hence $c_0 - c_1 - w_0 (= s) - w_1 - \dots - w_m - c_0$ is an induced cycle of length $m + 3 \ge 4$, contradiction.
- Assume $\ell \ge 2$, so $s \notin N_G[c_1]$ as well (and $V(P) \cap \{w_0\} = \emptyset$). If some vertex of $\{w_1, \dots, w_m\}$ equals or is adjacent to some vertex in $\{c_2, \dots, c_\ell\}$, choose $(i, a) \in \{1, \dots, m\} \times \{2, \dots, \ell\}$ such that $w_i = c_a$ or $w_i c_a \in E(G)$, maximizing $i$, and subject to $i$, minimizing $a$.
  - If $w_i = c_a$: since $c_a \notin N_G[c_0]$ (as $P$ is induced and $a \ge 2$), $i < m$. Then $c_0 - c_1 - \dots - c_a (= w_i) - w_{i+1} - \dots - w_m - c_0$ is an induced cycle of length $a + (m - i) + 1 \ge 4$ (because $c_1 = c'$ has no neighbor in $W \setminus \{s\}$, $c_0$ is adjacent only to $c_1$ and $w_m$, and maximality of $i$ and minimality of $a$ forbid any other chords).
  - If $w_i c_a \in E(G)$: then $c_0 - c_1 - \dots - c_a - w_i - w_{i+1} - \dots - w_m - c_0$ is an induced cycle of length $(a + 1) + (m - i + 1) \ge 4$.
- Otherwise, no vertex of $\{w_1, \dots, w_m\}$ equals or is adjacent to any $c_a$ ($2 \le a \le \ell$). Then $c_0 - c_1 - \dots - c_\ell - w_0 (= s) - w_1 - \dots - w_m - c_0$ is an induced cycle of length $(\ell + 1) + m + 1 \ge 5$.

In all cases we obtain an induced cycle of length at least $4$, contradicting chordality. $\blacksquare$

### Proof of Theorem 2
Let $G$ be a connected chordal graph, and let $D \subseteq V(G)$ be a minimum connected dominating set of $G$, so $|D| = \gamma_c(G) =: k \ge 1$. By Theorem 1, it suffices to prove $\operatorname{dmg}(G) \le k - 1$.

If $k = 1$, $G$ has a universal vertex, so $\operatorname{dmg}(G) = 0 = k - 1$. Assume $k \ge 2$ and set $H := G[D]$. Let the cop start at any vertex $c_0 \in D$, and follow the greedy $H$-strategy: whenever the cop is at $c_t \in D$ and the robber is at $s_t \in V(G)$ at the start of round $t + 1$ ($t \ge 0$), if $s_t \in N_G[c_t]$ the cop moves to $s_t$ and captures immediately; otherwise $s_t \notin N_G[c_t]$, and the cop chooses $y_t \in D \cap N_G(s_t)$ minimizing $d_H(c_t, y_t)$ and moves to $c_{t+1} \in N_H(c_t)$ on a shortest $c_t$--$y_t$ path in $H$.

Let $K_t$ be the connected component of $G - N_G[c_t]$ containing $s_t$ whenever $s_t \notin N_G[c_t]$. We claim by induction on $t \ge 0$ that whenever the robber reaches $s_t \notin N_G[c_t]$:
1. $K_t \cap \bigcup_{i=0}^t N_G[c_i] = \emptyset$, and
2. $c_0, c_1, \dots, c_t$ are pairwise distinct vertices of $D$.

For $t = 0$, $K_0 \cap N_G[c_0] = \emptyset$ by definition and $\{c_0\}$ is trivially distinct. For the step $t \to t + 1$ (assuming $s_{t+1} \in N_G[s_t] \setminus N_G[c_{t+1}]$):
- By Lemma 6, $K_{t+1} \cap N_G[c_t] = \emptyset$. In particular $s_{t+1} \notin N_G[c_t]$, and since $s_{t+1} \in N_G[s_t]$ and $s_t \in K_t$, we have $s_{t+1} \in K_t$. Because $K_{t+1}$ is connected and disjoint from $N_G[c_t]$, it lies entirely within the component $K_t$ of $G - N_G[c_t]$: $K_{t+1} \subseteq K_t$. Combining $K_{t+1} \cap N_G[c_{t+1}] = \emptyset$ with the induction hypothesis $K_t \cap \bigcup_{i=0}^t N_G[c_i] = \emptyset$ yields (1) for $t + 1$.
- Furthermore, why was $c_{t+1} \notin \{c_0, \dots, c_t\}$ (even when $s_{t+1}$ might be captured on round $t + 2$, i.e. just from $s_t \notin N_G[c_t]$)? Let $P = (c_t, c_{t+1}, \dots, y_t)$ be the chosen shortest path in $H$ to $y_t \in D \cap N_G(s_t)$.
  - If $y_t \in N_G[c_t]$, then $c_{t+1} = y_t \in N_G(s_t)$. Since $s_t \in K_t$ is disjoint from $\bigcup_{i=0}^t N_G[c_i]$, $y_t \notin \{c_0, \dots, c_t\}$.
  - If $y_t \notin N_G[c_t]$, then $y_t \in K_t$ (as $y_t s_t \in E(G)$). Suppose for contradiction that $c_{t+1} = c_i$ for some $i < t$ (clearly $c_{t+1} \ne c_t$). Let $w$ be the vertex immediately following $c_{t+1} = c_i$ on $P$ (note $y_t \ne c_i$ since $y_t \in K_t$, so $w$ exists). Then $w \in N_G[c_i]$, so $w \notin K_t$. Because $K_t$ is a connected component of $G - N_G[c_t]$, the suffix of $P$ from $w$ to $y_t \in K_t$ must enter $K_t$ through some vertex $u \in N_G[c_t]$ (necessarily $u \ne c_t$ since $P$ is simple, and $u \ne c_{t+1}$ since $u$ appears after $c_i = c_{t+1}$ on $P$). Then $d_H(c_t, u) = 1$, whereas $P$ uses at least two edges to reach $u$ from $c_t$, contradicting that $P$ is a shortest path in $H$. Thus $c_{t+1} \notin \{c_0, \dots, c_t\}$.

Since the second bullet proves $c_{t+1} \notin \{c_0, \dots, c_t\}$ at every step $t$ with $s_t \notin N_G[c_t]$ regardless of whether $s_{t+1} \in N_G[c_{t+1}]$, if the robber survives $m$ cop moves (damaging at most $m$ vertices $s_0, \dots, s_{m-1}$), the vertices $c_0, c_1, \dots, c_m \in D$ are $m + 1$ pairwise distinct vertices of $D$. Hence $m + 1 \le |D| = k$, yielding $\operatorname{dmg}(G) \le m \le k - 1 = \gamma_c(G) - 1$. $\blacksquare$

---

## 4. Proof of Theorem 3 (Infinite Counterexample Family $G_t$ Disproving Conjecture 21)

For every integer $t \ge 3$, define the graph $G_t$ as follows:
1. Start with a clique $K_t$ on vertex set $[t] := \{1, \dots, t\}$.
2. For each $r = 1, 2, \dots, t - 1$ and each strictly nested tuple of subsets $(S_1, \dots, S_r)$ with $[t] \supsetneq S_1 \supsetneq S_2 \supsetneq \dots \supsetneq S_r$ and $|S_j| = t - j$ for all $1 \le j \le r$, add a vertex $v(S_1, \dots, S_r)$ adjacent to:
   - $S_1$, if $r = 1$;
   - $S_r \cup \{v(S_1, \dots, S_{r-1})\}$, if $r \ge 2$.

Thus $|V(G_t)| = t + \sum_{r=1}^{t-1} \frac{t!}{(t-r)!}$. In particular, $|V(G_3)| = 3 + 3 + 6 = 12$ and $|V(G_4)| = 4 + 4 + 12 + 24 = 44$.

### Proposition 1 ($G_t$ is Connected and Chordal)
$G_t$ is connected because $[t]$ is a clique and every added vertex $v(S_1, \dots, S_r)$ is adjacent to $S_r \ne \emptyset$. In the reverse of the construction order (vertices $v(S_1, \dots, S_r)$ in decreasing order of $r$ from $t-1$ down to $1$, followed by $[t]$), the later neighbors of $v(S_1)$ form the clique $S_1 \subset [t]$, and the later neighbors of $v(S_1, \dots, S_r)$ ($r \ge 2$) form $S_r \cup \{v(S_1, \dots, S_{r-1})\}$, which is a clique because $v(S_1, \dots, S_{r-1})$ is adjacent to all of $S_{r-1} \supset S_r$. Thus $G_t$ admits a PEO and is chordal.

### Proposition 2 ($\gamma_c(G_t) = t$)
The clique $[t]$ is connected and dominates every $v(S_1, \dots, S_r)$ (since $S_r \ne \emptyset$ and $v(S_1, \dots, S_r)$ is adjacent to all of $S_r$), so $\gamma_c(G_t) \le t$.

Conversely, let $D \subseteq V(G_t)$ be any dominating set of $G_t$, and let $A := [t] \setminus D$ have size $a := |A|$.
- If $a = 0$, then $|D| \ge |[t]| = t$.
- If $a = 1$, say $A = \{x\}$, there are $t - 1 \ge 2$ distinct $(t-1)$-subsets $S_1 \subset [t]$ containing $x$. For each such $S_1$, the subtree $T_{S_1} := \{v(S_1, \dots, S_r) : r \ge 1\}$ contains a leaf $w = v(S_1, \dots, \{x\})$ whose only neighbor outside $T_{S_1}$ is $x \notin D$. Hence $D \cap T_{S_1} \ne \emptyset$ for all $t - 1$ disjoint subtrees $T_{S_1}$, giving $|D| \ge (t - 1) + (t - 1) = 2t - 2 > t$.
- If $a \ge 2$, then every $(t - 1)$-subset $S_1 \subset [t]$ intersects $A$ in at least one vertex $x \in S_1 \cap A$. Picking a leaf $w = v(S_1, \dots, \{x\}) \in T_{S_1}$ whose only neighbor outside $T_{S_1}$ is $x \notin D$ forces $D \cap T_{S_1} \ne \emptyset$ for all $t$ disjoint subtrees $T_{S_1}$. Hence $|D| \ge (t - a) + t = 2t - a \ge t$.

Thus $\gamma_c(G_t) = t$ (in fact even $\gamma(G_t) = t$).

### Proposition 3 ($\operatorname{dmg}(G_t) = \operatorname{zdmg}(G_t) = t - 1$)
The upper bound $\operatorname{dmg}(G_t) = \operatorname{zdmg}(G_t) \le t - 1$ follows directly from Theorem 2 and Proposition 2.

For the lower bound $\operatorname{dmg}(G_t) \ge t - 1$, let the cop choose any initial vertex $c_0 \in V(G_t)$. Choose a $(t - 1)$-subset $S_1 \subset [t]$ such that $c_0 \notin T_{S_1}$ and $c_0 \notin S_1$: if $c_0 \in [t]$, set $S_1 := [t] \setminus \{c_0\}$; if $c_0 \in T_{S_1'}$ for some $S_1'$, pick any $S_1 \ne S_1'$ (possible since $t \ge 3$). Let the robber start at $s_1 := v(S_1)$. By choice of $S_1$, $c_0 \notin N_{G_t}[s_1]$.

We maintain at the start of round $r \in \{1, \dots, t - 2\}$ that the robber is at $s_r = v(S_1, \dots, S_r)$ ($|S_r| = t - r \ge 2$) and the cop is at $c_{r-1} \notin N_{G_t}[s_r]$. The cop moves to some $c_r \in N_{G_t}[c_{r-1}]$, which cannot equal $s_r$, so $s_r$ is damaged on the robber's $r$-th move. Since $r \le t - 2$, $|S_r| = t - r \ge 2$, and the $t - r$ child subtrees $T(S_1, \dots, S_r, S_{r+1})$ (for $(t - r - 1)$-subsets $S_{r+1} \subset S_r$) are pairwise vertex-disjoint and have no edges to one another. Thus at least one $(t - r - 1)$-subset $S_{r+1} \subset S_r$ satisfies both:
1. $c_r \notin S_{r+1}$ (if $c_r \in S_r$, choose $S_{r+1} := S_r \setminus \{c_r\}$; otherwise $c_r \notin S_r$), and
2. $c_r$ does not lie in the subtree $T(S_1, \dots, S_r, S_{r+1})$ (if $c_r$ lies in some child subtree of $s_r$, there is only one such $S_{r+1}$ and since $t - r \ge 2$ we pick a different $S_{r+1} \subset S_r$; note if $c_r \in S_r$, $c_r$ is not in any $T_{S_1}$ anyway).

The robber moves to $s_{r+1} := v(S_1, \dots, S_r, S_{r+1})$. Because $N_{G_t}[s_{r+1}] \subseteq \{s_r\} \cup S_{r+1} \cup T(S_1, \dots, S_r, S_{r+1})$ and $c_r \ne s_r$ (as $c_{r-1} \notin N_{G_t}[s_r]$), we have $c_r \notin N_{G_t}[s_{r+1}]$.

After $t - 2$ rounds, the robber has damaged the $t - 2$ distinct vertices $s_1, \dots, s_{t-2}$ and stands at $s_{t-1} = v(S_1, \dots, S_{t-1})$ with $c_{t-2} \notin N_{G_t}[s_{t-1}]$. On round $t - 1$, the cop's move $c_{t-1} \in N_{G_t}[c_{t-2}]$ cannot capture $s_{t-1}$, so the robber passes and damages $s_{t-1}$ as well, achieving $t - 1$ distinct damaged vertices. Hence $\operatorname{zdmg}(G_t) = \operatorname{dmg}(G_t) = t - 1$.

For $t = 3$, $G_3$ has $12$ vertices, $\gamma_c(G_3) = 3$, and $\operatorname{dmg}(G_3) = \operatorname{zdmg}(G_3) = 2 > 1 = \lfloor \gamma_c(G_3)/2 \rfloor$, disproving Conjecture 21. For all $t \ge 3$, $\operatorname{zdmg}(G_t) - \lfloor \gamma_c(G_t)/2 \rfloor = \lceil t/2 \rceil - 1 \to \infty$ and $\operatorname{zdmg}(G_t) = \gamma_c(G_t) - 1$, showing Theorem 2 is sharp for every $\gamma_c(G) \ge 1$ ($K_1$ for $t=1$, $P_4$ for $t=2$, $G_t$ for $t \ge 3$). $\blacksquare$

---

## 5. Non-Chordal Negative Controls

Chordality is essential for both Theorem 1 and Theorem 2:
- **$C_4$ ($n = 4$):** $\operatorname{dmg}(C_4) = 1 < 2 = \operatorname{zdmg}(C_4)$ and $\gamma_c(C_4) = 2$, violating Theorem 1 and Theorem 2.
- **$C_5$ ($n = 5$):** $\operatorname{dmg}(C_5) = 2 < 5 = \operatorname{zdmg}(C_5)$ and $\gamma_c(C_5) = 3$, violating Theorem 1 and giving $\operatorname{zdmg}(C_5) = 5 > 2 = \gamma_c(C_5) - 1$.
- **$K_{2,3}$ ($n = 5$):** $\operatorname{dmg}(K_{2,3}) = 1 < 3 = \operatorname{zdmg}(K_{2,3})$ and $\gamma_c(K_{2,3}) = 2$, violating both Theorem 1 and Theorem 2.
