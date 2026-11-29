# Exact Formula for the Zombie Damage Number of Cographs

**Target:** Conjecture 20 (`\label{conj:cograph}`) of Randy Davila, *The Zombie Damage Number of a Graph*, [`arXiv:2607.16382`](https://arxiv.org/abs/2607.16382) (July 2026).

> **Main Theorem (Resolution of Conjecture 20).** Let $G$ be a finite simple connected cograph ($P_4$-free graph) with no universal vertex, and let $H_1, \dots, H_t$ ($t \ge 2$) be its co-components, ordered so that $q(H_{(1)}) \le q(H_{(2)}) \le \dots \le q(H_{(t)})$, where $q(H) := n(H) - 1 - \Delta(H)$. Then
> $$\operatorname{zdmg}(G) = q(H_{(1)}) + q(H_{(2)}).$$

---

## 1. Preliminaries and Exact Game Rules

All graphs $G = (V, E)$ considered are finite and simple. We write $n(G) = |V(G)|$, $N_G(v)$ for the open neighborhood of $v$, $N_G[v] = N_G(v) \cup \{v\}$ for its closed neighborhood, and $\Delta(G) = \max_{v \in V(G)} |N_G(v)|$. A vertex $v$ is *universal* in $G$ if $N_G[v] = V(G)$ (equivalently, $\deg_G(v) = n(G) - 1$).

A graph $G$ is a *cograph* if it contains no induced path $P_4$ on four vertices. Equivalently, every induced subgraph of a cograph on at least two vertices is either disconnected (a disjoint union of connected cographs) or has a disconnected complement (a join of at least two co-components). A *co-component* of $G$ is the subgraph $G[X]$ induced by a connected component $X$ of $\overline{G}$. Distinct co-components $H_i, H_j$ are joined by all edges between $V(H_i)$ and $V(H_j)$, written $G = H_1 + \dots + H_t$. For any co-component $H$, define
$$q(H) := \min_{v \in V(H)} |V(H) \setminus N_H[v]| = n(H) - 1 - \Delta(H).$$

Following Definition 1 and Section 2 of Davila (`arXiv:2607.16382`), the *zombie damage game* on a connected graph $G$ proceeds as follows:
1. **Initial placement:** The zombie chooses $z_0 \in V(G)$; knowing $z_0$, the survivor chooses $s_0 \in V(G)$. (If $s_0 = z_0$, capture already holds with $0$ damage.)
2. **Rounds:** In each round $r \ge 1$, the zombie moves first from its current position $z$ to a neighbor $z' \in N_G(z)$ satisfying
   $$d_G(z', s) = d_G(z, s) - 1$$
   (the zombie cannot pass). If $z' = s$, capture occurs and the game ends. Otherwise ($z' \ne s$), the survivor survives the zombie move and next chooses $s' \in N_G[s]$ (passing $s' = s$ is permitted); upon completing this move from $s$ to $s'$, the vertex $s$ becomes *damaged*. (Note: stepping onto $z'$ is weakly dominated by passing $s \to s$, which is always legal, damages $s$, and produces at least as much future damage; every survivor strategy constructed in this paper maintains $s' \ne z'$ at every turn.)
3. **Payoff:** Repeated visits to an already-damaged vertex do not increase the score. The zombie minimizes and the survivor maximizes the total number of distinct damaged vertices; the minimax value is $\operatorname{zdmg}(G)$.

---

## 2. Structural Lemmas for Cographs

**Lemma 1 (Co-component structure and geodesics).** *Let $G$ be a connected cograph with no universal vertex.*
1. *$\overline{G}$ is disconnected with $t \ge 2$ components, giving co-components $H_1, \dots, H_t$ such that $G = H_1 + \dots + H_t$.*
2. *Each $H_i$ is a disconnected cograph with $n(H_i) \ge 2$ and $q(H_i) \ge 1$.*
3. *$\operatorname{diam}(G) = 2$. Specifically, for any distinct $z, s \in V(G)$:*
   - *$d_G(z, s) = 1$ if and only if $zs \in E(G)$ (which always holds when $z$ and $s$ lie in distinct co-components);*
   - *$d_G(z, s) = 2$ if and only if $z, s \in V(H_k)$ for the same co-component $H_k$ and $zs \notin E(H_k)$, in which case the set of legal zombie moves from $z$ toward $s$ is*
     $$N_G(z) \cap N_G(s) = \bigl(N_{H_k}(z) \cap N_{H_k}(s)\bigr) \cup \bigcup_{\ell \ne k} V(H_\ell).$$

*Proof.* Since $G$ has no universal vertex, $n(G) \ge 2$; since $G$ is a connected cograph, $\overline{G}$ must be disconnected, so $t \ge 2$. Every $H_i$ is an induced subgraph of $G$, hence a cograph. If $H_i$ were connected with $n(H_i) \ge 2$, then $\overline{H_i}$ would be disconnected, contradicting that $V(H_i)$ is a connected component of $\overline{G}$; if $n(H_i) = 1$, its unique vertex would be adjacent to all vertices in $\bigcup_{\ell \ne i} V(H_\ell) = V(G) \setminus V(H_i)$, making it universal in $G$. Thus each $H_i$ is disconnected, so $n(H_i) \ge 2$ and $\Delta(H_i) \le n(H_i) - 2$, yielding $q(H_i) = n(H_i) - 1 - \Delta(H_i) \ge 1$.

For (3), every pair of vertices in distinct co-components is adjacent, while any nonadjacent pair $z, s \in V(H_k)$ has every vertex of $V(H_\ell)$ ($\ell \ne k$) as a common neighbor, so $d_G(z, s) = 2$. A neighbor $z' \in N_G(z)$ has $d_G(z', s) = 1$ if and only if $z' \in N_G(s)$, giving $N_G(z) \cap N_G(s) = (N_{H_k}(z) \cap N_{H_k}(s)) \cup \bigcup_{\ell \ne k} V(H_\ell)$. $\square$

---

**Lemma 2 (Upper bound; Proposition 9 of Davila).** *Under the hypotheses of the Main Theorem,*
$$\operatorname{zdmg}(G) \le q(H_{(1)}) + q(H_{(2)}).$$

*Proof.* For $j \in \{1, 2\}$, choose $x_j \in V(H_{(j)})$ such that $|V(H_{(j)}) \setminus N_{H_{(j)}}[x_j]| = q(H_{(j)})$. Let the zombie start at $z_0 = x_1$. Whenever the zombie is at $x_j$ and the survivor is at $s \ne x_j$:
- If $x_j s \in E(G)$, then $d_G(x_j, s) = 1$ and the zombie moves to $s$, capturing the survivor before $s$ can be damaged.
- If $x_j s \notin E(G)$, then $s \in V(H_{(j)}) \setminus N_{H_{(j)}}[x_j]$ and $d_G(x_j, s) = 2$. Since $x_{3-j} \in V(H_{(3-j)})$ is adjacent to both $x_j$ and $s$, moving $x_j \to x_{3-j}$ is a legal zombie move ($d_G(x_{3-j}, s) = 1$).

By alternating along the edge $x_1 x_2$, any vertex damaged by the survivor must survive a zombie move to $x_1$ or $x_2$ and hence lie in $(V(H_{(1)}) \setminus N_{H_{(1)}}[x_1]) \cup (V(H_{(2)}) \setminus N_{H_{(2)}}[x_2])$, which has cardinality $q(H_{(1)}) + q(H_{(2)})$. $\square$

---

**Lemma 3 (Component degree bound).** *Let $H$ be a disconnected cograph, let $C$ be a connected component of $H$, and let $R := V(H) \setminus V(C)$ (so $|R| \ge 1$).*
1. *If $C$ has a universal vertex, then $q(H) \le |R|$.*
2. *If $C$ has no universal vertex, then $C$ is a connected universal-free cograph. Letting $A_1, \dots, A_m$ ($m \ge 2$) be the co-components of $C$ and $q_1(C) := \min_{1 \le j \le m} q(A_j)$, we have $\Delta(C) = |V(C)| - 1 - q_1(C)$ and*
   $$q(H) \le |R| + q_1(C).$$

*Proof.* Note $|R| \ge 1$ because $H$ is disconnected. Since $C$ is a connected component of $H$, $\Delta(H) \ge \Delta(C)$.
- If $C$ has a universal vertex, then $\Delta(C) = |V(C)| - 1$, so $q(H) = |V(H)| - 1 - \Delta(H) \le |V(H)| - |V(C)| = |R|$.
- If $C$ has no universal vertex, then $C$ is a connected universal-free cograph, so by Lemma 1 it has $m \ge 2$ co-components $A_1, \dots, A_m$. Any vertex $v \in V(A_j)$ is adjacent in $C$ to all vertices of $V(C) \setminus V(A_j)$, so $|V(C)| - 1 - \deg_C(v) = |V(A_j) \setminus N_{A_j}[v]|$. Minimizing over $v \in V(C)$ gives
  $$|V(C)| - 1 - \Delta(C) = \min_{1 \le j \le m} \min_{v \in V(A_j)} |V(A_j) \setminus N_{A_j}[v]| = \min_{1 \le j \le m} q(A_j) = q_1(C).$$
  Hence $q(H) = |V(H)| - 1 - \Delta(H) \le |V(H)| - 1 - \Delta(C) = |R| + q_1(C)$. $\square$

---

**Lemma 4 (Induced sub-game inside a component $C$).** *Let $G = H_1 + \dots + H_t$ ($t \ge 2$) be a connected universal-free cograph, let $C$ be a connected component of some $H_k$, and suppose $C$ has no universal vertex.*
1. *For any nonadjacent $z, s \in V(C)$, we have $d_C(z, s) = d_G(z, s) = 2$, and the legal zombie moves in $G$ from $z$ toward $s$ that lie in $V(C)$ are precisely $N_C(z) \cap N_C(s)$, i.e., the legal zombie moves from $z$ toward $s$ in $C$.*
2. *Every move of the survivor inside $C$ ($s \to s' \in N_C[s]$) is a legal survivor move in $G$.*
3. *If $z, s \in V(C)$ with $zs \notin E(C)$ and the zombie moves from $z$ to some $z' \notin V(C)$, then necessarily $z' \in V(H_\ell)$ for some $\ell \ne k$. In particular, $z' \ne s$, and $s$ is adjacent in $G$ to every vertex of $H_\ell$.*

*Proof.* By Lemma 1 applied to both $G$ and $C$, $\operatorname{diam}(G) = \operatorname{diam}(C) = 2$, so nonadjacent $z, s \in V(C)$ have $d_C(z, s) = d_G(z, s) = 2$, and $z' \in N_G(z) \cap V(C) = N_C(z)$ satisfies $d_G(z', s) = 1 \iff z's \in E(C) \iff d_C(z', s) = 1$. Part (2) is immediate since $C$ is an induced subgraph. For (3), $z \in V(C)$ has no neighbors in $V(H_k) \setminus V(C)$ because $C$ is a connected component of $H_k$, so any neighbor $z' \in N_G(z) \setminus V(C)$ lies in $V(G) \setminus V(H_k) = \bigcup_{\ell \ne k} V(H_\ell)$. Since distinct co-components are joined by all edges, $s \in V(H_k)$ is adjacent to every vertex of $H_\ell$ (and in particular $z' \ne s$). $\square$

---

## 3. Pre-Damaged Game and Mutual Induction

To prove the lower bound $\operatorname{zdmg}(G) \ge q(H_{(1)}) + q(H_{(2)})$, we introduce a *pre-damaged* variant of the zombie damage game. For a connected graph $X$ and a subset $D \subseteq V(X)$ of *pre-damaged* vertices, the game $(X, D)$ has the exact same rules and turn order as the zombie damage game on $X$, except that the vertices in $D$ are already counted as damaged at the start of play: the payoff is $|D \cup W|$, where $W$ is the set of vertices damaged during play (note $D$ is monotonically augmented as $D \mapsto D \cup \{u\}$ whenever the survivor occupies $u$, survives a zombie move, and completes a move from $u$). When $D = \emptyset$, $(X, \emptyset)$ is the ordinary zombie damage game on $X$.

For a connected universal-free cograph $G$ with co-components $H_1, \dots, H_t$ ($t \ge 2$) ordered $q(H_{(1)}) \le q(H_{(2)}) \le \dots \le q(H_{(t)})$, write
$$q_1(G) := q(H_{(1)}), \qquad q_2(G) := q(H_{(2)}), \qquad T(G) := q_1(G) + q_2(G).$$

We prove the following two statements simultaneously by strong induction on $n(G)$:

> **Theorem A($n$).** *For every connected universal-free cograph $G$ with $n(G) \le n$, every pre-damaged set $D \subseteq V(G)$, and every initial zombie vertex $z_0 \in V(G)$, there exist $s_0 \in V(G) \setminus N_G[z_0]$ and a non-self-capturing survivor strategy (never moving onto the zombie's current vertex) from $(z_0, s_0)$ in $(G, D)$ that guarantees a final damaged set of size at least $T(G) = q_1(G) + q_2(G)$.*

> **Theorem B($n$).** *For every connected universal-free cograph $G$ with $n(G) \le n$, every pre-damaged set $D \subseteq V(G)$ satisfying $|D| < q_1(G)$, and every initial zombie vertex $z_0 \in V(G)$, there exist an **undamaged** vertex $s_0 \in V(G) \setminus (N_G[z_0] \cup D)$ and a non-self-capturing survivor strategy from $(z_0, s_0)$ in $(G, D)$ that guarantees a final damaged set of size at least $2\, q_1(G) - |D|$.*

### Proof of Theorem A($n$) and Theorem B($n$)

For $n \le 3$, there are no connected universal-free cographs (by Lemma 1, $t \ge 2$ and $n(H_i) \ge 2$ imply $n(G) \ge 4$), so both statements hold vacuously. Let $n \ge 4$, assume Theorem A($m$) and Theorem B($m$) hold for all $m < n$, and let $G = H_1 + \dots + H_t$ ($t \ge 2$) be a connected universal-free cograph with $n(G) = n$.

#### Part 1: Proof of Theorem A($n$) for $G$ from Theorem B($n-1$)

Fix $D_0 \subseteq V(G)$ and $z_0 \in V(G)$. If $|D_0| \ge T(G)$, choose any $s_0 \in V(G) \setminus N_G[z_0]$ (which is nonempty since $z_0$ is not universal) and play arbitrarily without self-capture (e.g., passing); the damaged set already has size $\ge T(G)$.

Assume henceforth $|D_0| < T(G)$. We define a survivor strategy $\sigma_A$ on $(G, D_0)$ by specifying how the survivor responds whenever the zombie arrives at (or starts at) a vertex $z \in V(H_k)$ from outside $H_k$ (at $t=0$, we view $z_0 \in V(H_k)$ as such an entry), with current damaged set $D$ satisfying $|D| < T(G)$:

Let $C$ be the connected component of $H_k$ containing $z$, and let $R := V(H_k) \setminus V(C)$ (note $R \ne \emptyset$ since $H_k$ is disconnected). Let $D_k := D \cap V(H_k)$ and $D_C := D \cap V(C)$.

- **Rule 1 (Score in $R$):** If $R \setminus D \ne \emptyset$, choose any $s \in R \setminus D$.
  - *Effect:* Since $z \in V(C)$ and $s \in R$ lie in distinct connected components of $H_k$, they have no common neighbor in $H_k$. By Lemma 1(3), on the next move the zombie must move to some $z' \in V(H_\ell)$ ($\ell \ne k$), leaving $s$ undamaged by capture ($z' \ne s$). The survivor then moves from $s$ to the vertex $s' \in V(H_\ell) \setminus N_{H_\ell}[z']$ prescribed by $\sigma_A$ at $(z', D \cup \{s\})$ (legal since $s \in V(H_k)$ is adjacent to all of $H_\ell$). Upon completing this move, $s \notin D$ becomes damaged, so the damaged set strictly grows to $D' = D \cup \{s\}$ with $|D'| = |D| + 1$.

- **Rule 2 (Case $R \subseteq D$, so $|D_k| = |R| + |D_C|$):**
  - **Rule 2a (Enter $C$):** Suppose $|D_k| < q(H_k)$ AND
    $$|D \setminus V(C)| + 2\, q_1(C) - |D_C| \ge T(G).$$
    Let us check that Theorem B($|V(C)|$) applies to $(C, D_C)$: since $R \subseteq D_k$, we have $|R| \le |D_k| < q(H_k)$, so by Lemma 3(1), $C$ cannot have a universal vertex; hence by Lemma 3(2), $C$ is a connected universal-free cograph with $|V(C)| < n$ and $q(H_k) \le |R| + q_1(C)$. Consequently $|D_C| = |D_k| - |R| < q_1(C)$.

    By Theorem B($|V(C)|$), there exist an **undamaged** vertex $s^* \in V(C) \setminus (N_C[z] \cup D_C)$ and a non-self-capturing survivor strategy $\sigma_C$ in $(C, D_C)$ from $(z, s^*)$ guaranteeing at least $2\, q_1(C) - |D_C|$ total damaged vertices in $C$. The survivor chooses $s = s^*$ and plays according to $\sigma_C$ inside $C$ for as long as the zombie stays in $C$ (which is legal in $G$ by Lemma 4(1)–(2)):
    - *If the zombie remains in $C$ forever* (either capturing inside $C$ or playing infinitely inside $C$), then by Theorem B($|V(C)|$), the set of damaged vertices inside $C$ reaches size at least $2\, q_1(C) - |D_C|$ (and hence attains that size after finitely many rounds). Together with $D \setminus V(C)$, the total damaged set in $G$ reaches size at least $|D \setminus V(C)| + 2\, q_1(C) - |D_C| \ge T(G)$.
    - *If the zombie leaves $C$ after $r \ge 0$ completed rounds inside $C$* (moving from $z_r \in V(C)$ to $z' \notin V(C)$ while the survivor is at $s_r \in V(C)$), note first that $z_r \ne s_r$ because $\sigma_C$ is non-self-capturing and capture has not occurred. Moreover, $z_r s_r \notin E(C)$, since $z_r s_r \in E(C)$ would give $d_G(z_r, s_r) = 1$ and force the zombie's move to be $z_r \to s_r \in V(C)$, contradicting $z' \notin V(C)$. Thus Lemma 4(3) applies and gives $z' \in V(H_\ell)$ for some $\ell \ne k$, $z' \ne s_r$, and $s_r$ adjacent to all of $H_\ell$. Notice that if $r = 0$ ($s_r = s^*$), then $s^*$ survives $z'$ and gets damaged upon leaving $s^*$; if $r \ge 1$, then $s^*$ was already damaged on the first survivor move inside $C$. Letting $D_{\mathrm{cur}}$ be the damaged set in $G$ immediately prior to the survivor's move out of $s_r$, the completed move $s_r \to s'$ updates the damaged set to $D' := D_{\mathrm{cur}} \cup \{s_r\} \supseteq D \cup \{s^*\}$ (so $|D'| \ge |D| + 1$ since $s^* \notin D$). If $|D'| \ge T(G)$, the survivor moves to any nonneighbor $s' \in V(H_\ell) \setminus N_{H_\ell}[z']$ and plays arbitrarily thereafter (avoiding self-capture, e.g., passing); otherwise $|D'| < T(G)$, and the survivor moves to the vertex $s' \in V(H_\ell) \setminus N_{H_\ell}[z']$ prescribed by $\sigma_A$ at $(z', D')$.

  - **Rule 2b (Bounce on $R$):** Otherwise (either $|D_k| \ge q(H_k)$, or $|D_k| < q(H_k)$ and $|D \setminus V(C)| + 2\, q_1(C) - |D_C| < T(G)$), choose any $s \in R$ (possible since $R \ne \emptyset$).
    - *Effect:* As in Rule 1, $z \in V(C)$ and $s \in R$ have no common neighbor in $H_k$, so the zombie must move to some $z' \in V(H_\ell)$ ($\ell \ne k$), and the survivor moves from $s$ to the vertex prescribed by $\sigma_A$ at $(z', D')$ (with $D' = D$ since $s \in R \subseteq D$).

**Proof that Rule 2b cannot occur twice consecutively (no infinite bouncing):**
Suppose for contradiction that for a fixed damaged set $D$ with $|D| < T(G)$, Rule 2b applies at two positions $z_1 \in C_1 \subset H_{k_1}$ and $z_2 \in C_2 \subset H_{k_2}$ in **distinct** co-components $H_{k_1} \ne H_{k_2}$ (with $R_i = V(H_{k_i}) \setminus V(C_i) \subseteq D_{k_i} = D \cap V(H_{k_i})$ and $D_{C_i} = D \cap V(C_i)$ for $i \in \{1, 2\}$). Each $H_{k_i}$ satisfies either (i) $|D_{k_i}| \ge q(H_{k_i})$ or (ii) $|D_{k_i}| < q(H_{k_i})$ and $|D \setminus V(C_i)| + 2\, q_1(C_i) - |D_{C_i}| < T(G)$.
- *Both satisfy (i):* Then $|D| \ge |D_{k_1}| + |D_{k_2}| \ge q(H_{k_1}) + q(H_{k_2}) \ge q_1(G) + q_2(G) = T(G)$, contradicting $|D| < T(G)$.
- *One satisfies (i) and the other satisfies (ii):* Without loss of generality, $|D_{k_1}| \ge q(H_{k_1})$ and $H_{k_2}$ satisfies (ii). As noted in Rule 2a, $R_2 \subseteq D_{k_2}$ and $|D_{k_2}| < q(H_{k_2})$ imply $C_2$ has no universal vertex, $q(H_{k_2}) \le |R_2| + q_1(C_2)$, and $|D_{C_2}| < q_1(C_2)$. Since $|D \setminus V(C_2)| \ge |D_{k_1}| + |R_2| \ge q(H_{k_1}) + |R_2|$, we obtain
  $$|D \setminus V(C_2)| + 2\, q_1(C_2) - |D_{C_2}| \ge q(H_{k_1}) + |R_2| + q_1(C_2) + \bigl(q_1(C_2) - |D_{C_2}|\bigr) \ge q(H_{k_1}) + q(H_{k_2}) + 1 > T(G),$$
  contradicting (ii) for $H_{k_2}$.
- *Both satisfy (ii):* Then for each $i \in \{1, 2\}$, $C_i$ has no universal vertex and $q(H_{k_i}) \le |R_i| + q_1(C_i)$. Moreover, $|D \setminus V(C_1)| \ge |R_1| + |D_{k_2}| = |R_1| + |R_2| + |D_{C_2}|$ and $|D \setminus V(C_2)| \ge |R_2| + |D_{k_1}| = |R_1| + |R_2| + |D_{C_1}|$. Adding the two strict inequalities from (ii) gives
  $$2\, T(G) > \bigl(|D \setminus V(C_1)| + 2\, q_1(C_1) - |D_{C_1}|\bigr) + \bigl(|D \setminus V(C_2)| + 2\, q_1(C_2) - |D_{C_2}|\bigr)$$
  $$\ge 2\bigl(|R_1| + q_1(C_1) + |R_2| + q_1(C_2)\bigr) \ge 2\bigl(q(H_{k_1}) + q(H_{k_2})\bigr) \ge 2\, T(G),$$
  a contradiction.

Therefore, whenever Rule 2b fires in $H_k$ and forces the zombie into $H_\ell$ ($\ell \ne k$), Rule 2b cannot fire at $(z', D)$ in $H_\ell$. Thus at $(z', D)$ either Rule 1 fires (strictly increasing $|D|$ by $1$) or Rule 2a fires (either staying in $C_\ell$ forever and reaching $\ge T(G)$, or exiting $C_\ell$ with $|D|$ strictly increased by $\ge 1$). Since $|D|$ starts at $|D_0| < T(G)$ and can strictly increase at most $T(G) - |D_0|$ times before reaching $T(G)$, the damaged set reaches size at least $T(G)$ in all cases. (Once $|D| \ge T(G)$, the survivor plays arbitrarily without self-capture, e.g., passing; the total damaged set remains $\ge T(G)$.) This completes the proof of Theorem A($n$). $\square$

---

#### Part 2: Proof of Theorem B($n$) for $G$ from Theorem A($n$) and Theorem B($n-1$)

Fix $D \subseteq V(G)$ with $|D| < q_1(G)$ and $z_0 \in V(G)$. Suppose $z_0 \in V(C) \subseteq V(H_k)$, where $C$ is a connected component of $H_k$, and let $R := V(H_k) \setminus V(C)$ ($R \ne \emptyset$). Let $D_k := D \cap V(H_k)$ and $D_C := D \cap V(C)$.

- **Case 1 ($R \setminus D \ne \emptyset$):** Choose any undamaged $s_0 \in R \setminus D \subseteq V(G) \setminus (N_G[z_0] \cup D)$.
  Since $z_0 \in V(C)$ and $s_0 \in R$ lie in distinct connected components of $H_k$, the zombie's first move must go to some $z_1 \in V(H_\ell)$ ($\ell \ne k$), with $z_1 \ne s_0$. The survivor moves from $s_0$ to the initial vertex $s_1 \in V(H_\ell) \setminus N_{H_\ell}[z_1]$ given by Theorem A($n$) for $(G, D \cup \{s_0\}, z_1)$ (legal since $s_0 \in V(H_k)$ is adjacent to all of $H_\ell$). Completing $s_0 \to s_1$ damages $s_0$, updating the damaged set to $D' = D \cup \{s_0\}$. By Theorem A($n$), the final damaged set has size at least $T(G) = q_1(G) + q_2(G) \ge 2\, q_1(G) \ge 2\, q_1(G) - |D|$.

- **Case 2 ($R \subseteq D$):** Since $|R| \le |D_k| \le |D| < q_1(G) \le q(H_k)$, Lemma 3(1) implies $C$ has no universal vertex, and Lemma 3(2) gives $q(H_k) \le |R| + q_1(C)$. Thus $|D_C| = |D_k| - |R| < q(H_k) - |R| \le q_1(C)$, and $|V(C)| < n$.

  By Theorem B($|V(C)|$) applied to $(C, D_C, z_0)$, there exist an **undamaged** vertex $s_0 \in V(C) \setminus (N_C[z_0] \cup D_C) \subseteq V(G) \setminus (N_G[z_0] \cup D)$ and a non-self-capturing survivor strategy $\sigma_C$ in $(C, D_C)$ guaranteeing at least $2\, q_1(C) - |D_C|$ total damaged vertices in $C$. The survivor starts at $s_0$ and follows $\sigma_C$ while the zombie remains in $C$ (legal by Lemma 4(1)–(2)):
  - *If the zombie stays in $C$ forever,* the final damaged set in $G$ has size at least $|D \setminus V(C)| + 2\, q_1(C) - |D_C|$. Writing $d_{\text{out}} := |D \setminus V(H_k)| \ge 0$, we have $|D| = d_{\text{out}} + |R| + |D_C|$ and $|D \setminus V(C)| = d_{\text{out}} + |R|$, so
    $$|D \setminus V(C)| + 2\, q_1(C) - |D_C| = d_{\text{out}} + |R| + 2\, q_1(C) - \bigl(|D| - d_{\text{out}} - |R|\bigr)$$
    $$= 2\bigl(|R| + q_1(C)\bigr) - |D| + 2\, d_{\text{out}} \ge 2\, q(H_k) - |D| \ge 2\, q_1(G) - |D|.$$
  - *If the zombie leaves $C$ after $r \ge 0$ completed rounds inside $C$* (moving from $z_r \in V(C)$ to $z' \notin V(C)$ while the survivor is at $s_r \in V(C)$), then as in Rule 2a, $z_r \ne s_r$ and $z_r s_r \notin E(C)$ (else $d_G(z_r, s_r) = 1$ would force the zombie to move to $s_r \in V(C)$), so Lemma 4(3) gives $z' \in V(H_\ell)$ ($\ell \ne k$), $z' \ne s_r$, and $s_r$ adjacent to all of $H_\ell$. As in Rule 2a, $s_0 \notin D$ is damaged either upon completing the first move inside $C$ (if $r \ge 1$) or upon leaving $s_0$ (if $r = 0$). Letting $D_{\mathrm{cur}}$ be the damaged set in $G$ immediately prior to leaving $s_r$, completing the move $s_r \to s'$ updates the damaged set to $D' := D_{\mathrm{cur}} \cup \{s_r\} \supseteq D \cup \{s_0\}$. Choosing $s' \in V(H_\ell) \setminus N_{H_\ell}[z']$ and playing thereafter according to Theorem A($n$) for $(G, D', z')$ guarantees a final damaged set of size at least $T(G) = q_1(G) + q_2(G) \ge 2\, q_1(G) \ge 2\, q_1(G) - |D|$.

This completes the proof of Theorem B($n$), and hence the induction. $\square$

---

## 4. Resolution of Conjecture 20 and Sharpness Remarks

**Proof of the Main Theorem.** Let $G$ be a finite simple connected cograph with no universal vertex and co-components $H_1, \dots, H_t$ ($t \ge 2$). By Lemma 2 (Proposition 9 of Davila), $\operatorname{zdmg}(G) \le q(H_{(1)}) + q(H_{(2)})$. Conversely, applying Theorem A($n(G)$) with $D = \emptyset$ shows that for every initial zombie vertex $z_0 \in V(G)$, the survivor can guarantee at least $q(H_{(1)}) + q(H_{(2)})$ damaged vertices. Hence $\operatorname{zdmg}(G) \ge q(H_{(1)}) + q(H_{(2)})$, and equality holds. $\blacksquare$

### Necessity of the $P_4$-free (cograph) hypothesis

As remarked in `arXiv:2607.16382`, the $P_4$-free assumption cannot be omitted even when $\overline{G}$ is disconnected and every co-component is disconnected:
1. **$P_4 + P_4$ ($n = 8$):** The complement of $P_4$ is $P_4$ (connected), so $G = P_4 + P_4$ has two co-components $H_1 \cong H_2 \cong P_4$ with $q(H_1) = q(H_2) = 4 - 1 - 2 = 1$, giving $q(H_{(1)}) + q(H_{(2)}) = 2$. Yet if the zombie starts at a degree-$2$ vertex $1$ of $H_1 = \{0\text{-}1\text{-}2\text{-}3\}$, the survivor must start in $H_1 \setminus N_{H_1}[1] = \{3\}$; the zombie then moves to the internal common neighbor $2 \in H_1$, whose sole nonneighbor in $H_1$ is $0 \notin N_{H_1}[3]$. The survivor cannot leave $\{3\}$ safely and is captured after damaging only $1$ vertex, so $\operatorname{zdmg}(P_4 + P_4) = 1 < 2$.
2. **$(P_4 \cup K_1) + (P_4 \cup K_1)$ ($n = 10$):** Here both co-components are disconnected with $q(P_4 \cup K_1) = 5 - 1 - 2 = 2$, so Proposition 9 gives $q(H_{(1)}) + q(H_{(2)}) = 4$, while exact minimax computation yields $\operatorname{zdmg}(G) = 3 < 4$.
