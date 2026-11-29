# Disproof of Cieliebak–Cieliebak's Product Metric Covering Conjecture and General $(2, 2)$ Bound

## Problem Statement

For a metric space $(X, d)$ and a radius $r > 0$, define the covering number
$$\operatorname{cov}(X, d, r) := \inf\bigl\{n \in \mathbb{N} \mid X \text{ can be covered by } n \text{ closed } r\text{-balls}\bigr\}.$$
On the product $X \times Y$ of metric spaces $(X, d_X)$ and $(Y, d_Y)$, consider the $\ell_1$-sum metric
$$d_1\bigl((x_1, y_1), (x_2, y_2)\bigr) := d_X(x_1, x_2) + d_Y(y_1, y_2).$$

> **Conjecture 1.1 (Kai & Milan Cieliebak, `arXiv:2611.15599`, 11 Nov 2026):** For all metric spaces $(X, d_X)$, $(Y, d_Y)$ and every radius $r > 0$,
> $$\operatorname{cov}(X \times Y, d_1, r) \ge \operatorname{cov}(X, d_X, r)\,\operatorname{cov}(Y, d_Y, r).$$

**Resolution:** We **disprove** Conjecture 1.1 via an explicit minimal $4 \times 7$ circle-subset counterexample (Theorem 1), establish minimality of its size $(4, 7)$ for $(2, 3) \to 5$ (Theorem 2), give a strict-margin / compact 1-manifold variant and a ratio-$3/4$ counterexample (Theorem 3), and **prove** the general $(2, 2)$ lower bound $\operatorname{cov}(X, r) \ge 2 \land \operatorname{cov}(Y, r) \ge 2 \implies \operatorname{cov}(X \times Y, d_1, r) \ge 4$ for all metric spaces (Theorem 4), answering the question raised in Section 3 of `arXiv:2611.15599`.

---

## Theorem 1 (Minimal Circle-Subset Counterexample to Conjecture 1.1)

Equip $\mathbb{R}/L\mathbb{Z}$ with its standard circle arc-length metric $d_L(a, b) := \min(|a - b|_L, L - |a - b|_L)$, where $|t|_L \in [0, L)$ denotes the unique representative of $t \bmod L$ in $[0, L)$. Let
$$X_4 := \{0, 2, 6, 8\} \subset \mathbb{R}/12\mathbb{Z}, \qquad Y_7 := \{0, 3, 8, 9, 14, 15, 20\} \subset \mathbb{R}/23\mathbb{Z},$$
with the induced metrics $d_X := d_{12}|_{X_4}$ and $d_Y := d_{23}|_{Y_7}$, and set $r = 5$ (equivalently, rescale both metrics by $1/5$ to set $r = 1$). Then:
1. $\operatorname{cov}(X_4, d_X, 5) = 2$,
2. $\operatorname{cov}(Y_7, d_Y, 5) = 3$,
3. $\operatorname{cov}(X_4 \times Y_7, d_1, 5) = 5 < 6 = \operatorname{cov}(X_4, d_X, 5)\,\operatorname{cov}(Y_7, d_Y, 5)$.

### Proof

**(1) $\operatorname{cov}(X_4, d_X, 5) = 2$:**  
The pairwise distances in $X_4$ are $d_X(0, 2) = d_X(6, 8) = 2$, $d_X(0, 8) = d_X(2, 6) = 4$, and $d_X(0, 6) = d_X(2, 8) = 6$. Since every point $x \in X_4$ has a unique antipode at distance $6 > 5$, no single closed $5$-ball covers $X_4$, so $\operatorname{cov}(X_4, 5) \ge 2$. Conversely, the two balls $B_{X_4}(0, 5) = \{0, 2, 8\}$ and $B_{X_4}(2, 5) = \{0, 2, 6\}$ cover $X_4$, so $\operatorname{cov}(X_4, 5) = 2$.

**(2) $\operatorname{cov}(Y_7, d_Y, 5) = 3$:**  
Note that $Y_7$ is invariant under $t \mapsto -t \pmod{23}$: $Y_7 = \{0, \pm 3, \pm 8, \pm 9\} \pmod{23}$. In $Y_7$, the closed $5$-balls are:
- $B(0, 5) = \{0, 3, 20\}$,
- $B(3, 5) = \{0, 3, 8\}$,
- $B(8, 5) = \{3, 8, 9\}$,
- $B(9, 5) = \{8, 9, 14\}$,
- $B(14, 5) = \{9, 14, 15\}$,
- $B(15, 5) = \{14, 15, 20\}$,
- $B(20, 5) = \{15, 20, 0\}$.

Every closed $5$-ball has cardinality $3$. Since $|Y_7| = 7 > 2 \cdot 3 = 6$, no union of two $5$-balls can cover $Y_7$, giving $\operatorname{cov}(Y_7, 5) \ge 3$. Conversely, $B(3, 5) \cup B(14, 5) \cup B(20, 5) = \{0, 3, 8\} \cup \{9, 14, 15\} \cup \{15, 20, 0\} = Y_7$, so $\operatorname{cov}(Y_7, 5) = 3$.

**(3) $\operatorname{cov}(X_4 \times Y_7, d_1, 5) \le 5$ (and in fact $= 5$):**  
Consider the $5$ centers in $X_4 \times Y_7$:
$$c_1 = (0, 3),\quad c_2 = (0, 14),\quad c_3 = (6, 8),\quad c_4 = (8, 20),\quad c_5 = (2, 15).$$
We verify directly on each fiber $\{x\} \times Y_7$ ($x \in \{0, 2, 6, 8\}$) that every point $(x, y) \in X_4 \times Y_7$ lies within $d_1$-distance $\le 5$ of at least one $c_i$:

- **Fiber $x = 0$:**
  - $c_1 = (0, 3)$ has $d_X(0, 0) = 0$, covering $y \in B(3, 5) = \{0, 3, 8\}$;
  - $c_2 = (0, 14)$ has $d_X(0, 0) = 0$, covering $y \in B(14, 5) = \{9, 14, 15\}$;
  - $c_4 = (8, 20)$ has $d_X(0, 8) = 4$, covering $y = 20$ since $4 + d_Y(20, 20) = 4 \le 5$.
- **Fiber $x = 2$:**
  - $c_1 = (0, 3)$ has $d_X(2, 0) = 2$, covering $y \in \{0, 3\}$ since $d_Y(0, 3) = 3$ and $d_Y(3, 3) = 0$;
  - $c_3 = (6, 8)$ has $d_X(2, 6) = 4$, covering $y \in \{8, 9\}$ since $d_Y(8, 8) = 0$ and $d_Y(9, 8) = 1$;
  - $c_5 = (2, 15)$ has $d_X(2, 2) = 0$, covering $y \in B(15, 5) = \{14, 15, 20\}$.
- **Fiber $x = 6$:**
  - $c_3 = (6, 8)$ has $d_X(6, 6) = 0$, covering $y \in B(8, 5) = \{3, 8, 9\}$;
  - $c_4 = (8, 20)$ has $d_X(6, 8) = 2$, covering $y \in \{0, 20\}$ since $d_Y(0, 20) = 3$ and $d_Y(20, 20) = 0$;
  - $c_5 = (2, 15)$ has $d_X(6, 2) = 4$, covering $y \in \{14, 15\}$ since $d_Y(14, 15) = 1$ and $d_Y(15, 15) = 0$.
- **Fiber $x = 8$:**
  - $c_1 = (0, 3)$ has $d_X(8, 0) = 4$, covering $y = 3$;
  - $c_2 = (0, 14)$ has $d_X(8, 0) = 4$, covering $y = 14$;
  - $c_3 = (6, 8)$ has $d_X(8, 6) = 2$, covering $y \in \{8, 9\}$ since $d_Y(8, 8) = 0$ and $d_Y(9, 8) = 1$;
  - $c_4 = (8, 20)$ has $d_X(8, 8) = 0$, covering $y \in B(20, 5) = \{0, 15, 20\}$.

Hence $\operatorname{cov}(X_4 \times Y_7, d_1, 5) \le 5 < 6 = \operatorname{cov}(X_4, 5)\,\operatorname{cov}(Y_7, 5)$. Exhaustive check over all $\binom{28}{4} = 20{,}475$ subsets of cardinality $4$ in `verify.py` further confirms $\operatorname{cov}(X_4 \times Y_7, d_1, 5) = 5$. $\square$

---

## Theorem 2 (Minimality of $(|X|, |Y|) = (4, 7)$ for $(2, 3) \to 5$)

Among all metric spaces $(X, d_X), (Y, d_Y)$ and $r > 0$ with $\operatorname{cov}(X, r) \ge 2$, $\operatorname{cov}(Y, r) \ge 3$, and $\operatorname{cov}(X \times Y, d_1, r) \le 5$, the size $(|X|, |Y|) = (4, 7)$ is minimal componentwise (no counterexample exists with $|X| \le 4, |Y| \le 7$ and $(|X|, |Y|) \neq (4, 7)$) as well as in sum $|X| + |Y| = 11$ and product $|X||Y| = 28$ (no counterexample exists with $|X| \le 3$, $|Y| \le 3$, or $(|X|, |Y|) \in \{4,5,6\} \times \{4,5,6\}$; note $(7, 4)$ is not excluded for $(2,3)\to 5$, having the same sum $11$ and product $28$).

### Proof & Verification

1. **Lower bound $|X|, |Y| \ge 4$:** Every metric space $Z$ on $\le 3$ points embeds isometrically into a metric tree with positive edge lengths: for $|Z| = 3$ with pairwise distances $d_{12}, d_{13}, d_{23}$, let $\ell_1 = \frac{1}{2}(d_{12}+d_{13}-d_{23})$, $\ell_2 = \frac{1}{2}(d_{12}+d_{23}-d_{13})$, $\ell_3 = \frac{1}{2}(d_{13}+d_{23}-d_{12}) \ge 0$, embedding into a $3$-star if all $\ell_i > 0$ or a $2$-edge path tree if one $\ell_i = 0$ (matching `arXiv:2611.15599` §3). By `arXiv:2611.15599` Corollary 3.10 and Lemma 2.1(d), Conjecture 1.1 holds whenever either factor is a subset of a metric tree. Thus any counterexample satisfies $|X| \ge 4$ and $|Y| \ge 4$.
2. **Exclusion of all $9$ pairs in $\{4,5,6\} \times \{4,5,6\}$:** Exhaustive Z3 `QF_LRA` satisfiability checks over all non-isomorphic $5$-center placement patterns in `verify_minimality_z3.py` confirm `UNSAT` for every pair $(4,4), (4,5), (4,6), (5,4), (5,5), (5,6), (6,4), (6,5), (6,6)$. Moreover, Theorem 4 below excludes $(2, 2) \to 3$ for all metric spaces. $\square$

---

## Theorem 3 (Strict-Margin Variant, Positive-Measure Thickening, and Ratio $3/4$)

1. **Strict-margin $4 \times 7$ counterexample ($\varepsilon = 1/11$) and positive-measure $1$-manifolds:** Rescaling Theorem 1 by $2/11$ gives the circle subsets
   $$X := \tfrac{2}{11}X_4 = \left\{0, \tfrac{4}{11}, \tfrac{12}{11}, \tfrac{16}{11}\right\} \subset \mathbb{R}/\tfrac{24}{11}\mathbb{Z}, \qquad Y := \tfrac{2}{11}Y_7 = \left\{0, \tfrac{6}{11}, \tfrac{16}{11}, \tfrac{18}{11}, \tfrac{28}{11}, \tfrac{30}{11}, \tfrac{40}{11}\right\} \subset \mathbb{R}/\tfrac{46}{11}\mathbb{Z}$$
   at $r = 1$ (verified in `verify.py`). Every uncovered integer distance $\ge 6$ scales to $\ge 12/11 = 1 + 1/11$, and every covering $d_1$-distance $\le 5$ scales to $\le 10/11 = 1 - 1/11$. Because distinct points in $X$ and $Y$ are separated by at least $2/11$, thickening each point $z$ to the closed interval $[z - \delta, z + \delta]$ with $\delta = 1/33$ inside $\mathbb{R}/\tfrac{24}{11}\mathbb{Z}$ and $\mathbb{R}/\tfrac{46}{11}\mathbb{Z}$ (equipped with the induced circle metrics) yields disjoint unions of closed intervals $M_X, M_Y$ ($\operatorname{vol}(M) = \operatorname{vol}(\operatorname{int} M) > 0$) satisfying $\operatorname{cov}(M_X, 1) = 2$ (as $12/11 - \delta = 35/33 > 1$), $\operatorname{cov}(M_Y, 1) = 3$ (as $12/11 - \delta = 35/33 > 1$), and $\operatorname{cov}(M_X \times M_Y, d_1, 1) \le 5 < 6$ (as $10/11 + 2\delta = 32/33 < 1$).
2. **Ratio $3/4$ counterexample ($6 \times 10$):** There exist finite rational metric spaces $(X_6, Y_{10})$ (exact multiples of $1/52$, verified in `verify.py`) with $\operatorname{cov}(X_6, 1) = 2$, $\operatorname{cov}(Y_{10}, 1) = 4$, and $\operatorname{cov}(X_6 \times Y_{10}, d_1, 1) \le 6 < 8$, giving ratio $6/8 = 3/4$.
3. **Euclidean-rectangle hybrid ($4 \times 7$):** Taking $X = \{(0,0), (10,0), (10,24), (0,24)\} \subset (\mathbb{R}^2, \ell_2)$ (exact Pythagorean triple $10^2 + 24^2 = 26^2 > 25^2$) at $r = 25$ together with a $7$-point integer metric $Y$ gives $\operatorname{cov}(X, d_2, 25) = 2$, $\operatorname{cov}(Y, 25) = 3$, and $\operatorname{cov}(X \times Y, d_1, 25) \le 5$.

---

## Theorem 4 (General $(2, 2)$ Lower Bound — Answering the Question in §3 of `arXiv:2611.15599`)

For **all** metric spaces $(X, d_X), (Y, d_Y)$ and every $r \in \mathbb{R}$,
$$\operatorname{cov}(X, d_X, r) \ge 2 \;\wedge\; \operatorname{cov}(Y, d_Y, r) \ge 2 \implies \operatorname{cov}(X \times Y, d_1, r) \ge 4.$$

### Proof

Suppose for contradiction that $X \times Y$ is covered by a finite set $S$ of at most $3$ closed $r$-balls in $d_1$. Since $\operatorname{cov}(X, r) \ge 2$ and $\operatorname{cov}(Y, r) \ge 2$, $X$ and $Y$ are nonempty, so $S$ is nonempty and we may index $S$ (possibly with repetition if $|S| < 3$) by three centers $(x_i, y_i) \in X \times Y$ for $i \in \{0, 1, 2\}$.

Since $\operatorname{cov}(X, r) \ge 2$, for each $i \in \{0, 1, 2\}$ there exists $a_i \in X$ with $d_X(a_i, x_i) > r$. Since $\operatorname{cov}(Y, r) \ge 2$, for each $i \in \{0, 1, 2\}$ there exists $b_i \in Y$ with $d_Y(b_i, y_i) > r$.

For each $i \in \{0, 1, 2\}$:
- The point $(a_i, y_i)$ does not lie in the $r$-ball around $(x_i, y_i)$ because $d_1((a_i, y_i), (x_i, y_i)) = d_X(a_i, x_i) > r$. Hence $(a_i, y_i)$ lies in the $r$-ball around $(x_{q(i)}, y_{q(i)})$ for some $q(i) \neq i$:
  $$d_X(a_i, x_{q(i)}) + d_Y(y_i, y_{q(i)}) \le r < d_X(a_i, x_i) \le d_X(a_i, x_{q(i)}) + d_X(x_{q(i)}, x_i),$$
  which yields
  $$d_Y(y_i, y_{q(i)}) < d_X(x_i, x_{q(i)}).$$
- Symmetrically, $(x_i, b_i)$ does not lie in the $r$-ball around $(x_i, y_i)$, so it lies in the $r$-ball around $(x_{p(i)}, y_{p(i)})$ for some $p(i) \neq i$, yielding
  $$d_X(x_i, x_{p(i)}) < d_Y(y_i, y_{p(i)}).$$

Define two symmetric relations on $\{0, 1, 2\}$:
$$R(i, j) \iff d_Y(y_i, y_j) < d_X(x_i, x_j), \qquad B(i, j) \iff d_X(x_i, x_j) < d_Y(y_i, y_j).$$
Clearly $R(i, j)$ and $B(i, j)$ cannot both hold for any pair $(i, j)$, and $q(i) \neq p(i)$ for every $i \in \{0, 1, 2\}$. In particular, $\{q(0), p(0)\} = \{1, 2\}$; without loss of generality (swapping labels $1$ and $2$ if necessary), $q(0) = 1$ and $p(0) = 2$, so $R(0, 1)$ and $B(0, 2)$.
- Since $p(1) \in \{0, 2\}$ and $B(1, 0)$ would contradict $R(0, 1)$, we must have $p(1) = 2$, i.e., $B(1, 2)$.
- Now $q(2) \in \{0, 1\}$, so either $R(2, 0)$ (contradicting $B(0, 2)$) or $R(2, 1)$ (contradicting $B(1, 2)$).

This contradiction completes the proof. $\square$
