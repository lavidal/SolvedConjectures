# Proof of Certified Upper Bound $C < 61.92$ and Structural Results for 3D Unit-Cube Cubic TSP

## 1. Problem Statement (`arXiv:2611.03403`, Section 4)

For a finite point set $X = \{x_1, \dots, x_n\} \subset [0, 1]^3$ ($n \ge 2$) and a cyclic ordering (Hamiltonian tour) $H$ of $X$ with edges $e_1, \dots, e_n$, define the cubic tour cost
$$S_3(H) := \sum_{e \in H} |e|^3,$$
where $|u - v| = \|u - v\|_2$ denotes the Euclidean distance. Let
$$C := \sup_{\substack{X \subset [0,1]^3 \\ 2 \le |X| < \infty}} \min_{H} S_3(H).$$
In `arXiv:2611.03403` (Section 4, Question of Alexey Gordeev, Nov 2, 2026), Gordeev asks for the minimal constant $C$ (and specifically whether $C = 2^{7/2} = 8\sqrt{2} \approx 11.3137085$, attained by $4$ alternating vertices of $[0,1]^3$ per Balogh–Clemen–Dumitrescu 2024).

The best previously published upper bound on $C$ is due to Gordeev (`arXiv:2603.22010`, Theorem 1.5(a) with $k = 3, t = 1$), giving
$$C \le 2(2t+1)\left(1 + \frac{1}{t}\right)^{3/2} 3^{3/2}\Big|_{t=1} = 36\sqrt{6} \approx 88.18163.$$

---

## 2. Main Result: Certified Upper Bound $C < 61.92$

**Theorem 1 (Improved General Upper Bound).** *For every finite point set $X \subset [0, 1]^3$ with $|X| \ge 2$, there exists a Hamiltonian cycle $H$ on $X$ such that*
$$S_3(H) = \sum_{e \in H} |e|^3 \le \frac{2321939220567163}{37500000000000} \approx 61.918379 < 62.$$
*In particular, $C \le 61.91838$, improving Gordeev's $36\sqrt{6} \approx 88.18163$ by $29.8\%$.*

### 2.1 Self-Contained $3$-Fold Ball Packing Lemma ($\alpha = 1/\sqrt{8}$)

By translating $[0, 1]^3$ by $(-1/2, -1/2, -1/2)$, we assume throughout that $X \subset [-1/2, 1/2]^3$. Choose a Hamiltonian cycle $H$ on $X$ minimizing the quadratic cost $S_2(H) := \sum_{e \in H} |e|^2$. For each edge $e = ab \in H$, let $m_e := \frac{a + b}{2}$ be its midpoint and let $B_{\alpha}^e := \{x \in \mathbb{R}^3 : |x - m_e| < \alpha |e|\}$ be the open Euclidean ball of radius $\alpha |e|$ centered at $m_e$.

*(Note: For $n = 2$, $H$ consists of a single pair repeated twice, so $S_3(H) = 2|x_1 - x_2|^3 \le 2(\sqrt{3})^3 = 6\sqrt{3} < 10.4 < 61.91838$. Thus we assume $n \ge 3$ below so that $H$ is a simple cycle of $n$ distinct undirected edges.)*

**Lemma 1 (Bimedian identity).** *For any $a, b, c, d \in \mathbb{R}^3$,*
$$\left|\frac{a+b}{2} - \frac{c+d}{2}\right|^2 = \frac{|a-c|^2 + |b-d|^2 + |a-d|^2 + |b-c|^2 - |a-b|^2 - |c-d|^2}{4}.$$

*Proof.* Expanding $|u - v|^2 = |u|^2 + |v|^2 - 2\langle u, v\rangle$, both sides equal
$$\frac{|a|^2+|b|^2+|c|^2+|d|^2}{4} + \frac{\langle a,b\rangle + \langle c,d\rangle - \langle a,c\rangle - \langle b,d\rangle - \langle a,d\rangle - \langle b,c\rangle}{2}. \quad \square$$

**Lemma 2 (Gordeev's 4-edge inequality, `arXiv:2603.22010`, Lemma 4.1).** *Let $H$ be an $S_2$-minimal Hamiltonian cycle on $X \subset \mathbb{R}^3$. For any four distinct edges $e_1, e_2, e_3, e_4 \in H$ appearing in that cyclic order along $H$,*
$$|m_{e_1} - m_{e_3}|^2 + |m_{e_2} - m_{e_4}|^2 \ge \frac{|e_1|^2 + |e_2|^2 + |e_3|^2 + |e_4|^2}{4}.$$

*Proof.* Write $e_i = a_i b_i$ oriented consistently along $H$ so that $H = F \cup P_{b_1 a_2} \cup P_{b_2 a_3} \cup P_{b_3 a_4} \cup P_{b_4 a_1}$, where $F = \{e_1, e_2, e_3, e_4\}$ and $P_{uv}$ are vertex-disjoint (possibly empty) paths. Replacing $F$ with $F_1 := \{a_1 a_3, b_1 b_3, a_2 b_4, b_2 a_4\}$ or $F_2 := \{a_1 b_3, b_1 a_3, a_2 a_4, b_2 b_4\}$ yields valid Hamiltonian cycles $H_1 = (H \setminus F) \cup F_1$ and $H_2 = (H \setminus F) \cup F_2$ on $X$. By $S_2$-minimality of $H$, $S_2(F_1) \ge S_2(F)$ and $S_2(F_2) \ge S_2(F)$. Applying Lemma 1 to $(a_1, b_1, a_3, b_3)$ and $(a_2, b_2, a_4, b_4)$ and summing gives
$$|m_{e_1} - m_{e_3}|^2 + |m_{e_2} - m_{e_4}|^2 = \frac{S_2(F_1) + S_2(F_2) - S_2(F)}{4} \ge \frac{S_2(F)}{4} = \frac{|e_1|^2 + |e_2|^2 + |e_3|^2 + |e_4|^2}{4}. \quad \square$$

**Lemma 3 (3-fold packing at $\alpha = 1/\sqrt{8}$, `arXiv:2603.22010`, Proposition 4.3, $t = 1$).** *For any $S_2$-minimal Hamiltonian cycle $H$, the family $\mathfrak{B}_{1/\sqrt{8}}^H := \{B_{1/\sqrt{8}}^e : e \in H\}$ is a $3$-fold packing: every point $x \in \mathbb{R}^3$ belongs to at most $3$ open balls of $\mathfrak{B}_{1/\sqrt{8}}^H$.*

*Proof.* Suppose for contradiction that $x \in \mathbb{R}^3$ belongs to $4$ distinct balls $B_{1/\sqrt{8}}^{e_1}, \dots, B_{1/\sqrt{8}}^{e_4}$ with $e_1, e_2, e_3, e_4$ appearing in cyclic order along $H$. Then $|m_{e_j} - x|^2 < \frac{1}{8}|e_j|^2$ for $j = 1, 2, 3, 4$, so
$$\sum_{j=1}^4 |m_{e_j} - x|^2 < \frac{1}{8}\sum_{j=1}^4 |e_j|^2.$$
On the other hand, by the parallelogram identity $2|u|^2 + 2|v|^2 - |u - v|^2 = |u + v|^2 \ge 0$ applied to $(m_{e_1} - x, m_{e_3} - x)$ and $(m_{e_2} - x, m_{e_4} - x)$, followed by Lemma 2,
$$\sum_{j=1}^4 |m_{e_j} - x|^2 \ge \frac{|m_{e_1} - m_{e_3}|^2 + |m_{e_2} - m_{e_4}|^2}{2} \ge \frac{1}{8}\sum_{j=1}^4 |e_j|^2,$$
a contradiction. Thus $\sum_{e \in H} \mathbf{1}_{B_{1/\sqrt{8}}^e}(x) \le 3$ for all $x \in \mathbb{R}^3$. $\square$

---

### 2.2 Weighted Full-Ball Integral Bound

Gordeev's proof for $k = 3, t = 1$ cuts each ball $B_{1/\sqrt{8}}^e$ in half ($\widehat{B}_{1/\sqrt{8}}^e$) and encloses all half-balls in the circumscribed sphere $B_{\sqrt{3}/2}(0)$ of volume $\frac{\sqrt{3}\pi}{2} \approx 2.7207$, losing both $50\%$ of every ball's volume and the dead space between $[-1/2, 1/2]^3$ and $B_{\sqrt{3}/2}(0)$.

Instead, we integrate the **full** balls $B_{1/\sqrt{8}}^e$ against an explicit non-negative integrable weight function $w : \mathbb{R}^3 \to \mathbb{R}_{\ge 0}$:
$$w(x) := c_0 \,\mathbf{1}_{[-L_0, L_0]^3}(x) + c_1 \,\mathbf{1}_{[-L_1, L_1]^3 \cap B_{R_1}(0)}(x),$$
with rational parameters
$$c_0 = \frac{551}{100}, \quad c_1 = \frac{113}{25}, \quad L_0 = \frac{59}{100}, \quad L_1 = \frac{37}{50}, \quad R_1 = \frac{22}{25}.$$

**Proposition 1 (Weighted packing reduction).** *If for every pair of distinct points $a, b \in [-1/2, 1/2]^3$, with $m = \frac{a+b}{2}$ and $r = \frac{|a-b|}{\sqrt{8}}$, we have*
$$\int_{B_r(m)} w(x)\,dx \ge |a - b|^3 = 16\sqrt{2}\, r^3,$$
*then for every $S_2$-minimal Hamiltonian cycle $H$ on $X \subset [-1/2, 1/2]^3$ ($|X| \ge 3$),*
$$S_3(H) \le \sum_{e \in H} \int_{B_{1/\sqrt{8}}^e} w(x)\,dx = \int_{\mathbb{R}^3} \left(\sum_{e \in H} \mathbf{1}_{B_{1/\sqrt{8}}^e}(x)\right) w(x)\,dx \le 3 \int_{\mathbb{R}^3} w(x)\,dx.$$

*Proof.* Immediate from the hypothesis, linearity/Tonelli's theorem, and Lemma 3 ($\sum_{e \in H} \mathbf{1}_{B_{1/\sqrt{8}}^e}(x) \le 3$ everywhere). $\square$

---

### 2.3 Symmetry, Monotonicity, and Domain Reduction

Let $K_0 := [-L_0, L_0]^3$ and $K_1 := [-L_1, L_1]^3 \cap B_{R_1}(0)$. Both $K_0$ and $K_1$ are **unconditional** convex bodies (invariant under all coordinate reflections $x_i \mapsto -x_i$ and all coordinate permutations).

**Lemma 4 (Coordinate-wise monotonicity).** *For each $K \in \{K_0, K_1\}$, the intersection volume $V_K(m, r) := \operatorname{vol}(B_r(m) \cap K)$ is non-increasing in each $|m_i|$ ($i = 1, 2, 3$) and non-decreasing in $r > 0$.*

*Proof.* Non-decreasing in $r$ is trivial since $r \le r' \implies B_r(m) \subseteq B_{r'}(m)$. Fix $(m_2, m_3, r)$ and vary $m_1$. By Fubini's theorem,
$$V_K(m, r) = \iint_{\mathbb{R}^2} \operatorname{len}\!\left(\{x_1 : (x_1, x_2, x_3) \in K\} \cap \{x_1 : |x_1 - m_1| < h(x_2, x_3)\}\right) dx_2\,dx_3,$$
where $h(x_2, x_3) = \sqrt{\max(0, r^2 - (x_2 - m_2)^2 - (x_3 - m_3)^2)}$. Since $K$ is unconditional and convex, for every fixed $(x_2, x_3)$ the $x_1$-section $\{x_1 : (x_1, x_2, x_3) \in K\}$ is either empty or a centered closed/open interval $[-A, A]$ ($A \ge 0$). The intersection length $\operatorname{len}([-A, A] \cap (m_1 - h, m_1 + h))$ is a non-increasing function of $|m_1|$ for all $A, h \ge 0$. Integrating over $(x_2, x_3)$ proves monotonicity in $|m_1|$, and coordinate permutation symmetry gives monotonicity in $|m_2|$ and $|m_3|$. $\square$

By cube symmetry of $w$ and $[-1/2, 1/2]^3$, we may assume without loss of generality that
$$0 \le m_3 \le m_2 \le m_1 \le \frac{1}{2}.$$
Moreover, for any $a, b \in [-1/2, 1/2]^3$ with $\frac{a+b}{2} = m$, we have $|a_i - b_i| \le 1 - 2|m_i|$ for each $i \in \{1, 2, 3\}$, so
$$0 < r = \frac{|a - b|}{\sqrt{8}} \le r_{\max}(m) := \frac{1}{\sqrt{8}}\sqrt{(1 - 2m_1)^2 + (1 - 2m_2)^2 + (1 - 2m_3)^2}.$$

**Lemma 5 (Interior small-$r$ analytic bound).** *Let $\delta := L_0 - \frac{1}{2} = \frac{9}{100}$. Whenever $m_1 + r \le L_0$ (in particular, for all $0 < r \le \delta$ since $m_1 \le \frac{1}{2}$, and whenever $r \le L_0 - m_1$), we have $B_r(m) \subseteq K_0$, and*
$$\int_{B_r(m)} w(x)\,dx \ge c_0 \cdot \frac{4}{3}\pi r^3 > 16\sqrt{2}\, r^3.$$

*Proof.* Since $0 \le m_3 \le m_2 \le m_1$ and $m_1 + r \le L_0$, we have $r \le L_0 - m_1 \le L_0$, so for every $x \in B_r(m)$ and each coordinate $i \in \{1, 2, 3\}$, $-L_0 \le -r \le m_i - r < x_i < m_i + r \le m_1 + r \le L_0$, giving $B_r(m) \subseteq K_0$. Since $w \ge c_0$ on $K_0$,
$$\int_{B_r(m)} w(x)\,dx \ge \frac{4}{3}\pi c_0\, r^3.$$
Using the exact rational brackets $s_2^{\mathrm{hi}} = \frac{1414214}{1000000} > \sqrt{2}$ (verified by $(s_2^{\mathrm{hi}})^2 = \frac{2000001237796}{10^{12}} > 2$) and $\pi_{\mathrm{lo}} = \frac{3141592}{1000000} < \pi$ (verified via Machin's identity $\frac{\pi}{4} = 4\arctan\frac{1}{5} - \arctan\frac{1}{239}$), we have
$$c_0 = \frac{551}{100} = 5.51 > \frac{2121321}{392699} = \frac{12\,s_2^{\mathrm{hi}}}{\pi_{\mathrm{lo}}} > \frac{12\sqrt{2}}{\pi},$$
whence $\frac{4}{3}\pi c_0 > 16\sqrt{2}$. $\square$

---

### 2.4 Exact Monotone-Corner Branch-and-Bound Certification

It remains to verify $\int_{B_r(m)} w(x)\,dx \ge 16\sqrt{2}\, r^3$ on the compact $4$-dimensional domain
$$\mathcal{D} := \left\{(m_1, m_2, m_3, r) : 0 \le m_3 \le m_2 \le m_1 \le \frac{1}{2},\ \delta \le r \le r_{\max}(m),\ m_1 + r \ge L_0\right\}.$$

For any 4D box $B = [x_0, x_1] \times [y_0, y_1] \times [z_0, z_1] \times [r_0, r_1] \subset [0, 1/2]^3 \times [\delta, \lceil \sqrt{3/8} \rceil_Q]$ (where $\lceil \sqrt{3/8} \rceil_Q := r_{\max,\text{box}}(0,0,0)$):
1. If $x_1 < y_0$ or $y_1 < z_0$, $B$ has empty intersection with $\{m_3 \le m_2 \le m_1\}$ and is pruned.
2. On $B$, $r_{\max}(m) \le r_{\max,\text{box}} := \lceil \frac{1}{\sqrt{8}}\sqrt{(1-2x_0)^2 + (1-2y_0)^2 + (1-2z_0)^2} \rceil_{\text{rat}}$. Setting $r_1' := \min(r_1, r_{\max,\text{box}})$, if $r_0 > r_1'$ then $B \cap \mathcal{D} = \emptyset$.
3. If $x_1 + r_1' \le L_0$, every point in $B$ satisfies Lemma 5 and is pruned in $O(1)$.
4. Otherwise, by Lemma 4, for every $(m, r) \in B$,
   $$\int_{B_r(m)} w(x)\,dx \ge c_0 V_{K_0}((x_1, y_1, z_1), r_0) + c_1 V_{K_1}((x_1, y_1, z_1), r_0).$$
   We compute a **strict exact integer lower bound** on $V_K((x_1, y_1, z_1), r_0)$ using a $K \times K$ Riemann lower sum in $(y, z)$ with exact `math.isqrt` $x$-chord lengths (first with $K=10$, and if needed $K=26$), and compare against $\kappa_{\mathrm{ub}} (r_1')^3$ where $\kappa_{\mathrm{ub}} = 16 s_2^{\mathrm{hi}} > 16\sqrt{2}$.

Running this exact integer/rational branch-and-bound in `verify.py` (with scale $Q = 100 \cdot 2^{12} = 409600$, zero floating-point arithmetic) partitions $\mathcal{D}$ completely in **14,953 boxes** (2.73s) with **zero failures**.

### 2.5 Exact Integral Evaluation

Using $N = 120$ exact Riemann upper-sum grid cells on $[0, L_1]^2$, `lens_vol_ub` certifies $\operatorname{vol}(K_1) \le \text{vol}_{\mathrm{ub}}(K_1) \in \mathbb{Q}$, while $\operatorname{vol}(K_0) = 8 L_0^3 = \frac{1643032}{1000000}$. Multiplying by $3$ gives
$$C \le 3\left(c_0 \cdot 8 L_0^3 + c_1 \cdot \operatorname{vol}_{\mathrm{ub}}(K_1)\right) = \frac{2321939220567163}{37500000000000} \approx 61.918379 < 62.$$
This completes the proof of Theorem 1. $\square$

---

## 3. Exact Lower Bounds, Small-$n$ Results, and Multiplicity Obstruction

1. **Exact $n = 2, 3$ Bound ($6\sqrt{3} < 8\sqrt{2}$):**
   For $n = 2$, $S_3(H) = 2|x_1 - x_2|^3 \le 2(\sqrt{3})^3 = 6\sqrt{3}$. For $n = 3$, there is a unique cyclic tour, so $S_3(H) = |x_1 - x_2|^3 + |x_2 - x_3|^3 + |x_3 - x_1|^3$. Because $v \mapsto |v|^3$ is convex on $\mathbb{R}^3$, this sum is convex on $([0,1]^3)^3$ and attains its maximum on $\{0,1\}^3$. For three vertices in $\{0,1\}^3$, all pairwise distances are in $\{0, 1, \sqrt{2}, \sqrt{3}\}$: if two vertices coincide, the maximum is $2(\sqrt{3})^3 = 6\sqrt{3} \approx 10.3923$; if all three are distinct, exhaustive check in `verify.py` shows the maximum is $1 + 2\sqrt{2} + 3\sqrt{3} \approx 9.0246$. Hence $S_3(H) \le 6\sqrt{3} < 8\sqrt{2}$ for all $n \in \{2, 3\}$.

2. **Exact Cube-Vertex Enumeration ($k = 3 \dots 8$):**
   In `verify.py`, exhaustive exact rational enumeration over all $\binom{8}{k}$ subsets of $\{0, 1\}^3$ confirms:
   - $k = 4$: maximum $8\sqrt{2} = 2^{7/2} \in [11.313704, 11.313712]$ attained uniquely (up to symmetry) by the $4$ alternating vertices $\{(0,0,0), (0,1,1), (1,0,1), (1,1,0)\}$ (Balogh–Clemen–Dumitrescu 2024).
   - $k = 3, 5, 6, 7, 8$: maxima are strictly less than $8\sqrt{2}$ ($9.0246, 10.4853, 9.6569, 8.8284, 8.0000$, respectively).

3. **Multiplicity Obstruction at $\alpha = 1/2$:**
   A natural attempt to further sharpen Theorem 1 is to increase the ball radius factor from $\alpha = 1/\sqrt{8}$ to $\alpha = 1/2$ (note $x \in B_{1/2}^{ab} \iff \langle a - x, b - x \rangle < 0$). Gordeev (`arXiv:2603.22010`, Proposition A.1) proved multiplicity $M \le 3(k+1) = 12$ at $\alpha = 1/2$ in $\mathbb{R}^3$. In `verify.py`, an explicit $6$-point integer configuration in $\mathbb{R}^3$,
   $$\{(93, -37, -19),\, (-1, 10, -5),\, (-10, -8, -5),\, (-9, -7, -5),\, (0, -16, 100),\, (-1, 9, -5)\},$$
   has unique $S_2$-minimal tour cost $45430$ with **5** obtuse edges from the origin ($\langle u, v \rangle < 0$), proving rigorously that $\mathfrak{B}_{1/2}^H$ is not a $4$-fold packing in $\mathbb{R}^3$ ($M \ge 5$).

4. **Computational Search Context (Heuristic Only, Not Used in Certified Bounds):**
   Continuous Held-Karp and softmin L-BFGS-B optimization for $n = 4 \dots 10$ (with and without separation penalties) and 2-opt experiments up to $n = 100$ in $[0,1]^3$ found no configuration exceeding $2^{7/2} = 8\sqrt{2}$. Thus $C = 2^{7/2}$ remains plausible and open.
