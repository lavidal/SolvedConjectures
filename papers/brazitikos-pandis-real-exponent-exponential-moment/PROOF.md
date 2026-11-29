# Complete Proof of the Brazitikos–Pandis Real-Exponent Exponential Moment Conjecture (`arXiv:2512.12254`, Conjecture 4.8)

## 1. Statement of the Main Theorem

Let $X_1, \dots, X_n$ be independent and identically distributed standard exponential random variables ($\mathrm{Exp}(1)$, with density $e^{-x}\mathbf{1}_{(0,\infty)}(x)$). For each integer $k \ge 1$ and real $q > 0$, define
$$\rho(k, q) := \mathbb{E}\!\left[\left(\frac{X_1 + \cdots + X_k}{\sqrt{k}}\right)^q\right] = \frac{\Gamma(k + q)}{\Gamma(k)\, k^{q/2}}.$$
*(Indeed, $X_1 + \cdots + X_k \sim \mathrm{Gamma}(k, 1)$ has density $\frac{x^{k-1} e^{-x}}{\Gamma(k)}\mathbf{1}_{(0,\infty)}(x)$, so $\mathbb{E}[(X_1+\cdots+X_k)^q] = \frac{\Gamma(k+q)}{\Gamma(k)}$.)*

**Theorem 1 (Resolution of Brazitikos–Pandis Conjecture 4.8).**  
*For every integer $n \ge 1$, every real $q > 0$, and all non-negative real numbers $a_1, \dots, a_n \ge 0$ satisfying $\sum_{i=1}^n a_i^2 = 1$,*
$$\mathbb{E}\!\left[\left(a_1 X_1 + \cdots + a_n X_n\right)^q\right] \ge \min\big\{\rho(1, q), \dots, \rho(n, q)\big\}.$$
*Moreover, equality holds if and only if $a = (a_1, \dots, a_n)$ is a permutation of*
$$\big(\underbrace{k^{-1/2}, \dots, k^{-1/2}}_{k}, \underbrace{0, \dots, 0}_{n - k}\big)$$
*for some $k \in \{1, \dots, n\}$ attaining $\min_{1 \le j \le n} \rho(j, q)$.*

---

## 2. Overview of the Proof

The proof splits cleanly into two complementary, completely self-contained parts:

1. **Low exponents ($0 < q \le 2$):** Direct elementary transfer inequalities (and Laplace–integral representations for non-integer $q$) show that $x \mapsto \mathbb{E}[(\sum_{i=1}^n \sqrt{x_i} X_i)^q]$ strictly decreases under two-coordinate concentration $(x_1, x_2) \mapsto (x_1 + x_2, 0)$ whenever $x_1 \ge x_2 > 0$. Consequently, the unique minimizers on the positive unit sphere $\mathbb{S}_+^{n-1} := \{a \in \mathbb{R}_{\ge 0}^n : \sum_{i=1}^n a_i^2 = 1\}$ are the coordinate basis vectors $e_j$, yielding the sharp bound $\rho(1, q) = \min\{\rho(1, q), \dots, \rho(n, q)\}$. *(Note: Brazitikos, Tang, and Tkocz [`arXiv:2602.03058`, Theorem 2] proved Schur-concavity for all $0 \le q \le 4$, which already implies the bound on $(0, 4]$; we include a self-contained elementary proof on $(0, 2]$ so that the entire proof of Theorem 1 requires no external results.)*
2. **Higher exponents ($q > 2$):** We proceed by induction on $n \ge 1$:
   - Any boundary minimizer ($a_j^* = 0$ for some $j$) reduces immediately to dimension $n - 1$.
   - For any interior local minimizer $a^* \in (0, \infty)^n \cap \mathbb{S}^{n-1}$:
     - **Lemma 3 (Two-Value Rigidity)** uses exponential integration by parts and strict convexity of $u \mapsto \mathbb{E}[(S_{a^*} + u \mathcal{E})^{q-1}] - u\,\mathbb{E}[S_{a^*}^q]$ on $(0, \infty)$ to prove that $\{a_1^*, \dots, a_n^*\}$ has size at most $2$.
     - **Lemma 4 (Spherical Second-Variation Exclusion)** computes the exact spherical second derivative along $e_i - e_j$ whenever $a_i^* = a_j^* = y < x$, showing it is strictly negative; thus the smaller weight $y$ can occur at most once, forcing $a^*$ to be either uniform $(n^{-1/2}, \dots, n^{-1/2})$ or a permutation of $(x, \dots, x, y)$ with $x > y > 0$.
     - **Lemma 5 (Exact Beta–Gamma ODE and Critical-Value Envelope)** expresses the resulting one-parameter family $H_{n,q}(t)$ ($t = x/y > 1$) via an exact Beta–Gamma integral $I_0(t)$ satisfying $(t-1)I_0'(t) + (n-1)I_0(t) = t^q$. This forces every critical value $H_{n,q}(t^*)$ on $(1, \infty)$ to equal an explicit elementary algebraic function $\Phi_{n,q}(t^*)$, whose logarithmic derivative factors with a quadratic numerator $Q(t) = -(n-1)t^2 + (q-2)t - 1$. A direct sign analysis of $Q(t)$ shows $\Phi_{n,q}(t) > \min\{\rho(n, q), \rho(n-1, q)\}$ strictly for all $t \in (1, \infty)$, ruling out any interior non-uniform global minimizer and completing both the inequality and the equality characterization.

---

## 3. Case $0 < q \le 2$ (Self-Contained Elementary Proof)

For $x = (x_1, \dots, x_n) \in \mathbb{R}_{\ge 0}^n$, set $M_q(x) := \mathbb{E}\!\left[\left(\sum_{j=1}^n \sqrt{x_j}\,X_j\right)^q\right]$, so that $\mathbb{E}[(\sum_{j=1}^n a_j X_j)^q] = M_q(a_1^2, \dots, a_n^2)$.

### Lemma 1 (Strict Concentration Monotonicity for $0 < q \le 2$)
*Let $0 < q \le 2$, $n \ge 2$, and $x = (x_1, \dots, x_n) \in \mathbb{R}_{\ge 0}^n$ with $x_1 \ge x_2 > 0$. Then*
$$M_q(x_1 + x_2, 0, x_3, \dots, x_n) < M_q(x_1, x_2, x_3, \dots, x_n).$$

*Proof.* We verify the four sub-regimes of $0 < q \le 2$:

1. **$q = 1$:** Since $x_1, x_2 > 0$, $\sqrt{x_1 + x_2} < \sqrt{x_1} + \sqrt{x_2}$, and $M_1(x) = \sum_{j=1}^n \sqrt{x_j}$, giving the strict inequality.
2. **$q = 2$:** By independence and $\mathbb{E}[X_j] = 1$, $\mathbb{E}[X_j^2] = 2$,
   $$M_2(x) = 2\sum_{j=1}^n x_j + \sum_{j \ne k} \sqrt{x_j x_k} = \sum_{j=1}^n x_j + \left(\sum_{j=1}^n \sqrt{x_j}\right)^2.$$
   Since $\sum x_j$ is preserved while $\sqrt{x_1 + x_2} < \sqrt{x_1} + \sqrt{x_2}$, $M_2$ strictly decreases.
3. **$0 < q < 1$:** For every $z > 0$, substituting $u = tz$ in $C_q := \int_0^\infty (1 - e^{-u}) u^{-q-1}\,du = \frac{\Gamma(1-q)}{q} \in (0, \infty)$ gives $z^q = C_q^{-1}\int_0^\infty (1 - e^{-tz}) t^{-q-1}\,dt$ (which also holds trivially at $z = 0$). By Tonelli's theorem and $\mathbb{E}[e^{-t\sqrt{x_j}X_j}] = (1 + t\sqrt{x_j})^{-1}$,
   $$M_q(x) = C_q^{-1} \int_0^\infty \left(1 - \prod_{j=1}^n \frac{1}{1 + t\sqrt{x_j}}\right) t^{-q-1}\,dt.$$
   Let $s := x_1 + x_2$. For any $t > 0$,
   $$(1 + t\sqrt{x_1})(1 + t\sqrt{x_2}) = 1 + t\sqrt{s + 2\sqrt{x_1 x_2}} + t^2\sqrt{x_1 x_2} > 1 + t\sqrt{s} = (1 + t\sqrt{s})(1 + t\sqrt{0}),$$
   since $x_1 x_2 > 0$. Thus $\prod_{j=1}^n (1 + t\sqrt{x_j})^{-1}$ strictly increases upon replacing $(x_1, x_2)$ by $(x_1 + x_2, 0)$ for every $t > 0$, so $M_q$ strictly decreases.
4. **$1 < q < 2$:** Since $e^{-u} - 1 + u > 0$ for all $u > 0$, with $e^{-u} - 1 + u \sim \frac{1}{2}u^2$ as $u \to 0^+$ and $\sim u$ as $u \to \infty$, the constant $C_q := \int_0^\infty (e^{-u} - 1 + u) u^{-q-1}\,du$ is finite and strictly positive, and scaling $u = tz$ yields $z^q = C_q^{-1}\int_0^\infty (e^{-tz} - 1 + tz) t^{-q-1}\,dt$ for all $z \ge 0$. By Tonelli's theorem,
   $$M_q(x) = C_q^{-1} \int_0^\infty F_1(t^2 x_1, \dots, t^2 x_n)\, t^{-q-1}\,dt, \qquad F_1(y) := \prod_{j=1}^n \frac{1}{1 + \sqrt{y_j}} - 1 + \sum_{j=1}^n \sqrt{y_j}.$$
   Fix $t > 0$ and consider the continuous path $x(s) := (x_1 + s, x_2 - s, x_3, \dots, x_n)$ for $s \in [0, x_2]$. On $(0, x_2)$, both $x_1 + s$ and $x_2 - s$ are strictly positive; setting $b_1(s) := t\sqrt{x_1 + s} > b_2(s) := t\sqrt{x_2 - s} > 0$ and $P(s) := \prod_{j=1}^n (1 + t\sqrt{x_j(s)})^{-1} \in (0, 1)$, we compute
   $$\frac{d}{ds} F_1(t^2 x(s)) = t^2 \left[\frac{-P(s)}{2 b_1(s)(1+b_1(s))} + \frac{P(s)}{2 b_2(s)(1+b_2(s))} + \frac{1}{2 b_1(s)} - \frac{1}{2 b_2(s)}\right]$$
   $$= \frac{t^2\big(b_2(s) - b_1(s)\big)}{2 b_1(s) b_2(s)} \left(1 - \frac{1 + b_1(s) + b_2(s)}{(1 + b_1(s))(1 + b_2(s))}\, P(s)\right) < 0,$$
   since $b_2(s) - b_1(s) < 0$, $\frac{1 + b_1 + b_2}{(1+b_1)(1+b_2)} < 1$, and $P(s) < 1$. By the Mean Value Theorem, $F_1(t^2 x(x_2)) < F_1(t^2 x(0))$ for every $t > 0$. Integrating against $C_q^{-1} t^{-q-1}\,dt$ yields $M_q(x_1 + x_2, 0, x_3, \dots, x_n) < M_q(x)$. $\square$

### Corollary 1 (Theorem 1 for $0 < q \le 2$)
*For all $n \ge 1$, $0 < q \le 2$, and $a \in \mathbb{S}_+^{n-1}$, $\mathbb{E}[(\sum_{i=1}^n a_i X_i)^q] \ge \rho(1, q) = \min_{1 \le k \le n} \rho(k, q)$, with equality if and only if $a$ is a coordinate basis vector $e_j$.*

*Proof.* Set $x_i := a_i^2$ ($\sum_{i=1}^n x_i = 1$). If $x$ has at least two positive coordinates, repeatedly applying Lemma 1 merges them one by one until a single coordinate equals $1$, strictly decreasing $M_q$ at each step; hence $M_q(x) > M_q(1, 0, \dots, 0) = \rho(1, q)$. In particular, for every $k \in \{2, \dots, n\}$, applying this to $a = (k^{-1/2}, \dots, k^{-1/2}, 0, \dots, 0)$ gives $\rho(k, q) > \rho(1, q)$, so $\min_{1 \le k \le n} \rho(k, q) = \rho(1, q)$ and equality holds iff $a = e_j$ for some $j$. $\square$

---

## 4. Case $q > 2$ (Critical-Point Rigidity, Spherical Hessian, and Beta–Gamma ODE)

Throughout this section, fix a real exponent $q > 2$ and define $F(a) := \mathbb{E}[S_a^q]$ for $a = (a_1, \dots, a_n) \in \mathbb{R}_{\ge 0}^n$, where $S_a := \sum_{j=1}^n a_j X_j$.

### Lemma 2 (Smoothness and Exponential Integration by Parts)
*(a) For every $n \ge 1$ and $q > 2$, $F \in C^2((0, \infty)^n)$ and partial derivatives of orders $1$ and $2$ commute with expectation.*  
*(b) Let $\Phi : [0, \infty) \to \mathbb{R}$ be $C^1$ with at most polynomial growth ($|\Phi(t)|, |\Phi'(t)| \le C(1 + t^m)$). For any non-negative random variable $Z$ with finite moments of all orders and independent $\mathcal{E}, \mathcal{E}' \sim \mathrm{Exp}(1)$,*
$$\mathbb{E}[\Phi(Z + u\mathcal{E})] = \mathbb{E}[\Phi(Z)] + u\,\mathbb{E}[\Phi'(Z + u\mathcal{E})] \qquad (u \in \mathbb{R}_{\ge 0}),$$
*and consequently for all $u, v \in \mathbb{R}_{\ge 0}$ with $u \ne v$,*
$$\frac{\mathbb{E}[\Phi(Z + u\mathcal{E})] - \mathbb{E}[\Phi(Z + v\mathcal{E}')]}{u - v} = \mathbb{E}[\Phi'(Z + u\mathcal{E} + v\mathcal{E}')].$$
*(c) For every $a \in (0, \infty)^n$ and $j, k \in \{1, \dots, n\}$ ($j \ne k$), letting $\mathcal{E}, \mathcal{E}' \sim \mathrm{Exp}(1)$ be independent of $S_a$,*
$$\frac{\partial F}{\partial a_j}(a) = q\,\mathbb{E}\big[(S_a + a_j \mathcal{E})^{q-1}\big],$$
$$\frac{\partial^2 F}{\partial a_j \partial a_k}(a) = q(q-1)\,\mathbb{E}\big[(S_a + a_j \mathcal{E} + a_k \mathcal{E}')^{q-2}\big],$$
$$\frac{\partial^2 F}{\partial a_j^2}(a) = 2q(q-1)\,\mathbb{E}\big[(S_a + a_j \mathcal{E} + a_j \mathcal{E}')^{q-2}\big].$$

*Proof.*  
(a) On any compact box $[c, C]^n \subset (0, \infty)^n$ ($0 < c \le C$), the function $t \mapsto t^q$ is $C^2$ on $[0, \infty)$ since $q > 2$, and the first- and second-order partial derivatives of $(\sum a_i x_i)^q$ are dominated on $\mathbb{R}_+^n$ by $q C^{q-1} x_j (\sum x_i)^{q-1}$ and $q(q-1) C^{q-2} x_j x_k (\sum x_i)^{q-2}$, both integrable against $e^{-\sum x_i}$ since $\sum x_i \sim \mathrm{Gamma}(n)$. Dominated convergence gives $F \in C^2((0, \infty)^n)$ and differentiation under the expectation.

(b) Conditioning on $Z$ and integrating by parts on $(0, \infty)$,
$$\mathbb{E}[\Phi(Z + u\mathcal{E})] = \mathbb{E}\!\left[\int_0^\infty \Phi(Z + ux) e^{-x}\,dx\right] = \mathbb{E}\!\left[\big[-e^{-x}\Phi(Z + ux)\big]_0^\infty + u\int_0^\infty \Phi'(Z + ux) e^{-x}\,dx\right] = \mathbb{E}[\Phi(Z)] + u\,\mathbb{E}[\Phi'(Z + u\mathcal{E})].$$
Applying this identity first with $(Z + u\mathcal{E}, v)$ and then with $(Z + v\mathcal{E}', u)$, and subtracting, cancels $\mathbb{E}[\Phi(Z + u\mathcal{E} + v\mathcal{E}')]$ and gives
$$\mathbb{E}[\Phi(Z + u\mathcal{E})] - \mathbb{E}[\Phi(Z + v\mathcal{E}')] = (u - v)\,\mathbb{E}[\Phi'(Z + u\mathcal{E} + v\mathcal{E}')].$$

(c) Write $S_a = S_{\hat{j}} + a_j X_j$ with $S_{\hat{j}} := \sum_{m \ne j} a_m X_m$ independent of $X_j$. Then $\frac{\partial F}{\partial a_j}(a) = q\,\mathbb{E}[(S_{\hat{j}} + a_j X_j)^{q-1} X_j]$. Since $x e^{-x}$ is the density of $\mathrm{Gamma}(2) \stackrel{d}{=} X_j + \mathcal{E}$, replacing $X_j$ by $X_j + \mathcal{E}$ inside the argument gives $q\,\mathbb{E}[(S_a + a_j \mathcal{E})^{q-1}]$. Likewise, for $j \ne k$, $\frac{\partial^2 F}{\partial a_j \partial a_k}(a) = q(q-1)\,\mathbb{E}[S_a^{q-2} X_j X_k]$ tilts both $X_j$ and $X_k$ to $\mathrm{Gamma}(2)$, giving $q(q-1)\,\mathbb{E}[(S_a + a_j\mathcal{E} + a_k\mathcal{E}')^{q-2}]$. For $j = k$, $\frac{\partial^2 F}{\partial a_j^2}(a) = q(q-1)\,\mathbb{E}[S_a^{q-2} X_j^2]$, and since $x^2 e^{-x} = 2 \cdot \frac{x^2}{2} e^{-x}$ where $\frac{x^2}{2} e^{-x}$ is the $\mathrm{Gamma}(3)$ density of $X_j + \mathcal{E} + \mathcal{E}'$, we obtain $2q(q-1)\,\mathbb{E}[(S_a + a_j\mathcal{E} + a_j\mathcal{E}')^{q-2}]$. $\square$

### Lemma 3 (Two-Value Rigidity at Interior Critical Points)
*Let $n \ge 2$, $q > 2$, and suppose $a^* \in (0, \infty)^n \cap \mathbb{S}^{n-1}$ is a critical point of $F|_{\mathbb{S}^{n-1}}$. Then the set of distinct coordinate values $\{a_1^*, \dots, a_n^*\}$ has cardinality at most $2$.*

*Proof.* By the Lagrange multiplier theorem on $\mathbb{S}^{n-1} \cap (0, \infty)^n$, there exists $\lambda \in \mathbb{R}$ such that $\frac{\partial F}{\partial a_j}(a^*) + 2\lambda a_j^* = 0$ for all $j = 1, \dots, n$. Multiplying by $a_j^*$ and summing over $j$, using $\sum_{j=1}^n (a_j^*)^2 = 1$ and Euler's homogeneous function theorem ($\sum_{j=1}^n a_j^* \frac{\partial F}{\partial a_j}(a^*) = q F(a^*)$, since $F(sa) = s^q F(a)$), yields $-2\lambda = q F(a^*)$. By Lemma 2(c) and division by $q > 0$, every $u = a_j^*$ ($j = 1, \dots, n$) is a root of $\phi(u) = 0$ on $(0, \infty)$, where
$$\phi(u) := \mathbb{E}\big[(S_{a^*} + u \mathcal{E})^{q-1}\big] - u\,F(a^*).$$
For any compact subinterval $[c, C] \subset (0, \infty)$ ($0 < c \le C$), the derivatives of $(S_{a^*} + u\mathcal{E})^{q-1}$ with respect to $u$ satisfy
$$\big|(q-1)\mathcal{E}(S_{a^*} + u\mathcal{E})^{q-2}\big| \le (q-1)\mathcal{E}(S_{a^*} + C\mathcal{E})^{q-2} \in L^1,$$
$$\big|(q-1)(q-2)\mathcal{E}^2(S_{a^*} + u\mathcal{E})^{q-3}\big| \le \begin{cases} (q-1)(q-2)\,c^{q-3}\mathcal{E}^{q-1}, & 2 < q < 3, \\ (q-1)(q-2)\,\mathcal{E}^2(S_{a^*} + C\mathcal{E})^{q-3}, & q \ge 3, \end{cases}$$
where we used $S_{a^*} + u\mathcal{E} \ge c\,\mathcal{E}$ when $2 < q < 3$ (and $\mathbb{E}[\mathcal{E}^{q-1}] = \Gamma(q) < \infty$ since $q > 0$). By dominated convergence, $\phi \in C^2((0, \infty))$ and for every $u > 0$,
$$\phi''(u) = (q-1)(q-2)\,\mathbb{E}\big[\mathcal{E}^2(S_{a^*} + u\mathcal{E})^{q-3}\big] > 0.$$
Thus $\phi$ is strictly convex on $(0, \infty)$. By Rolle's theorem, $\phi$ can have at most two zeros in $(0, \infty)$, so $\{a_1^*, \dots, a_n^*\}$ has size at most $2$. $\square$

### Lemma 4 (Spherical Second-Variation Exclusion)
*Let $n \ge 3$, $q > 2$, and suppose $a^* \in (0, \infty)^n \cap \mathbb{S}^{n-1}$ is a local minimum of $F|_{\mathbb{S}^{n-1}}$ whose coordinates take two distinct values $x > y > 0$. Then $y$ occurs as a coordinate of $a^*$ **exactly once** (so $a^*$ is a permutation of $(x, \dots, x, y)$ with $n-1$ copies of $x$).*

*Proof.* Suppose for contradiction that $y$ occurs at least twice; by symmetry of $F$, permute coordinates so that $a_1^* = x$ and $a_i^* = a_j^* = y$ for some distinct $i, j \in \{2, \dots, n\}$. Since $\phi(x) = \phi(y) = 0$ in Lemma 3, we have
$$F(a^*) = \frac{\mathbb{E}[(S_{a^*} + x\mathcal{E})^{q-1}] - \mathbb{E}[(S_{a^*} + y\mathcal{E})^{q-1}]}{x - y} = (q-1)\,\mathbb{E}\big[(S_{a^*} + x\mathcal{E} + y\mathcal{E}')^{q-2}\big],$$
where the second equality applies Lemma 2(b) to $\Phi(t) = t^{q-1}$ (which is $C^1$ on $[0, \infty)$ since $q > 2$) and $Z = S_{a^*}$.

Now consider the smooth spherical curve $\gamma(t) := (1 + 2t^2)^{-1/2}(a^* + t v)$ with $v := e_i - e_j$, for $|t| < \delta$ small enough that $\gamma(t) \in (0, \infty)^n$. Since $\|a^*\|_2 = 1$, $a^* \cdot v = 0$, and $\|v\|_2^2 = 2$, we have $\gamma(0) = a^*$, $\gamma'(0) = v$, and $\gamma''(0) = -2a^*$. Because $F \in C^2((0, \infty)^n)$ attains a local minimum along $\gamma$ at $t = 0$,
$$0 \le \left.\frac{d^2}{dt^2}\right|_{t=0} F(\gamma(t)) = \langle \nabla F(a^*), \gamma''(0) \rangle + \langle v, \nabla^2 F(a^*) v \rangle = -2\langle \nabla F(a^*), a^* \rangle + \frac{\partial^2 F}{\partial a_i^2}(a^*) - 2\frac{\partial^2 F}{\partial a_i \partial a_j}(a^*) + \frac{\partial^2 F}{\partial a_j^2}(a^*).$$
Using $\langle \nabla F(a^*), a^* \rangle = q F(a^*)$ and Lemma 2(c) with $a_i^* = a_j^* = y$,
$$\frac{\partial^2 F}{\partial a_i^2}(a^*) - 2\frac{\partial^2 F}{\partial a_i \partial a_j}(a^*) + \frac{\partial^2 F}{\partial a_j^2}(a^*) = (2 - 2 + 2)\,q(q-1)\,\mathbb{E}\big[(S_{a^*} + y\mathcal{E} + y\mathcal{E}')^{q-2}\big] = 2q(q-1)\,\mathbb{E}\big[(S_{a^*} + y\mathcal{E} + y\mathcal{E}')^{q-2}\big].$$
Substituting $F(a^*) = (q-1)\,\mathbb{E}[(S_{a^*} + x\mathcal{E} + y\mathcal{E}')^{q-2}]$ yields
$$0 \le \left.\frac{d^2}{dt^2}\right|_{t=0} F(\gamma(t)) = 2q(q-1)\,\mathbb{E}\!\left[(S_{a^*} + y\mathcal{E} + y\mathcal{E}')^{q-2} - (S_{a^*} + x\mathcal{E} + y\mathcal{E}')^{q-2}\right].$$
However, $0 < y < x$, $\mathcal{E} > 0$ almost surely, and $t \mapsto t^{q-2}$ is strictly increasing on $(0, \infty)$ for $q > 2$, so the integrand is strictly negative almost surely. Thus $\left.\frac{d^2}{dt^2}\right|_{t=0} F(\gamma(t)) < 0$, a contradiction. $\square$

### Lemma 5 (Exact Beta–Gamma ODE and Critical-Value Envelope)
*For every integer $n \ge 2$ and every real $q > 2$, define*
$$H_{n, q}(t) := \frac{\mathbb{E}\big[(t G_1 + G_2)^q\big]}{\big((n-1)t^2 + 1\big)^{q/2}}, \qquad t \in [1, \infty),$$
*where $G_1 \sim \mathrm{Gamma}(n-1, 1)$ and $G_2 \sim \mathrm{Gamma}(1, 1)$ are independent. Then:*
1. *$H_{n, q}(1) = \rho(n, q)$ and $\lim_{t \to \infty} H_{n, q}(t) = \rho(n-1, q)$.*
2. *For every $t > 1$, $H_{n, q}(t) > \min\{\rho(n, q), \rho(n-1, q)\}$ strictly.*

*Proof.* Using the joint density $\frac{g_1^{n-2} e^{-(g_1+g_2)}}{\Gamma(n-1)}$ on $(0, \infty)^2$ and the Beta–Gamma change of variables $g_1 = ru$, $g_2 = r(1-u)$ ($r \in (0, \infty)$, $u \in (0, 1)$, Jacobian $r$),
$$\mathbb{E}\big[(t G_1 + G_2)^q\big] = \frac{1}{\Gamma(n-1)} \int_0^\infty r^{n+q-1} e^{-r}\,dr \int_0^1 u^{n-2} \big(1 + (t-1)u\big)^q\,du = \frac{\Gamma(n+q)}{\Gamma(n-1)}\,I_0(t),$$
where $I_0(t) := \int_0^1 u^{n-2} (1 + (t-1)u)^q\,du$. At $t = 1$, $I_0(1) = \frac{1}{n-1}$ gives $H_{n,q}(1) = \frac{\Gamma(n+q)}{(n-1)\Gamma(n-1) n^{q/2}} = \rho(n, q)$. As $t \to \infty$, $t^{-q} I_0(t) = \int_0^1 u^{n-2}(u + (1-u)/t)^q\,du \to \frac{1}{n-1+q}$ by dominated convergence, so
$$\lim_{t \to \infty} H_{n, q}(t) = \frac{\Gamma(n+q)}{\Gamma(n-1)(n-1+q)(n-1)^{q/2}} = \frac{\Gamma(n-1+q)}{\Gamma(n-1)(n-1)^{q/2}} = \rho(n-1, q).$$

Next, differentiate $I_0$ under the integral sign on $[1, \infty)$: $I_0'(t) = q\int_0^1 u^{n-1}(1+(t-1)u)^{q-1}\,du$. Integrating the identity
$$\frac{d}{du}\Big[u^{n-1}\big(1 + (t-1)u\big)^q\Big] = (n-1)u^{n-2}\big(1+(t-1)u\big)^q + q(t-1)u^{n-1}\big(1+(t-1)u\big)^{q-1}$$
over $u \in [0, 1]$ (using $n \ge 2$ so the boundary term vanishes at $u=0$) yields the exact first-order ODE
$$(t-1) I_0'(t) + (n-1) I_0(t) = t^q \qquad (t \ge 1).$$
Now let $t^* \in (1, \infty)$ be any critical point of $H_{n, q}$ on $(1, \infty)$. Differentiating $\log H_{n, q}(t) = \log\frac{\Gamma(n+q)}{\Gamma(n-1)} + \log I_0(t) - \frac{q}{2}\log((n-1)t^2 + 1)$ gives
$$0 = \frac{H'_{n, q}(t^*)}{H_{n, q}(t^*)} = \frac{I_0'(t^*)}{I_0(t^*)} - \frac{q(n-1)t^*}{(n-1)(t^*)^2 + 1}.$$
Substituting $I_0'(t^*) = \frac{(t^*)^q - (n-1)I_0(t^*)}{t^* - 1}$ gives
$$\frac{(t^*)^q}{(t^* - 1) I_0(t^*)} = \frac{n-1}{t^* - 1} + \frac{q(n-1)t^*}{(n-1)(t^*)^2 + 1} = (n-1)\frac{(n-1+q)(t^*)^2 - q t^* + 1}{(t^* - 1)\big((n-1)(t^*)^2 + 1\big)},$$
where $(n-1+q)t^2 - qt + 1 = (n-1)t^2 + q t(t-1) + 1 > 0$ for all $t \ge 1$. Solving for $I_0(t^*)$ and substituting into $H_{n,q}(t^*)$ (with $(n-1)\Gamma(n-1) = \Gamma(n)$) yields $H_{n, q}(t^*) = \Phi_{n, q}(t^*)$, where
$$\Phi_{n, q}(t) := \frac{\Gamma(n+q)}{\Gamma(n)}\,\frac{t^q}{\big((n-1)t^2 + 1\big)^{q/2 - 1}\big((n-1+q)t^2 - qt + 1\big)}, \qquad t \in [1, \infty).$$

Notice that $\Phi_{n, q}(1) = \rho(n, q)$ and $\lim_{t \to \infty} \Phi_{n, q}(t) = \rho(n-1, q)$. Setting $m := n - 1 \ge 1$, the logarithmic derivative of $\Phi_{n, q}(t)$ simplifies algebraically as
$$\frac{\Phi'_{n, q}(t)}{\Phi_{n, q}(t)} = \frac{q}{t} - \frac{(q-2)m t}{m t^2 + 1} - \frac{2(m+q)t - q}{(m+q)t^2 - qt + 1} = \frac{N(t)}{t(m t^2 + 1)\big((m+q)t^2 - qt + 1\big)},$$
where
$$\begin{aligned} N(t) &= q(m t^2 + 1)\big((m+q)t^2 - qt + 1\big) - (q-2)m t^2\big((m+q)t^2 - qt + 1\big) - t(m t^2 + 1)\big(2(m+q)t - q\big) \\ &= m(m+q)\big(q - (q-2) - 2\big)t^4 + m q\big(-q + (q-2) + 1\big)t^3 + \big(q(2m+q) - (q-2)m - 2(m+q)\big)t^2 - q(q-1)t + q \\ &= q\Big[-m t^3 + (m + q - 2)t^2 - (q-1)t + 1\Big] \\ &= q(t - 1)\Big[-(n-1)t^2 + (q-2)t - 1\Big]. \end{aligned}$$
Let $Q(t) := -(n-1)t^2 + (q-2)t - 1$. For $t > 1$, the denominator and $q(t-1)$ are strictly positive, so $\operatorname{sgn}\Phi'_{n, q}(t) = \operatorname{sgn} Q(t)$. We analyze two cases:
- **Case A ($2 < q \le n + 2$):** Here $Q(1) = q - n - 2 \le 0$, $Q'(1) = q - 2n \le (n+2) - 2n = 2 - n \le 0$ (as $n \ge 2$), and $Q''(t) = -2(n-1) < 0$. Hence $Q(t) < 0$ for all $t > 1$, so $\Phi_{n, q}$ is strictly decreasing on $[1, \infty)$ and
  $$\Phi_{n, q}(t) > \lim_{s \to \infty} \Phi_{n, q}(s) = \rho(n-1, q) \qquad \forall t \in [1, \infty).$$
- **Case B ($q > n + 2$):** Here $Q(1) = q - n - 2 > 0$ and $\lim_{t \to \infty} Q(t) = -\infty$. Since $Q$ is a quadratic with negative leading coefficient $-(n-1) < 0$, it has a unique root $t_+ > 1$, with $Q(t) > 0$ on $(1, t_+)$ and $Q(t) < 0$ on $(t_+, \infty)$. Thus $\Phi_{n, q}$ is strictly increasing on $[1, t_+]$ and strictly decreasing on $[t_+, \infty)$, which gives
  $$\Phi_{n, q}(t) > \min\big\{\Phi_{n, q}(1), \lim_{s \to \infty} \Phi_{n, q}(s)\big\} = \min\big\{\rho(n, q), \rho(n-1, q)\big\} \qquad \forall t \in (1, \infty).$$

Finally, $s \mapsto H_{n, q}(1/s)$ (extended to $s = 0$ by $\rho(n-1, q)$) is continuous on the compact interval $[0, 1]$, so $H_{n, q}$ attains its global minimum on $[1, \infty]$. If the minimum is attained at some $t^* \in (1, \infty)$, then $H'_{n, q}(t^*) = 0$, hence $H_{n, q}(t^*) = \Phi_{n, q}(t^*) > \min\{\rho(n, q), \rho(n-1, q)\}$, a contradiction since $\inf_{t \ge 1} H_{n, q}(t) \le \min\{H_{n,q}(1), \lim_{t\to\infty} H_{n,q}(t)\} = \min\{\rho(n, q), \rho(n-1, q)\}$. Therefore, for every $t \in (1, \infty)$, $H_{n, q}(t) > \min\{\rho(n, q), \rho(n-1, q)\}$ strictly. $\square$

---

## 5. Proof of Theorem 1

*Proof of Theorem 1.* For $0 < q \le 2$, Corollary 1 gives the inequality and the exact equality characterization. Now fix any real $q > 2$. We proceed by induction on $n \ge 1$.

- **Base case ($n = 1$):** Here $a_1 = 1$, so $\mathbb{E}[(a_1 X_1)^q] = \mathbb{E}[X_1^q] = \rho(1, q) = \min\{\rho(1, q)\}$, with equality always.
- **Inductive step ($n \ge 2$):** Assume Theorem 1 holds for $n - 1$. Since $\mathbb{S}_+^{n-1}$ is compact and $F(a) = \mathbb{E}[(\sum_{i=1}^n a_i X_i)^q]$ is continuous on $\mathbb{R}_{\ge 0}^n$ (by dominated convergence, as $(\sum a_i X_i)^q \le (\sum X_i)^q \in L^1$), $F$ attains its global minimum on $\mathbb{S}_+^{n-1}$ at some $a^* = (a_1^*, \dots, a_n^*)$.
  - **Boundary case:** If $a_j^* = 0$ for some $j \in \{1, \dots, n\}$, deleting $a_j^*$ leaves $n - 1$ non-negative weights whose squares sum to $1$. By the inductive hypothesis,
    $$F(a^*) \ge \min\big\{\rho(1, q), \dots, \rho(n-1, q)\big\} \ge \min\big\{\rho(1, q), \dots, \rho(n, q)\big\},$$
    with equality if and only if $a^*$ (after deleting $a_j^*$) is a permutation of $(k^{-1/2}, \dots, k^{-1/2}, 0, \dots, 0)$ for some $k \in \{1, \dots, n-1\}$ attaining $\min_{1 \le j \le n} \rho(j, q)$.
  - **Interior case:** Assume $a_j^* > 0$ for all $j = 1, \dots, n$. Then $a^*$ is an interior local minimum of $F|_{\mathbb{S}^{n-1}}$. By Lemma 3, the coordinates of $a^*$ take at most two distinct values.
    - If all coordinates are equal, then $a^* = (n^{-1/2}, \dots, n^{-1/2})$ and $F(a^*) = \rho(n, q) \ge \min\{\rho(1, q), \dots, \rho(n, q)\}$, with equality iff $\rho(n, q) = \min_{1 \le j \le n} \rho(j, q)$.
    - If the coordinates take two distinct values $x > y > 0$, then by Lemma 4 (automatically vacuously true if $n = 2$, and proved for $n \ge 3$), $y$ occurs exactly once, so $a^*$ is a permutation of $(\underbrace{x, \dots, x}_{n-1}, y)$ with $(n-1)x^2 + y^2 = 1$. Setting $t := x/y \in (1, \infty)$, we have $F(a^*) = H_{n, q}(t)$. By Lemma 5,
      $$F(a^*) = H_{n, q}(t) > \min\big\{\rho(n, q), \rho(n-1, q)\big\} \ge \min\big\{\rho(1, q), \dots, \rho(n, q)\big\}$$
      strictly, contradicting that $a^*$ is a global minimum on $\mathbb{S}_+^{n-1}$ (since both $\rho(n, q)$ and $\rho(n-1, q)$ are achieved on $\mathbb{S}_+^{n-1}$).

Thus every global minimizer on $\mathbb{S}_+^{n-1}$ is either a boundary point covered by the inductive hypothesis or the uniform point $(n^{-1/2}, \dots, n^{-1/2})$, completing the induction for both the lower bound and the exact equality characterization. $\square$
