# Complete Proof & Disproof Document — Javaheri's Cyclic Arrangement Inequality Conjecture (`arXiv:2610.33653`)

Let $a, b \ge 0$ be real numbers with $a + b \ne 1$, and set $c := \frac{1 + a + b}{2}$. For any integer $n \ge 1$ and $x = (x_1, \dots, x_n) \in \mathbb{R}_{\ge 0}^n$ (indices modulo $n$, $x_{n+1} = x_1$), consider the cyclic inequality
$$\left(\sum_{i=1}^n x_i\right)\left(\sum_{i=1}^n x_i^a x_{i+1}^b\right) \le \left(\sum_{i=1}^n x_i^c\right)^2. \tag{1}$$
Let $N(a, b) \in \mathbb{N} \cup \{\infty\}$ be the largest $n \ge 1$ for which (1) holds for all $x \in \mathbb{R}_{\ge 0}^n$ (by Proposition 4.1 of `arXiv:2610.33653`, (1) holds for all $n \le N(a, b)$ and fails for all $n > N(a, b)$), and let
$$N^*(a, b) := \max\Big\{n \ge 1 : n = 1 \text{ or } (a+b-1)^2 \le 8ab \sin^2\!\frac{\pi}{n}\Big\}.$$

We establish four groups of main results:
1. **Disproof of Conjecture 1.3 (`conj:main`) at $n = 3$ (Boundary Theorem + Strict-Interior Counterexamples);**
2. **Disproof of Conjecture 1.3 and the $n = 4$ Triangle Prediction (Boundary, Symmetric, and Strict-Interior Counterexamples + Quartic Resonance Theorem);**
3. **Complete Positive Characterization at $n = 2$ ($N(a, b) \ge 2 \iff (a+b-1)^2 \le 8ab$ for $a, b > 0$);**
4. **Exact Resolution of All Three Highlighted Open Polynomial Subcases: $N(1, 2) = 6$, $N(1, 3) = 4$, and $N(2, 2) = 5$ via Exact Rational Sum-of-Squares / Putinar SOS Certificates.**

---

## 1. Disproof of Conjecture 1.3 at $n = 3$

### Theorem 1.1 (Complete $n = 3$ Boundary Failure)
Let $a, b > 0$ satisfy $a + b \ne 1$ and $(a+b-1)^2 = 6ab = 8ab \sin^2(\pi/3)$. Then $N^*(a, b) = 3$, whereas $N(a, b) \le 2$ (so $N(a, b) < N^*(a, b)$ everywhere on this boundary curve).

**Proof.** Since $a, b > 0$ and $(a+b-1)^2 = 6ab$, we have $(a+b-1)^2 \le 8ab \sin^2(\pi/3) = 6ab$, while for $n \ge 4$, $8ab \sin^2(\pi/n) \le 4ab < 6ab$. Hence $N^*(a, b) = 3$.

Now set $x_i(\varepsilon) = 1 + \varepsilon v_i$ ($i = 1, 2, 3$) with $v = (2, -1, -1)$ and $|\varepsilon| < \frac{1}{2}$ so that $x_i(\varepsilon) > 0$. Expanding
$$\Delta(\varepsilon) := \left(\sum_{i=1}^3 x_i(\varepsilon)\right)\left(\sum_{i=1}^3 x_i(\varepsilon)^a x_{i+1}(\varepsilon)^b\right) - \left(\sum_{i=1}^3 x_i(\varepsilon)^c\right)^2$$
around $\varepsilon = 0$:
- At $\varepsilon^0$ and $\varepsilon^1$: $\Delta(0) = 0$ and $\Delta'(0) = 0$ (since $v_1 + v_2 + v_3 = 0$ and $1 + a + b = 2c$).
- At $\varepsilon^2$:
  $$[\varepsilon^2]\Delta(\varepsilon) = \frac{9}{2}\big((a+b-1)^2 - 6ab\big) = 0.$$
- At $\varepsilon^3$: a direct Taylor expansion gives
  $$[\varepsilon^3]\Delta(\varepsilon) = \frac{9}{4}\big(a^3 - 3a^2b - 3a^2 - 3ab^2 + 6ab + 3a + b^3 - 3b^2 + 3b - 1\big).$$
  Writing $s = a + b$ and $p = ab$, the polynomial inside the parentheses is
  $$(s^3 - 3sp) - 3sp - 3(s^2 - 2p) + 6p + 3s - 1 = s^3 - 3s^2 + 3s - 1 - 6p(s - 2) = (s-1)^3 - 6p(s-2).$$
  Substituting $6p = (s-1)^2$ yields
  $$(s-1)^3 - (s-1)^2(s-2) = (s-1)^2\big((s-1) - (s-2)\big) = (s-1)^2 = (a+b-1)^2.$$
  Therefore,
  $$\Delta(\varepsilon) = \frac{9}{4}(a+b-1)^2 \varepsilon^3 + O(\varepsilon^4).$$
Since $a + b \ne 1$, $(a+b-1)^2 > 0$, so $\Delta(\varepsilon) > 0$ for sufficiently small $\varepsilon > 0$. Thus (1) fails for $n = 3$, proving $N(a, b) \le 2 < 3 = N^*(a, b)$. $\square$

### Theorem 1.2 (Explicit Boundary & Strict-Interior Integer Counterexamples at $n = 3$)
1. **Boundary integer case $(a, b) = (1, 6)$ ($c = 4$, $N^*(1,6) = 3$):** Taking $x = (2, 3, 4)$ gives
   $$S = 2 + 3 + 4 = 9, \qquad \sum_{i=1}^3 x_i x_{i+1}^6 = 2\cdot 3^6 + 3\cdot 4^6 + 4\cdot 2^6 = 14002,$$
   $$\text{LHS} = 9 \cdot 14002 = 126018 > 124609 = 353^2 = (2^4 + 3^4 + 4^4)^2 = \text{RHS}$$
   (excess $1409 > 0$). Thus $N(1, 6) = 2 < 3 = N^*(1, 6)$ (note $N(1, 6) \ge 2$ by Theorem 3.1 since $(1+6-1)^2 = 36 \le 48 = 8(1)(6)$).
2. **Strict-interior integer case $(a, b) = (2, 9)$ ($c = 6$, $N^*(2, 9) = 3$):** Here $(a+b-1)^2 = 100 < 108 = 6 \cdot 2 \cdot 9 = 8ab \sin^2(\pi/3)$ strictly (so $(1, 1, 1)$ is a strict local maximum modulo scaling by Theorem 1.2 of `arXiv:2610.33653`), and $8(2)(9)\sin^2(\pi/4) = 72 < 100$, so $N^*(2, 9) = 3$. Yet for $x = (5, 6, 7)$:
   $$S = 5 + 6 + 7 = 18, \qquad \sum_{i=1}^3 x_i^2 x_{i+1}^9 = 5^2 \cdot 6^9 + 6^2 \cdot 7^9 + 7^2 \cdot 5^9 = 1800375377,$$
   $$\text{LHS} = 18 \cdot 1800375377 = 32406756786 > 32374804900 = 179930^2 = (5^6 + 6^6 + 7^6)^2 = \text{RHS}$$
   (excess $31951886 > 0$). Hence $N(2, 9) = 2 < 3 = N^*(2, 9)$.

*(Remark: An earlier boundary counterexample $N(6, 1) = 2 < 3 = N^*(6, 1)$ — equivalent by cyclic reversal to $(1, 6)$ — was noted in `the-omega-institute/trureturing`. Theorem 1.1 proves failure across the entire $n = 3$ boundary curve $(a+b-1)^2 = 6ab$, while Theorem 1.2(2) and the similar verified strict-interior pairs $(a, b) = (3, 13)$ and $(4, 17)$ refute the conjecture strictly inside $N^* = 3$.)*

---

## 2. Disproof of Conjecture 1.3 (`conj:main`) and the $n = 4$ Prediction

Section 8 (`\label{sec:conj}`) of `arXiv:2610.33653` predicts that at $n = 4$, (1) holds whenever $\sqrt{a}, \sqrt{b}, 1$ satisfy the triangle inequality, i.e., $(a+b-1)^2 \le 4ab = 8ab \sin^2(\pi/4)$. We disprove this on both the boundary and in the strict interior.

### Theorem 2.1 (Explicit Boundary, Symmetric, and Strict-Interior Counterexamples at $n = 4$)
1. **Integer exponents $(a, b) = (1, 4)$ ($c = 3$, $N^*(1, 4) = 4$):** Here $(1+4-1)^2 = 16 = 8(1)(4)\sin^2(\pi/4)$ and $8(1)(4)\sin^2(\pi/5) < 16$, so $N^*(1, 4) = 4$. For $x = (7, 9, 10, 7)$:
   $$S = 33, \qquad \sum_{i=1}^4 x_i x_{i+1}^4 = 7\cdot 9^4 + 9\cdot 10^4 + 10\cdot 7^4 + 7\cdot 7^4 = 176744,$$
   $$\text{LHS} = 33 \cdot 176744 = 5832552 > 5832225 = 2415^2 = (7^3 + 9^3 + 10^3 + 7^3)^2 = \text{RHS}$$
   (excess $327 > 0$). Thus $N(1, 4) \le 3 < 4 = N^*(1, 4)$.
2. **Symmetric rational exponents $(a, b) = (1/4, 1/4)$ ($c = 3/4$, $N^*(1/4, 1/4) = 4$):** Here $(1/4 + 1/4 - 1)^2 = 1/4 = 8(1/4)(1/4)\sin^2(\pi/4)$, so $N^*(1/4, 1/4) = 4$. Setting $x_i = y_i^4$ with $y = (11, 10, 11, 13)$ ($x = (14641, 10000, 14641, 28561)$):
   $$S = 67843, \qquad \sum_{i=1}^4 y_i y_{i+1} = 2(11\cdot 10 + 11\cdot 13) = 506,$$
   $$\text{LHS} = 67843 \cdot 506 = 34328558 > 34327881 = 5859^2 = (11^3 + 10^3 + 11^3 + 13^3)^2 = \text{RHS}$$
   (excess $677 > 0$). Thus $N(1/4, 1/4) \le 3 < 4 = N^*(1/4, 1/4)$.
3. **Strict-interior rational exponents $(a, b) = (501/500, 1999/500)$ ($c = 3$, $N^* = 4$):** Here $(a+b-1)^2 = 16 < 16.023984 = \frac{4005996}{250000} = 4ab$ strictly (so the constant vector is a strict local maximum of the ratio), while $8ab\sin^2(\pi/5) < 16$, so $N^*(501/500, 1999/500) = 4$. Yet setting $x_i = y_i^{500}$ with $y = (49971, 49993, 50000, 49969)$ gives a strict violation $\text{LHS} > \text{RHS}$ (verified exactly in integer arithmetic in `verify.py`).

### Proposition 2.2 (Mechanism: Quartic $k=1 \leftrightarrow k=2$ Resonance at $n = 4$)
At $n = 4$, the $k=1$ eigenspace $\operatorname{span}\{(1,0,-1,0), (0,1,0,-1)\}$ has zero second variation on $(a+b-1)^2 = 4ab$ and zero third variation (since $(\pm 1)+(\pm 1)+(\pm 1)$ is always odd, hence $\not\equiv 0 \pmod 4$). However, coupling $k=1$ at order $\varepsilon$ with $k=2$ mode $(1,-1,1,-1)$ at order $\varepsilon^2$ shifts the fourth-order term:
1. Along $\sqrt{a} + \sqrt{b} = 1$ ($a = u^2, b = (1-u)^2$, $u \in (0, 1)$), taking $x(\varepsilon) = (1 + d_2 \varepsilon^2, 1 + \varepsilon, 1 + d_2 \varepsilon^2, 1 - \varepsilon)$ with optimal $d_2 = \frac{(u-2)(u+1)}{2}$ yields
   $$\Delta(\varepsilon) = -\frac{u^2(u-1)^2(10u^2 - 10u + 1)}{3}\varepsilon^4 + O(\varepsilon^5),$$
   which is strictly positive whenever $u \in \left(\frac{5-\sqrt{15}}{10}, \frac{5+\sqrt{15}}{10}\right)$ (in particular at $u = 1/2$, $(a, b) = (1/4, 1/4)$, giving $+\frac{1}{32}\varepsilon^4$).
2. At $(a, b) = (1, 4)$, taking general $k=1$ phase $x(\varepsilon) = (1 + \cos\theta\,\varepsilon + d_2\varepsilon^2,\, 1 + \sin\theta\,\varepsilon - d_2\varepsilon^2,\, 1 - \cos\theta\,\varepsilon + d_2\varepsilon^2,\, 1 - \sin\theta\,\varepsilon - d_2\varepsilon^2)$ with optimal $d_2 = -\frac{3}{2}\cos\theta\sin\theta$ yields
   $$\Delta(\varepsilon) = \big(-8\sin(4\theta) - 32\cos^2(2\theta) + 4\big)\varepsilon^4 + O(\varepsilon^5),$$
   which equals $+4\varepsilon^4 > 0$ at $\theta = \pi/4$ (and is even larger near $\theta = 5\pi/16$). Because the quartic ridge is strictly positive on the boundary, a subcritical fold persists into the strict interior $(a+b-1)^2 < 4ab$. $\square$

---

## 3. Complete Characterization for $n = 2$

### Theorem 3.1 ($N(a, b) \ge 2$ iff $(a+b-1)^2 \le 8ab$ for $a, b > 0$)
Let $a, b > 0$. Then the cyclic inequality (1) holds at $n = 2$ for all $x_1, x_2 \ge 0$ if and only if $(a+b-1)^2 \le 8ab$, with equality for $x_1, x_2 > 0$ only when $x_1 = x_2$. (Combined with Corollary 4.2(ii) of `arXiv:2610.33653` for $a=0$ or $b=0$, this settles $N(a,b) \ge 2 \iff N^*(a,b) \ge 2$ completely.)

**Proof.** Necessity follows from Theorem 1.2 of `arXiv:2610.33653` ($N \le N^*$). For sufficiency, assume $(a+b-1)^2 \le 8ab$. If $x_1 = 0$ or $x_2 = 0$, the LHS is $0 \le \text{RHS}$ (strict unless $x_1 = x_2 = 0$). Assume $x_1, x_2 > 0$. By homogeneity we may set $x_1 = 1$ and $x_2 = e^u$ ($u \in \mathbb{R}$). Dividing both sides of $(1 + e^u)(e^{au} + e^{bu}) \le (1 + e^{cu})^2$ by $e^{cu}$ (using $2c = 1 + a + b$) yields the equivalent inequality
$$4\cosh\frac{u}{2}\cosh\frac{(a-b)u}{2} \le 4\cosh^2\frac{cu}{2},$$
i.e.,
$$2\cosh\frac{(1+a-b)u}{2} + 2\cosh\frac{(1-a+b)u}{2} \le 2\cosh\frac{(1+a+b)u}{2} + 2.$$
Expanding in Taylor series, the constant ($k=0$) terms cancel ($2+2 = 2+2$), and for every $k \ge 1$ the coefficient of $\frac{u^{2k}}{(2k)!}$ on the LHS minus RHS is $2^{1-2k}(X^k + Y^k - Z^k)$, where
$$X := (1 + a - b)^2 \ge 0, \qquad Y := (1 - a + b)^2 \ge 0, \qquad Z := (1 + a + b)^2 > 0.$$
Notice that
$$Z - (X + Y) = (1+a+b)^2 - 2\big(1 + (a-b)^2\big) = 8ab - (a+b-1)^2 \ge 0.$$
Since $X, Y \ge 0$ and $X + Y \le Z$, for every integer $k \ge 1$ the binomial expansion gives
$$X^k + Y^k \le (X + Y)^k \le Z^k.$$
Moreover, for $k \ge 2$, strict inequality $X^k + Y^k < Z^k$ holds: if both $X, Y > 0$ then $X^k + Y^k < (X+Y)^k \le Z^k$; if $X = 0$ then $b = a+1$ so $Y = 4 < 4(a+1)^2 = Z$ (as $a > 0$), giving $X^k + Y^k = Y^k < Z^k$; and symmetrically if $Y = 0$. Therefore LHS $\le$ RHS for all $u \in \mathbb{R}$, with equality iff $u = 0$ (i.e., $x_1 = x_2$). $\square$

---

## 4. Resolution of the Three Highlighted Open Polynomial Subcases

### Theorem 4.1 ($N(1, 2) = 6$)
For $(a, b) = (1, 2)$ ($c = 2$), $N(1, 2) = 6$. Specifically:
1. For $n = 6$ and all **real** $x = (x_1, \dots, x_6) \in \mathbb{R}^6$,
   $$F_{1,2}(x) := \left(\sum_{i=1}^6 x_i^2\right)^2 - \left(\sum_{i=1}^6 x_i\right)\left(\sum_{i=1}^6 x_i x_{i+1}^2\right) \ge 0,$$
   with equality if and only if $x_1 = \dots = x_6$.
2. For $n = 7$, $x = (21, 21, 20, 19, 19, 20, 21)$ yields $S = 141$, $\sum x_i x_{i+1}^2 = 57421$, $\text{LHS} = 8096361 > 8094025 = 2845^2 = (\sum x_i^2)^2$ (excess $2336 > 0$).

**Proof.** Part (2) is immediate arithmetic. For Part (1), let $m_2(x) \in \mathbb{R}^{21}$ be the vector of degree-2 monomials $x_i x_j$ ($0 \le i \le j < 6$), and let $U \in \mathbb{Z}^{21 \times 18}$ be an exact integer basis for the $18$-dimensional subspace
$$V_{18} = \big\{q \in \mathbb{R}[x]_2 : q(\mathbf{1}) = 0,\ \nabla q(\mathbf{1}) \perp W_{k=1}\big\},$$
where $W_{k=1} = \operatorname{span}\{(2,1,-1,-2,-1,1), (0,1,1,0,-1,-1)\}$. In `sos_certificates.json` (`"1_2_n6"`), we exhibit an explicit $\mathbb{Z}_6$-symmetric rational matrix $H_{1,2} \in \mathbb{Q}^{18 \times 18}$ such that:
- $F_{1,2}(x) = m_2(x)^T U H_{1,2} U^T m_2(x)$ holds as an exact polynomial identity across all $126$ degree-$4$ monomials in $\mathbb{Q}[x_1,\dots,x_6]$; and
- $H_{1,2} = L D L^T$ with $D = \operatorname{diag}(d_1,\dots,d_{18})$ and every $d_j \in \mathbb{Q}_{>0}$ strictly positive (verified in exact `Fraction` arithmetic in `verify.py`).
Hence $F_{1,2}(x) = \sum_{j=1}^{18} d_j q_j(x)^2 \ge 0$ for all $x \in \mathbb{R}^6$. For the equality case, $F_{1,2}(x) = 0$ implies $U^T m_2(x) = 0$ (since $H_{1,2} \succ 0$), so every quadratic $q \in V_{18}$ vanishes at $x$. Since $(x_i - x_j)^2$ vanishes to order $2$ at $\mathbf{1}$, every $(x_i - x_j)^2$ lies in $V_{18}$, forcing $(x_i - x_j)^2 = 0$ for all $i, j$, i.e., $x_1 = \dots = x_6$. By Proposition 4.1 of `arXiv:2610.33653`, (1) holds for all $n \le 6$ and fails for $n \ge 7$, so $N(1, 2) = 6$. $\square$

### Theorem 4.2 ($N(1, 3) = 4$)
For $(a, b) = (1, 3)$ ($c = 5/2$), $N(1, 3) = 4$. Specifically:
1. For $n = 4$ and all $x_1, \dots, x_4 \ge 0$, setting $x_i = y_i^2$ ($y_i \ge 0$),
   $$F_{1,3}(y) := \left(\sum_{i=1}^4 y_i^5\right)^2 - \left(\sum_{i=1}^4 y_i^2\right)\left(\sum_{i=1}^4 y_i^2 y_{i+1}^6\right) \ge 0,$$
   with equality if and only if $y_1 = y_2 = y_3 = y_4$.
2. For $n = 5$, setting $x_i = y_i^2$ with $y = (21, 20, 19, 19, 20)$ yields $S = 1963$, $\sum x_i x_{i+1}^3 = 121436363841$, $\text{LHS} = 238379582219883 > 238279326817401 = 15436299^2 = \text{RHS}$ (excess $100255402482 > 0$).

**Proof.** Part (2) is direct arithmetic. For Part (1), index $y = (y_0, y_1, y_2, y_3)$ modulo $4$, and let $U_0 \in \mathbb{Z}^{56 \times 55}$ and $U_1 \in \mathbb{Z}^{35 \times 34}$ be the integer bases `[I; -1^T]` for degree-$5$ and degree-$4$ homogeneous polynomials in $y_0,\dots,y_3$ vanishing at $\mathbf{1}$. In `sos_certificates.json` (`"1_3_n4"`), we exhibit explicit rational matrices $H_0 \in \mathbb{Q}^{55 \times 55}$, $H_1 \in \mathbb{Q}^{34 \times 34}$, and $H_2 \in \mathbb{Q}^{34 \times 34}$ such that:
- Writing $S_0(y) = m_5(y)^T U_0 H_0 U_0^T m_5(y)$, $S_{\text{adj}}(y) = m_4(y)^T U_1 H_1 U_1^T m_4(y)$, and $S_{\text{opp}}(y) = m_4(y)^T U_1 H_2 U_1^T m_4(y)$, the Putinar identity
  $$F_{1,3}(y) = S_0(y) + \sum_{s=0}^3 y_s y_{s+1} S_{\text{adj}}(y_s, y_{s+1}, y_{s+2}, y_{s+3}) + \sum_{s=0}^1 y_s y_{s+2} S_{\text{opp}}(y_s, y_{s+1}, y_{s+2}, y_{s+3})$$
  holds identically across all $286$ degree-$10$ monomials in $\mathbb{Q}[y_0,\dots,y_3]$; and
- Exact rational $LDL^T$ decompositions verify $H_0 \succ 0$, $H_1 \succ 0$, $H_2 \succ 0$ (all pivots strictly positive).
Since $y_i \ge 0$, every summand is nonnegative, so $F_{1,3}(y) \ge 0$. If $F_{1,3}(y) = 0$, then $S_0(y) = 0$; since $H_0 \succ 0$, every degree-$5$ polynomial vanishing at $\mathbf{1}$ must vanish at $y$, in particular $y_i^5 - y_j^5 = 0$ for all $i, j$, forcing $y_0 = y_1 = y_2 = y_3$. Thus $N(1, 3) = 4$. $\square$

### Theorem 4.3 ($N(2, 2) = 5$)
For $(a, b) = (2, 2)$ ($c = 5/2$), $N(2, 2) = 5$. Specifically:
1. For $n = 5$ and all $x_0, \dots, x_4 \ge 0$, $\sum_{i=0}^4 x_i \sum_{i=0}^4 x_i^2 x_{i+1}^2 \le (\sum_{i=0}^4 x_i^{5/2})^2$ holds, with equality if and only if $x_0 = \dots = x_4$.
2. For $n = 6$, setting $x_i = y_i^2$ with $y = (52, 51, 49, 48, 49, 51)$ yields $S = 15012$, $\sum x_i^2 x_{i+1}^2 = 238133102460066$, $\text{LHS} = 3574854134130510792 > 3572134020081000000 = 1890009000^2 = \text{RHS}$ (excess $2720114049510792 > 0$).

**Proof.** Part (2) is direct arithmetic. For Part (1), apply the cyclic DFT spectral bound (Lemma 5.1 of `arXiv:2610.33653` at $n = 5$) to the vector $z = (x_0^2, \dots, x_4^2)$: the eigenvalues of $B = \frac{1}{2}(T + T^{-1})$ on $\mathbb{R}^5$ are $1$ (on $\mathbf{1}$) and $\cos(2\pi/5), \cos(4\pi/5)$ (on $\mathbf{1}^\perp$), all at most $\kappa := \cos(2\pi/5) = \frac{\sqrt{5}-1}{4}$ on $\mathbf{1}^\perp$. Writing $R_4 = \sum_{i=0}^4 x_i^4$ and $Q = \sum_{i=0}^4 x_i^2$,
$$\sum_{i=0}^4 x_i^2 x_{i+1}^2 \le \kappa\left(R_4 - \frac{Q^2}{5}\right) + \frac{Q^2}{5}.$$
Since $R_4 \ge Q^2/5$ by Cauchy–Schwarz (strict unless $x_0 = \dots = x_4$) and $\kappa = \frac{\sqrt{5}-1}{4} < \frac{1}{3}$ (since $3\sqrt{5} < 7 \iff 45 < 49$), setting $\kappa_0 = \frac{1}{3}$ gives
$$\sum_{i=0}^4 x_i^2 x_{i+1}^2 \le \frac{1}{3} R_4 + \frac{2}{15} Q^2,$$
with strict inequality whenever $x$ is non-constant. Substituting $x_i = y_i^2$ ($y_i \ge 0$) and multiplying by $15$, it suffices to prove
$$F_{2,2}^{\text{spec}}(y) := 15\left(\sum_{i=0}^4 y_i^5\right)^2 - \left(\sum_{i=0}^4 y_i^2\right)\left(5\sum_{i=0}^4 y_i^8 + 2\left(\sum_{i=0}^4 y_i^4\right)^2\right) \ge 0.$$
In `sos_certificates.json` (`"2_2_n5"`), we exhibit explicit rational matrices $H_0 \in \mathbb{Q}^{125 \times 125}$ ($S_5$-symmetric) and $H_1 \in \mathbb{Q}^{69 \times 69}$ ($S_2 \times S_3$-symmetric) in the exact bases $U_0, U_1$ of degree-$5$ and degree-$4$ polynomials in $y_0,\dots,y_4$ vanishing at $\mathbf{1}$ such that:
- The Putinar identity
  $$F_{2,2}^{\text{spec}}(y) = m_5(y)^T U_0 H_0 U_0^T m_5(y) + \sum_{0 \le i < j < 5} y_i y_j\, m_4^{(ij)}(y)^T U_1 H_1 U_1^T m_4^{(ij)}(y)$$
  (where $m_4^{(ij)}(y)$ evaluates $m_4$ under the permutation $(i, j, \text{remaining sorted})$) holds identically across all $1001$ degree-$10$ monomials in $\mathbb{Q}[y_0,\dots,y_4]$; and
- Exact rational $LDL^T$ decompositions verify $H_0 \succ 0$ and $H_1 \succ 0$ (all pivots strictly positive).
Thus $F_{2,2}^{\text{spec}}(y) \ge 0$ for all $y \in \mathbb{R}_{\ge 0}^5$, and strictness of the spectral step forces equality only when $x_0 = \dots = x_4$. Hence $N(2, 2) = 5$. $\square$
