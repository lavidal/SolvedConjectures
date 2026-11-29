# Complete Proof of Peter Bala's OEIS A008793 Supercongruence Conjecture

## 1. Statement of Results

Define the hyperfactorial $H(n) := \prod_{k=0}^{n-1} k!$ (with $H(0) = 1$) and the MacMahon $n \times n \times n$ box plane partition count
$$a(n) = \prod_{i=1}^{n} \prod_{j=1}^{n} \frac{n + i + j - 1}{i + j - 1} = \frac{H(n)^3 H(3n)}{H(2n)^3} \qquad (n \ge 0).$$
Its initial values are $a(0) = 1$, $a(1) = 2$, $a(2) = 20$, $a(3) = 980$, $a(4) = 232848$, and $a(5) = 267227532$.

In April 2022 on [OEIS A008793](https://oeis.org/A008793), Peter Bala conjectured:

> **Theorem 1 (Bala's OEIS A008793 Supercongruence).** *For every prime $p$ and all integers $n, r \ge 1$,*
> $$a(n p^r) \equiv a(n p^{r-1})^p \pmod{p^{4r}}.$$

Along the way we also prove the integrality and parity properties from first principles ($H(2n)^3 \mid H(n)^3 H(3n)$ for all $n \ge 0$ and $2 \mid a(n)$ for all $n \ge 1$), as well as a strictly sharper bound for $p = 3$:

> **Theorem 2 (Sharper $p = 3$ Refinement).** *For all integers $n, r \ge 1$,*
> $$a(n \cdot 3^r) \equiv a(n \cdot 3^{r-1})^3 \pmod{3^{4r+1}}.$$

Every lemma below is proved unconditionally without external classical theorems and is completely formalized in Lean 4 (`SolvedConjectures/MacMahonA008793.lean`).

---

## 2. Hyperfactorial Factorizations, Integrality, and 2-Adic Parity

Rewriting $H(m) = \prod_{k=0}^{m-1} k! = \prod_{k=1}^{m-1} \prod_{t=1}^{k} t$ and swapping the order of product gives the fundamental single-product representation
$$H(m) = \prod_{t=1}^{m-1} t^{\,m - t}.$$

### Lemma 1 (Divisor Kernel, Integrality, and Parity of $a(n)$)
For integers $m \ge 0$ and $d \ge 1$, set $Q = \lfloor m / d \rfloor$ and define
$$T(m, d) := \sum_{j=1}^{Q} (m - j d), \qquad S_d(n, d) := 3\, T(n, d) + T(3n, d) - 3\, T(2n, d).$$
Then:
1. $2\, T(m, d) = \lfloor m/d \rfloor \bigl(m + (m \bmod d) - d\bigr)$.
2. Write $n = q d + r$ with $0 \le r < d$. Then
   $$S_d(n, d) = \begin{cases} 0 & \text{if } 3r < d, \\ 3r - d & \text{if } d \le 3r \text{ and } 2r < d, \\ 2d - 3r & \text{if } d \le 2r \text{ and } 3r < 2d, \\ 0 & \text{if } 2d \le 3r. \end{cases}$$
   In particular, $S_d(n, d) \ge 0$ for all $n \ge 0$ and $d \ge 1$, and $S_d(n, 2) = 1$ whenever $n$ is odd.
3. For every $n \ge 0$, $H(2n)^3 \mid H(n)^3 H(3n)$, so $a(n) \in \mathbb{Z}_{>0}$.
4. For every $n \ge 1$, $2 \mid a(n)$ (and hence $4 \mid a(n)^2$).

*Proof.*
1. Writing $m = Q d + R$ ($R = m \bmod d$), replacing $j$ by $Q - 1 - j$ for $0 \le j < Q$ gives $m - (j+1)d = (Q - 1 - j)d + R$. Since $2 \sum_{j=0}^{Q-1} (Q - 1 - j) = Q(Q - 1)$, doubling yields $2\, T(m, d) = Q(Q - 1)d + 2QR = Q(Qd + R + R - d) = Q(m + R - d)$.
2. Substituting $n = qd + r$ into (1) gives the exact division/remainder values for $n, 2n, 3n$ modulo $d$:
   - $\lfloor 2n/d \rfloor = 2q + \mathbf{1}_{2r \ge d}$ and $(2n \bmod d) = 2r - d\,\mathbf{1}_{2r \ge d}$;
   - $\lfloor 3n/d \rfloor = 3q + \mathbf{1}_{3r \ge d} + \mathbf{1}_{3r \ge 2d}$ and $(3n \bmod d) = 3r - d\,\mathbf{1}_{3r \ge d} - d\,\mathbf{1}_{3r \ge 2d}$.
   Evaluating $2 S_d(n, d) = 3(2T(n, d)) + 2T(3n, d) - 3(2T(2n, d))$ in each of the four intervals $3r < d$, $d \le 3r$ with $2r < d$, $d \le 2r$ with $3r < 2d$, and $2d \le 3r$ cancels all $q$-terms identically and produces $0$, $2(3r - d)$, $2(2d - 3r)$, and $0$ respectively. In all four cases the value is $\ge 0$. At $d = 2$ with $n$ odd ($r = 1$), $d \le 2r$ and $3r = 3 < 4 = 2d$, giving $S_d(n, 2) = 4 - 3 = 1$.
3. For any prime $p$ and $m \ge 0$, Legendre's formula applied to $H(m) = \prod_{k=0}^{m-1} k!$ gives
   $$v_p(H(m)) = \sum_{k=0}^{m-1} \sum_{e \ge 1} \left\lfloor \frac{k}{p^e} \right\rfloor = \sum_{e \ge 1} \sum_{j=1}^{\lfloor m/p^e \rfloor} (m - j p^e) = \sum_{e \ge 1} T(m, p^e).$$
   By (2), $v_p(H(n)^3 H(3n)) - v_p(H(2n)^3) = \sum_{e \ge 1} S_d(n, p^e) \ge 0$ for every prime $p$. Hence $H(2n)^3 \mid H(n)^3 H(3n)$ in $\mathbb{Z}$.
4. At $p = 2$ and odd $n$, $v_2(a(n)) = \sum_{e \ge 1} S_d(n, 2^e) \ge S_d(n, 2) = 1$, so $2 \mid a(n)$. For general $n \ge 1$, write $n = 2^r m$ with $m$ odd and proceed by induction on $r$ using Lemma 2 below at $p = 2$: since $H_2^*(2M)$ is odd, $a(2M) H_2^*(4M)^3 = a(M)^2 H_2^*(2M)^3 H_2^*(6M)$ with $2 \mid a(M)$ implies $2 \mid a(2M)$. $\square$

*(Remark: $S_d(n, d) \ge 0$ is the classic Landau-criterion positivity of the step function $3\lfloor x\rfloor + \lfloor 3x\rfloor - 3\lfloor 2x\rfloor \ge 0$, integrated from $0$ to $n/d$.)*

---

## 3. Cleared Integer Identity via Prime-Coprime Hyperfactorials

For any prime $p$ and integer $m \ge 0$, define the **$p$-coprime hyperfactorial**
$$H_p^*(m) := \prod_{\substack{1 \le t < m \\ p \nmid t}} t^{\,m - t},$$
so that $\gcd\bigl(H_p^*(m), p\bigr) = 1$.

### Lemma 2 (Hyperfactorial Splitting & Cleared Identity)
For every prime $p$ and integer $N \ge 0$:
1. $H(pN) = p^{\,p \binom{N}{2}} \, H(N)^p \, H_p^*(pN)$.
2. $a(pN) \, H_p^*(2pN)^3 = a(N)^p \, H_p^*(pN)^3 \, H_p^*(3pN)$.

*Proof.*
1. Split $H(pN) = \prod_{t=1}^{pN-1} t^{pN - t}$ into $p \mid t$ and $p \nmid t$. Writing $t = p s$ ($1 \le s < N$) in the divisible part yields
   $$\prod_{s=1}^{N-1} (p s)^{p(N - s)} = p^{\sum_{s=1}^{N-1} p(N-s)} \left(\prod_{s=1}^{N-1} s^{N-s}\right)^p = p^{\,p\binom{N}{2}} H(N)^p.$$
2. Note the exact combinatorial identity for all $N \ge 0$:
   $$3\binom{N}{2} + \binom{3N}{2} - 3\binom{2N}{2} = \frac{3N(N-1) + 3N(3N-1) - 6N(2N-1)}{2} = 0.$$
   Multiplying $a(pN) H(2pN)^3 = H(pN)^3 H(3pN)$ by $H_p^*(2pN)^3$ and substituting (1) for $N$, $2N$, and $3N$, the powers of $p$ on both sides match identically and $H(2N)^{3p} = \bigl(H(N)^3 H(3N) / a(N)\bigr)^p$ cancels cleanly, leaving the integer equality $a(pN) H_p^*(2pN)^3 = a(N)^p H_p^*(pN)^3 H_p^*(3pN)$. $\square$

Therefore, setting $M = p N$ (where $N = n p^{r-1}$, so $p N = n p^r$), to prove $a(pN) \equiv a(N)^p \pmod{p^E}$ it suffices to prove the **coprime ratio congruence**
$$H_p^*(M)^3 H_p^*(3M) \equiv H_p^*(2M)^3 \pmod{p^E},$$
except for $p = 2$, where we prove the coprime ratio congruence modulo $2^{4r-2}$ and multiply by $4 \mid a(N)^2$ from Lemma 1(4) to reach modulo $2^{4r}$!

---

## 4. Unit-Group Factorization and Algebraic Pairing

Fix a prime $p$, an exponent $E \ge 1$, and $M = p N$ ($N \ge 1$). For every $t$ with $p \nmid t$, $t$ represents a unit in $(\mathbb{Z}/p^E\mathbb{Z})^\times$; define `unitPow(t, z)` to be $(t \bmod p^E)^z \in (\mathbb{Z}/p^E\mathbb{Z})^\times$ for $p \nmid t$ and $1$ for $p \mid t$. Define the ratio unit
$$R := H_p^*(M)^3 H_p^*(3M) H_p^*(2M)^{-3} \in (\mathbb{Z}/p^E\mathbb{Z})^\times,$$
and for $1 \le u < M$ define
$$T(u) := \text{unitPow}(u, -u) \cdot \text{unitPow}(M+u, 2u - M) \cdot \text{unitPow}(2M+u, M - u) \in (\mathbb{Z}/p^E\mathbb{Z})^\times.$$

### Lemma 3 (Residue-Block Consolidation and Exact Pairing Identity)
1. Partitioning $[0, 3M)$ into $[0, M)$, $[M, 2M)$, $[2M, 3M)$ and shifting $t \mapsto u$, $M+u$, $2M+u$ gives
   $$R = \prod_{u=1}^{M-1} T(u) \qquad \text{in } (\mathbb{Z}/p^E\mathbb{Z})^\times.$$
2. For any $1 \le u < M$ with $p \nmid u$, set $x := M u^{-1} \in \mathbb{Z}/p^E\mathbb{Z}$ (note $x^E = 0$, so $1 \pm x, 1 \pm 2x, 1 - 3x, 1 - x^2$ are all units in $\mathbb{Z}/p^E\mathbb{Z}$). Then in $\mathbb{Z}/p^E\mathbb{Z}$:
   $$T(u)\, T(M - u) = (1 + \delta_A)^u (1 + \delta_B)^M,$$
   where
   $$\delta_A := \frac{3 x^3 (x - 2)}{(1 + 2x)(1 - 2x)^2}, \qquad \delta_B := \frac{-3 x^2}{1 - x^2}.$$

*Proof.*
1. For each $0 \le u < M$, the $u$-exponents combine as $3(M-u) + (3M-u) - 3(2M-u) = -u$, the $(M+u)$-exponents as $(2M-u) - 3(M-u) = 2u - M$, and the $(2M+u)$-exponent is $M - u$. At $u = 0$, $p \mid M$ forces $p \mid 0, M, 2M$, so $T(0) = 1$, leaving $\prod_{u=1}^{M-1} T(u)$.
2. Write $U = (u \bmod p^E)$ and $-U = (-u \bmod p^E)$. Since $u + (M+u) + (2M+u)$ exponents sum to $-u + (2u - M) + (M - u) = 0$ and $(M-u)$ exponents sum to $(u-M) + (M-2u) + u = 0$, all factors of $U$ and $-U$ cancel out:
   $$T(u) = (1 + x)^{2u - M} (1 + 2x)^{M - u}, \qquad T(M - u) = (1 - x)^{u - M} (1 - 2x)^{M - 2u} (1 - 3x)^u.$$
   Grouping exponents of $u$ and $M$ gives $T(u) T(M - u) = A^u B^M$ with
   $$A = \frac{(1 + x)^2 (1 - x) (1 - 3x)}{(1 + 2x)(1 - 2x)^2}, \qquad B = \frac{(1 + 2x)(1 - 2x)}{(1 + x)(1 - x)}.$$
   Direct polynomial expansion yields:
   $$(1+x)^2(1-x)(1-3x) - (1+2x)(1-2x)^2 = (1 - 2x - 4x^2 + 2x^3 + 3x^4) - (1 - 2x - 4x^2 + 8x^3) = 3x^3(x - 2),$$
   $$(1+2x)(1-2x) - (1+x)(1-x) = (1 - 4x^2) - (1 - x^2) = -3x^2,$$
   so $A = 1 + \delta_A$ and $B = 1 + \delta_B$. $\square$

---

## 5. Nilpotent Collapse and Inverse-Square Block Sums

Suppose $p^{k+1} \mid M$ (for $N = n p^{r-1}$, we take $k = r - 1$). Set the target exponent $E$ as:
$$E = \begin{cases} 4k + 4 & \text{if } p \ge 5, \\ 4k + 5 & \text{if } p = 3, \\ 4k + 2 & \text{if } p = 2. \end{cases}$$

### Lemma 4 (Nilpotent Collapse of $T(u) T(M - u)$)
Under each choice $(p, E)$ above, in $\mathbb{Z}/p^E\mathbb{Z}$:
1. $3 x^4 = 0$, $3 M x^4 = 0$, $\delta_A^2 = \delta_B^2 = \delta_A \delta_B = 0$.
2. For all $1 \le u < M$:
   $$T(u)\, T(M - u) = 1 + (-9 M^3) \cdot \begin{cases} u^{-2} & p \nmid u, \\ 0 & p \mid u. \end{cases}$$
3. $(-9 M^3)^2 = 0$, so for any $L$,
   $$\prod_{u=1}^{L-1} T(u)\, T(M - u) = 1 + (-9 M^3) \sum_{\substack{1 \le u < L \\ p \nmid u}} u^{-2} \qquad \text{in } \mathbb{Z}/p^E\mathbb{Z}.$$

*Proof.* Since $p^{k+1} \mid M$ and $u$ is a unit when $p \nmid u$, $x$ is a multiple of $p^{k+1}$, $\delta_A$ is a multiple of $3 p^{3(k+1)}$, and $\delta_B$ is a multiple of $3 p^{2(k+1)}$. Checking $v_p$-lower bounds:
- For $p \ge 5$ ($E = 4k + 4$): $v_p(x^4) \ge 4k + 4 = E$; $v_p(\delta_A^2) \ge 6k + 6 \ge E$; $v_p(\delta_B^2) \ge 4k + 4 = E$; $v_p(\delta_A \delta_B) \ge 5k + 5 \ge E$; $v_p(M^6) \ge 6k + 6 \ge E$.
- For $p = 3$ ($E = 4k + 5$): the extra factors of $3$ in $\delta_A, \delta_B$, and $9 = 3^2$ give $v_3(3 x^4) \ge 1 + 4(k+1) = E$; $v_3(\delta_A^2) \ge 2 + 6(k+1) \ge E$; $v_3(\delta_B^2) \ge 2 + 4(k+1) = 4k + 6 > E$; $v_3(\delta_A \delta_B) \ge 2 + 5(k+1) \ge E$; $v_3(81 M^6) \ge 4 + 6(k+1) \ge E$.
- For $p = 2$ ($E = 4k + 2$): $v_2(x^4) \ge 4k + 4 > E$; $v_2(\delta_A^2) \ge 6k + 6 > E$; $v_2(\delta_B^2) \ge 4k + 4 > E$; $v_2(\delta_A \delta_B) \ge 5k + 5 > E$; $v_2(M^6) \ge 6k + 6 > E$.

Now $3 x^4 = 0$ reduces $(1 + 2x)(1 - 2x)^2 \delta_A = 3 x^3(x - 2) = -6 x^3 = (1 + 2x)(1 - 2x)^2 (-6 x^3)$, so cancelling the unit gives $\delta_A = -6 x^3$. Similarly $3 M x^4 = 0$ gives $M \delta_B = -3 M x^2$. Since $\delta_A^2 = \delta_B^2 = 0$, the binomial expansion truncates linearly: $(1 + \delta_A)^u = 1 + u \delta_A = 1 - 6 u x^3$ and $(1 + \delta_B)^M = 1 + M \delta_B = 1 - 3 M x^2$. Using $\delta_A \delta_B = 0$ and $u x = M$,
$$T(u) T(M - u) = 1 - 6 u x^3 - 3 M x^2 = 1 - 9 M x^2 = 1 + (-9 M^3) u^{-2}.$$
(For $p \mid u$, also $p \mid M - u$, so $T(u) = T(M - u) = 1$.) Part (3) follows immediately by induction on finite products using $(-9 M^3)^2 = 0$. $\square$

### Lemma 5 (Modular Inverse-Square Block Sums)
For any prime $p$, $1 \le a \le E$, and $L$ with $p^a \mid L$:
1. Reducing modulo $p^a$ maps $u \mapsto u^{-1}$ bijectively on $(\mathbb{Z}/p^a\mathbb{Z})^\times$, so
   $$\sum_{\substack{1 \le u < L \\ p \nmid u}} u^{-2} \equiv \frac{L}{p^a} \sum_{\substack{0 \le v < p^a \\ p \nmid v}} v^2 \pmod{p^a}.$$
2. $p^a \mid 6 \sum_{\substack{0 \le v < p^a \\ p \nmid v}} v^2$.

*Proof.*
1. Split $[1, L)$ into $[0, L)$ (omitting $u = 0$ since $p \mid 0$) and decompose $u = b p^a + r$ ($0 \le b < L/p^a$, $0 \le r < p^a$). Since $p \nmid u \iff p \nmid r$ and $u^{-2} \equiv r^{-2} \pmod{p^a}$, each of the $L/p^a$ blocks sums $\sum_{r \in (\mathbb{Z}/p^a\mathbb{Z})^\times} r^{-2} = \sum_{v \in (\mathbb{Z}/p^a\mathbb{Z})^\times} v^2 \pmod{p^a}$.
2. Recall $6 \sum_{v=0}^{m-1} v^2 = (m - 1) m (2m - 1)$ (proved by induction on $m$). For $a = 1$: $6 \sum_{0 \le v < p,\, p \nmid v} v^2 = (p-1)p(2p-1)$, which is divisible by $p$. For $a \ge 2$: splitting out $v = p w$ ($0 \le w < p^{a-1}$) gives
   $$6 \sum_{\substack{0 \le v < p^a \\ p \nmid v}} v^2 = (p^a - 1) p^a (2 p^a - 1) - p^2 \cdot (p^{a-1} - 1) p^{a-1} (2 p^{a-1} - 1),$$
   and both terms are manifestly divisible by $p^a$. $\square$

---

## 6. Proof of Theorems 1 and 2 (All Primes $p$)

With $N = n p^{r-1}$, $M = pN = n p^r$, and $k = r - 1$ (so $p^k \mid N$ and $p^{k+1} \mid M$), we finish the three prime regimes:

### Case 1: $p \ge 5$ ($E = 4k + 4 = 4r$)
Since $u \mapsto M - u$ permutes $\{1, \dots, M-1\}$, Lemma 3(1) and Lemma 4(3) give
$$R^2 = \prod_{u=1}^{M-1} T(u) T(M - u) = 1 + (-9 M^3) \sum_{\substack{1 \le u < M \\ p \nmid u}} u^{-2} \qquad \text{in } \mathbb{Z}/p^E\mathbb{Z}.$$
By Lemma 5 with $a = k + 1$ and $L = M$: since $p \ge 5$, $\gcd(p^{k+1}, 6) = 1$, so $p^{k+1} \mid \sum_{0 \le v < p^{k+1},\, p \nmid v} v^2$. Hence $p^{k+1}$ divides $\sum_{1 \le u < M,\, p \nmid u} u^{-2}$ in $\mathbb{Z}/p^E\mathbb{Z}$. Multiplying by $-9 M^3$ (which is a multiple of $p^{3(k+1)}$) gives a multiple of $p^{4(k+1)} = p^E = 0$, so $R^2 = 1$ in $\mathbb{Z}/p^E\mathbb{Z}$.

Finally, reducing modulo $p$ sends $M \mapsto 0$, so $T(u) \equiv u^{-u} u^{2u} u^{-u} = 1 \pmod p$ for $p \nmid u$ (and $T(u) = 1$ for $p \mid u$). Thus $R \equiv 1 \pmod p$, which implies $R + 1 \equiv 2 \not\equiv 0 \pmod p$ (since $p \ge 3$), so $R + 1$ is a unit in $\mathbb{Z}/p^E\mathbb{Z}$. From $(R + 1)(R - 1) = R^2 - 1 = 0$, cancelling $R + 1$ yields $R = 1$ in $\mathbb{Z}/p^{4r}\mathbb{Z}$. Applying Lemma 2(2) and cancelling the unit $H_p^*(2M)^3$ proves $a(n p^r) \equiv a(n p^{r-1})^p \pmod{p^{4r}}$.

### Case 2: $p = 3$ ($E = 4k + 5 = 4r + 1$ — Theorem 2)
We proceed identically in $\mathbb{Z}/3^{4k+5}\mathbb{Z}$:
- If $k = 0$ ($r = 1$, $E = 5$): $3 \mid M$ and $9 = 3^2$, so $v_3(-9 M^3) \ge 2 + 3 = 5 = E$, making $-9 M^3 = 0$ and $R^2 = 1$ immediately.
- If $k = k' + 1 \ge 1$ ($E = 4k' + 9$): by Lemma 5(2) with $a = k' + 1$ and $\gcd(3^{k'+1}, 2) = 1$, we have $3^{k'} \mid \sum_{0 \le v < 3^{k'+1},\, 3 \nmid v} v^2$. Multiplying by $M / 3^{k'+1}$ (which is divisible by $3$ since $3^{k'+2} \mid M$) shows that $3^{k'+1}$ divides $\sum_{1 \le u < M,\, 3 \nmid u} u^{-2}$. Since $v_3(-9 M^3) \ge 2 + 3(k'+2)$, the product $-9 M^3 \sum u^{-2}$ has valuation at least $2 + 3(k'+2) + (k'+1) = 4k' + 9 = E$, so it vanishes in $\mathbb{Z}/3^E\mathbb{Z}$ and $R^2 = 1$.

Again $R \equiv 1 \pmod 3$, so $R + 1 \equiv 2 \pmod 3$ is a unit in $\mathbb{Z}/3^{4r+1}\mathbb{Z}$, forcing $R = 1$. By Lemma 2(2), $a(n \cdot 3^r) \equiv a(n \cdot 3^{r-1})^3 \pmod{3^{4r+1}}$ (and reducing modulo $3^{4r}$ proves Theorem 1 for $p = 3$).

### Case 3: $p = 2$ ($E = 4k + 2 = 4r - 2$)
Since $M = 2N$ is even, $\{1, \dots, 2N-1\}$ splits as $\{1, \dots, N-1\} \sqcup \{N\} \sqcup \{N+1, \dots, 2N-1\}$, and pairing $u \leftrightarrow 2N - u$ gives directly (without squaring $R$!)
$$R = T(N) \prod_{u=1}^{N-1} T(u) T(2N - u) \qquad \text{in } (\mathbb{Z}/2^E\mathbb{Z})^\times.$$
- If $k = 0$ ($r = 1$, $E = 2$): since $2 \mid M$ and $E = 2 < 3$, $-9 M^3 = 0$ in $\mathbb{Z}/4\mathbb{Z}$, so $\prod_{u=1}^{N-1} T(u) T(2N - u) = 1$. For the middle term $T(N)$: if $2 \mid N$, then $T(N) = 1$; if $2 \nmid N$, then $2N - M = 0$, $M - N = N$, and $2M + N = 4N + N \equiv N \pmod 4$, so $T(N) = N^{-N} \cdot 1 \cdot (2M + N)^N = 1$ in $\mathbb{Z}/4\mathbb{Z}$. Hence $R = 1 \pmod{2^2}$.
- If $k = k' + 1 \ge 1$ ($E = 4k' + 6$): since $2^{k'+1} \mid N$, $N$ is even, so $T(N) = 1$. Lemma 4(3) gives $R = 1 + (-9 M^3) \sum_{1 \le u < N,\, 2 \nmid u} u^{-2}$ in $\mathbb{Z}/2^E\mathbb{Z}$. Applying Lemma 5 with $p = 2$, $a = k'+1$, $L = N$, and $\gcd(2^{k'+1}, 3) = 1$ yields $2^{k'+1} \mid 2 \sum_{0 \le v < 2^{k'+1},\, 2 \nmid v} v^2$, hence $2^{k'} \mid \sum_{0 \le v < 2^{k'+1},\, 2 \nmid v} v^2$ and $2^{k'} \mid \sum_{1 \le u < N,\, 2 \nmid u} u^{-2}$ in $\mathbb{Z}/2^E\mathbb{Z}$. Since $2^{k'+2} \mid M$, we have $2^{3(k'+2) + k'} = 2^{4k'+6} = 2^E \mid -9 M^3 \sum u^{-2}$, so $R = 1$ in $\mathbb{Z}/2^{4r-2}\mathbb{Z}$.

Thus in all cases $H_2^*(2N)^3 H_2^*(6N) - H_2^*(4N)^3$ is divisible by $2^{4r-2}$. By Lemma 1(4), $2 \mid a(N)$, so $2^2 \mid a(N)^2$. Multiplying via Lemma 2(2) gives
$$2^{4r} \;\Big|\; a(N)^2 \bigl(H_2^*(2N)^3 H_2^*(6N) - H_2^*(4N)^3\bigr) = \bigl(a(2N) - a(N)^2\bigr) H_2^*(4N)^3.$$
Since $H_2^*(4N)^3$ is odd, it is invertible modulo $2^{4r}$, concluding $a(n \cdot 2^r) \equiv a(n \cdot 2^{r-1})^2 \pmod{2^{4r}}$. $\square$
