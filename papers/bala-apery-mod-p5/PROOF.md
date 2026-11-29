# Proof of Peter Bala's Modulo $p^5$ Supercongruence Conjectures for the Apéry Numbers and Disproof of OEIS A357567 Conjecture 4

## 1. Statements Resolved

Let the two classical Apéry number sequences (arising in Apéry's irrationality proofs for $\zeta(3)$ and $\zeta(2)$) be
$$A(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2 \quad (\text{OEIS A005259}), \qquad B(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k} \quad (\text{OEIS A005258}).$$

In his October 27, 2022 manuscript *Some conjectural supercongruences for the Apéry numbers* (linked on OEIS A357956) and across ten OEIS entries (`A212334`, `A357507`, `A352655`, `A357506`, `A357567`, `A357956`, `A357957`, `A357958`, `A357959`, `A357960`), Peter Bala conjectured a unified table of **12 sequences** (six linear combinations **C1(a)–C6(a)** and six companion products/quotients **C1(b)–C6(b)**) satisfying $u(p) \equiv u(1) \pmod{p^5}$ for all primes $p \ge 5$ (and $p \ge 3$ in `A357507`, `A357506`, and `A357960`), together with an additional divisibility conjecture (`A357567` Conjecture 4) asserting that $n^5 \mid \bigl(3^{42} A(n)^{25} - 5^{25} B(n)^{42}\bigr)$ for all $n = 3^i 5^j$ (OEIS A003593).

### Main Results Proved in This Document

1. **Theorem 1 (Master Apéry $\bmod p^5$ Theorem).** For every prime $p \ge 5$, let $H_2 = \sum_{k=1}^{p-1} k^{-2} \in \mathbb{Z}_{(p)}$ and $W = p^2 H_2 \in p^3 \mathbb{Z}_{(p)}$. Then in $\mathbb{Z}_{(p)}$ (equivalently, modulo $p^5$):
   $$\begin{aligned}
   A(p - 1) &\equiv 1 + W \pmod{p^5}, \\
   A(p) &\equiv 5 - 7W \pmod{p^5}, \\
   2 B(p - 1) &\equiv 2 + 5W \pmod{p^5}, \\
   2 B(p) &\equiv 6 - 5W \pmod{p^5}.
   \end{aligned}$$
2. **Corollary 2 (Unified Proof & Unconditional Lean 4 Formalization of All 12 Modulo $p^5$ Congruences C1(a)–C6(b)).** Every sequence in Peter Bala's 12-row table satisfies $u(p) \equiv u(1) \pmod{p^5}$ for all primes $p \ge 5$; moreover, the congruence holds at $p = 3$ for `A357507`, `A357506`, and `A357960` (matching their OEIS threshold $p \ge 3$), as well as for the cleared-denominator integer forms of `A357567` Conjecture 3 and unscaled `A212334` (whose OEIS statements assume $p \ge 5$). For the rational quotient forms C3(b) and C4(b), both the cross-multiplied integer congruences and the $\mathbb{Z}_{(p)}$-quotient congruences hold for all primes $p \ge 5$. More generally, for any integers $a, b$ and any pair $(U, V)$ from $\{A(n), A(n-1), B(n), B(n-1)\}$ whose linear combination $a U(n) + b V(n)$ annihilates the $W$-term, both the linear combination $a U(p) + b V(p)$ and Bala's companion product $U(p)^{a U(1)} V(p)^{b V(1)}$ (or cleared-denominator difference when $b < 0$) satisfy $u(p) \equiv u(1) \pmod{p^5}$.
3. **Theorem 3 (Unconditional Disproof of OEIS A357567 Conjecture 4 at Powers of $3$).** Let $u(n) = 3^{42} A(n)^{25} - 5^{25} B(n)^{42}$. Then for **every** integer $i \ge 1$,
   $$v_3\bigl(u(3^i)\bigr) = 45.$$
   Consequently, for every $i \ge 10$ (in particular at the smallest $3$-power counterexample $n = 3^{10} = 59049 \in \text{A003593}$), $3^{50} \mid n^5$ whereas $3^{46} \nmid u(n)$, so $n^5 \nmid u(n)$. Thus OEIS A357567 Conjecture 4 is **false**.
4. **Theorem 4 (Characterization of OEIS A357567 Conjecture 4 Outside the $(i \ge 10, j \ge 7)$ Corner & Unique Minimal Counterexample $46875$).** See the dedicated section below: defining the 58-element region $S_{58} = \{(i, j) \in \mathbb{N}^2 : (i=0 \land j \le 6) \lor (1 \le i \le 8 \land j \le 5) \lor (i=9 \land j \le 2)\}$, we prove $(3^i 5^j)^5 \mid u(3^i 5^j) \iff (i, j) \in S_{58}$ for all $i \le 9 \lor j \le 6$ (and unconditionally exclude $(i \ge 10, j \ge 7)$ whenever $v_3(B(5^j)) \ne 1$, verified directly for $j \in \{7, 8, 9\}$), establishing unconditionally that every $n \in \text{A003593}$ with $n < 46875$ passes and $n = 46875 = 3^1 \cdot 5^6$ is the unique smallest counterexample.

> **Related Work & Scope Boundary:** Roberto Blanco Gómez proved all 12 first-level ($\bmod p^5$) congruences C1(a)–C6(b) and the higher prime-power towers $u(p^r) \equiv u(p^{r-1}) \pmod{p^{3r+3}}$ ($r \ge 2$, $p \ge 7$) on paper/SymPy on October 18, 2026 (`doi:10.5281/zenodo.23444846` / `23444847`, via $p$-adic Gamma expansions and creative telescoping, without Lean 4 formalization). Independently, Lean 4 formalizations of individual modulo $p^5$ entries appeared on `google-deepmind/formal-conjectures` (`tanclary` PR #8325 for `A212334`) and `lefttosolve2/open-math-agents` (`A357507`, `A352655`, `A357958`, and an unmerged PR #72263 disproving `A357567` Conjecture 4 only at $n = 3^{10} = 59049$). Our **Theorem 4** characterizes the full $(3^i 5^j)$ region outside $(i \ge 10, j \ge 7)$ and identifies the true unique smallest counterexample $46875 = 3^1 \cdot 5^6$, while **Theorem 1 & Corollary 2** provide a unified elementary proof (zero $\log \Gamma_p$, zero Bernoulli numbers, zero telescoping certificates) and the first unconditional Lean 4 formalization of `A357506`, `A357567` (Conj 1 & 3), `A357956`, `A357957`, `A357959`, and `A357960`. The $r \ge 2$ towers at $p = 5$ (and $p = 3$ where claimed) remain open in the literature, and Lean 4 formalization of $r \ge 2$ for C1(b) & C2–C6 is left for future work.

---

## 2. Proof of Theorem 1 (Master Apéry $\bmod p^5$ Theorem)

For $p = 5$, we verify directly by exact integer arithmetic modulo $5^5 = 3125$:
- $A(4) = 33001$, $A(5) = 819005$, $B(4) = 1251$, $B(5) = 11253$.
- In $\mathbb{Z}/3125\mathbb{Z}$, $H_2 = 1 + \frac{1}{4} + \frac{1}{9} + \frac{1}{16} = \frac{205}{144} \equiv 1195 \pmod{3125}$ (since $144 \cdot 1195 = 172080 = 55 \cdot 3125 + 205$), so $W = 25 H_2 \equiv 25 \cdot 1195 = 29875 = 9 \cdot 3125 + 1750 \equiv 1750 \pmod{3125}$.
- Checking all four congruences modulo $3125$:
  - $A(4) = 33001 = 10 \cdot 3125 + 1751 \equiv 1 + 1750 = 1 + W \pmod{3125}$;
  - $A(5) = 819005 = 262 \cdot 3125 + 255 \equiv 5 - 7 \cdot 1750 = -12245 = -4 \cdot 3125 + 255 \pmod{3125}$;
  - $2 B(4) = 2502 \equiv 2 + 5 \cdot 1750 = 8752 = 2 \cdot 3125 + 2502 \pmod{3125}$;
  - $2 B(5) = 22506 = 7 \cdot 3125 + 631 \equiv 6 - 5 \cdot 1750 = -8744 = -3 \cdot 3125 + 631 \pmod{3125}$.

From now on, assume **$p \ge 7$ is prime**. Every integer $1 \le k \le p - 1$ is invertible in $\mathbb{Z}_{(p)}$ and in $\mathbb{Z}/p^5\mathbb{Z}$. Write
$$H_s = \sum_{k=1}^{p-1} \frac{1}{k^s} \quad (s \ge 1), \qquad H_{k-1}^{(s)} = \sum_{j=1}^{k-1} \frac{1}{j^s}, \qquad e_m = \sum_{1 \le i_1 < \dots < i_m < p} \frac{1}{i_1 \cdots i_m}, \qquad e_2(k-1) = \sum_{1 \le i < j < k} \frac{1}{ij},$$
and define the double harmonic sums
$$S_{2,1} = \sum_{1 \le j < k < p} \frac{1}{j k^2} = \sum_{k=1}^{p-1} \frac{H_{k-1}^{(1)}}{k^2}, \qquad S_{2,2} = \sum_{1 \le j < k < p} \frac{1}{j^2 k^2}, \qquad S_{3,1} = \sum_{1 \le j < k < p} \frac{1}{j k^3}.$$

### Lemma 1 (Dual Binomial Identity for $B(n)$)
For every integer $n \ge 0$,
$$B(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k} = \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{n+k}{k}^2.$$

*Proof.* First observe that by induction on $d \ge 0$, the $d$-th forward difference of $m \mapsto \binom{a+m}{n}$ satisfies
$$\sum_{m=0}^{d} (-1)^{d-m} \binom{d}{m} \binom{a+m}{n} = \binom{a}{n-d} \qquad (0 \le d \le n).$$
Indeed, for $d = 0$ both sides equal $\binom{a}{n}$; for the step $d \to d+1$, Pascal's identity $\binom{d+1}{m} = \binom{d}{m} + \binom{d}{m-1}$ splits the sum into
$$\sum_{m=0}^{d} (-1)^{d-m} \binom{d}{m} \binom{a+1+m}{n} - \sum_{m=0}^{d} (-1)^{d-m} \binom{d}{m} \binom{a+m}{n} = \binom{a+1}{n-d} - \binom{a}{n-d} = \binom{a}{n-d-1}.$$
Now expand one factor of $\binom{n+k}{k}$ in the RHS via Chu–Vandermonde, $\binom{n+k}{k} = \sum_{j=0}^{k} \binom{n}{j} \binom{k}{j}$ (from $\binom{n+k}{k} = \sum_{j=0}^{k} \binom{n}{j}\binom{k}{k-j}$), swap the order of summation, and apply $\binom{n}{k}\binom{k}{j} = \binom{n}{j}\binom{n-j}{k-j}$:
$$\begin{aligned}
\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{n+k}{k}^2
&= \sum_{j=0}^{n} \binom{n}{j} \sum_{k=j}^{n} (-1)^{n-k} \binom{n}{k} \binom{k}{j} \binom{n+k}{n} \\
&= \sum_{j=0}^{n} \binom{n}{j}^2 \sum_{m=0}^{n-j} (-1)^{(n-j)-m} \binom{n-j}{m} \binom{n+j+m}{n} \\
&= \sum_{j=0}^{n} \binom{n}{j}^2 \binom{n+j}{j} = B(n). \qquad \square
\end{aligned}$$

### Lemma 2 (Elementary Harmonic Congruences for $p \ge 7$)
For every prime $p \ge 7$:
1. $H_s \equiv 0 \pmod p$ for $s \in \{1, 2, 3, 4\}$.
2. $H_3 \equiv 0 \pmod{p^2}$.
3. $2 H_1 + p H_2 \equiv 0 \pmod{p^4}$; in particular $p^2 \mid H_1$ and $2 p H_1 \equiv -p^2 H_2 = -W \pmod{p^5}$.
4. $S_{2,2} \equiv 0 \pmod p$ and $S_{3,1} \equiv 0 \pmod p$.

*Proof.*
1. The multiplicative group $(\mathbb{Z}/p\mathbb{Z})^\times$ is cyclic of order $p - 1 \ge 6$, so a generator $g$ satisfies $g^s \not\equiv 1 \pmod p$ for $1 \le s \le 4$. Since $k \mapsto g k$ permutes $(\mathbb{Z}/p\mathbb{Z})^\times$, $g^{-s} H_s \equiv H_s \pmod p$, forcing $H_s \equiv 0 \pmod p$.
2. For each $1 \le k \le p-1$,
   $$k^3 (p-k)^3 \left(\frac{1}{k^3} + \frac{1}{(p-k)^3}\right) = (p-k)^3 + k^3 = p^3 - 3 p^2 k + 3 p k^2 \equiv 3 p k^2 \pmod{p^2},$$
   and $k^3 (p-k)^3 \equiv -k^6 \pmod p$, so $k^{-3} + (p-k)^{-3} \equiv -3 p k^{-4} \pmod{p^2}$. Summing over $1 \le k \le p-1$ yields $2 H_3 \equiv -3 p H_4 \equiv 0 \pmod{p^2}$ by (1). Since $\gcd(2, p) = 1$, $p^2 \mid H_3$.
3. For each $1 \le k \le p-1$, one has the exact rational identity
   $$\frac{1}{k} + \frac{1}{p - k} + \frac{p}{k^2} + \frac{p^2}{k^3} + \frac{p^3}{k^4} = \frac{p^4}{k^4 (p - k)}.$$
   Indeed, multiplying by $k^4(p-k)$ gives $p k^3 + (p-k)(p k^2 + p^2 k + p^3) = p^4$. Summing over $1 \le k \le p-1$ gives $2 H_1 + p H_2 + p^2 H_3 + p^3 H_4 \equiv 0 \pmod{p^4}$. Since $p^2 \mid H_3$ and $p \mid H_4$, both $p^2 H_3$ and $p^3 H_4$ vanish modulo $p^4$, yielding $2 H_1 + p H_2 \equiv 0 \pmod{p^4}$. Because $p \mid H_2$ and $p$ is odd, $p^2 \mid H_1$, and multiplying by $p$ gives $2 p H_1 \equiv -p^2 H_2 = -W \pmod{p^5}$.
4. By symmetry, $2 S_{2,2} = H_2^2 - H_4 \equiv 0 \pmod p$, so $S_{2,2} \equiv 0 \pmod p$. Similarly, writing $S_{1,3} = \sum_{1 \le j < k < p} j^{-3} k^{-1}$, we have $S_{3,1} + S_{1,3} = H_1 H_3 - H_4 \equiv 0 \pmod p$. The involution $(j, k) \mapsto (p - k, p - j)$ on $\{1 \le j < k < p\}$ maps $j^{-1} k^{-3} \mapsto (p-k)^{-1}(p-j)^{-3} \equiv (-k)^{-1}(-j)^{-3} = j^{-3} k^{-1} \pmod p$, so $S_{3,1} \equiv S_{1,3} \pmod p$. Thus $2 S_{3,1} \equiv 0 \pmod p$, hence $S_{3,1} \equiv 0 \pmod p$. $\square$

### Lemma 3 (Generalized Central Binomials $\binom{ap}{p} \pmod{p^5}$)
For every prime $p \ge 7$ and every integer $a \ge 1$,
$$\binom{ap}{p} \equiv a - \frac{a^2(a - 1)}{2} W \pmod{p^5}.$$
In particular:
1. $\binom{2p}{p} \equiv 2 - 2 W \pmod{p^5}$.
2. $-3 \binom{p}{p} + 3 \binom{2p}{p} - \binom{3p}{p} \equiv 3 W \pmod{p^5}$.
3. $4 \binom{p}{p} - 6 \binom{2p}{p} + 4 \binom{3p}{p} - \binom{4p}{p} \equiv 0 \pmod{p^5}$.

*Proof.* Set $c = a - 1$. Writing out $\binom{ap}{p}$ gives
$$\binom{ap}{p} = \frac{ap}{p} \prod_{k=1}^{p-1} \frac{ap - k}{p - k} = a \prod_{k=1}^{p-1} \frac{c p + (p - k)}{p - k} = a \prod_{k=1}^{p-1} \left(1 + \frac{c p}{k}\right) = a \sum_{m=0}^{p-1} (c p)^m e_m.$$
By Newton's identities for the elementary symmetric polynomials $e_m$ of $\{1^{-1}, 2^{-1}, \dots, (p-1)^{-1}\}$ in $\mathbb{Z}_{(p)}$ (noting $2, 3, 4$ are units in $\mathbb{Z}_{(p)}$ since $p \ge 7$):
- $e_1 = H_1$, so $p^2 \mid e_1$ and $2 p e_1 \equiv -W \pmod{p^5}$.
- $2 e_2 = e_1 H_1 - H_2 = H_1^2 - H_2$. Since $p^2 \mid H_1$, we have $p^4 \mid H_1^2$, so $2 e_2 \equiv -H_2 \pmod{p^4}$; in particular $p \mid e_2$ and $2 p^2 e_2 \equiv -p^2 H_2 = -W \pmod{p^5}$.
- $3 e_3 = e_2 H_1 - e_1 H_2 + H_3$. Each term on the right is divisible by $p^2$ ($p \mid e_2$ and $p^2 \mid H_1$; $p^2 \mid e_1$ and $p \mid H_2$; $p^2 \mid H_3$), so $p^2 \mid e_3$ and hence $p^3 e_3 \equiv 0 \pmod{p^5}$.
- $4 e_4 = e_3 H_1 - e_2 H_2 + e_1 H_3 - H_4$. Each term on the right is divisible by $p$, so $p \mid e_4$ and hence $p^4 e_4 \equiv 0 \pmod{p^5}$.
- For $m \ge 5$, $(cp)^m e_m \equiv 0 \pmod{p^5}$ trivially.

Therefore
$$\binom{ap}{p} \equiv a + a c p e_1 + a c^2 p^2 e_2 \equiv a - \frac{a c + a c^2}{2} W = a - \frac{a^2(a-1)}{2} W \pmod{p^5}.$$
Evaluating at $a = 1, 2, 3, 4$ yields $\binom{p}{p} = 1$, $\binom{2p}{p} \equiv 2 - 2W$, $\binom{3p}{p} \equiv 3 - 9W$, and $\binom{4p}{p} \equiv 4 - 24W \pmod{p^5}$. The three consequences follow immediately:
- $-3(1) + 3(2 - 2W) - (3 - 9W) = 3W$,
- $4(1) - 6(2 - 2W) + 4(3 - 9W) - (4 - 24W) = (4 - 12 + 12 - 4) + (12 - 36 + 24) W = 0$. $\square$

### Lemma 4 (Multiple Harmonic Identities via the Binomial Polynomial $g(x)$)
For every prime $p \ge 7$:
1. $\displaystyle \sum_{m=1}^{p-1} \frac{(H_{m-1}^{(1)})^2}{m^2} \equiv 0 \pmod p$ and $\displaystyle \sum_{m=1}^{p-1} \frac{e_2(m-1)}{m^2} \equiv 0 \pmod p$.
2. $\displaystyle 2 p^3 S_{2,1} \equiv 3 W \pmod{p^5}$.

*Proof.* Define $g(x) = \sum_{k=1}^{p-1} g_k x^k \in \mathbb{Z}[x]$ by $g_k = \frac{(-1)^k \binom{p}{k}}{p}$. Since $p$ is odd,
$$p \cdot g(x) = (1 - x)^p - 1 + x^p.$$
For $1 \le k \le p - 1$,
$$g_k = \frac{(-1)^k}{k} \binom{p-1}{k-1} = -\frac{1}{k} \prod_{j=1}^{k-1} \left(1 - \frac{p}{j}\right) \equiv -\frac{1}{k} + \frac{p}{k} H_{k-1}^{(1)} \pmod{p^2}.$$
Set $f(x) = \sum_{k=1}^{p-1} (-k^{-1}) x^k$ and $d(x) = \sum_{k=1}^{p-1} (k^{-1} H_{k-1}^{(1)}) x^k$ in $\mathbb{Z}_{(p)}[x]$, so $g(x) \equiv f(x) + p d(x) \pmod{p^2}$.

First compute $[x^m] f(x)^2$ for $1 \le m \le p-1$:
$$[x^m] f(x)^2 = \sum_{i=1}^{m-1} \frac{1}{i(m-i)} = \frac{1}{m} \sum_{i=1}^{m-1} \left(\frac{1}{i} + \frac{1}{m-i}\right) = \frac{2}{m} H_{m-1}^{(1)}.$$
Also, for $1 \le m \le p - 1$, we have the reflection identity modulo $p$:
$$H_{p-m-1}^{(1)} = H_1 - \sum_{j=p-m}^{p-1} \frac{1}{j} \equiv -\sum_{u=1}^{m} \frac{1}{-u} = H_m^{(1)} = H_{m-1}^{(1)} + \frac{1}{m} \pmod p.$$

**Proof of (1).** Expand $(p \cdot g(x))^4 = \bigl((1-x)^p - 1 + x^p\bigr)^4 = \sum_{r=0}^4 \binom{4}{r} x^{rp} \bigl((1-x)^p - 1\bigr)^{4-r}$ and extract $[x^p]$.
- The $r \ge 2$ terms are divisible by $x^{2p}$, contributing $0$.
- The $r = 1$ term contributes $4 \cdot [x^0]\bigl((1-x)^p - 1\bigr)^3 = 4(1 - 1)^3 = 0$.
- The $r = 0$ term contributes $[x^p] \sum_{a=0}^4 \binom{4}{a} (-1)^{4-a} (1-x)^{ap} = \sum_{a=1}^4 \binom{4}{a} (-1)^{4-a} (-1)^p \binom{ap}{p} = 4\binom{p}{p} - 6\binom{2p}{p} + 4\binom{3p}{p} - \binom{4p}{p}$ (since $p$ is odd).

By Lemma 3(3), $p^4 [x^p] g(x)^4 \equiv 0 \pmod{p^5}$, hence $[x^p] g(x)^4 \equiv 0 \pmod p$. Because $g(x) \equiv f(x) \pmod p$ and $g_0 = f_0 = 0$:
$$\begin{aligned}
0 \equiv [x^p] f(x)^4
&= \sum_{m=1}^{p-1} \bigl([x^m] f(x)^2\bigr)\bigl([x^{p-m}] f(x)^2\bigr) \\
&\equiv \sum_{m=1}^{p-1} \left(\frac{2}{m} H_{m-1}^{(1)}\right)\left(\frac{2}{-m} \left(H_{m-1}^{(1)} + \frac{1}{m}\right)\right) \\
&= -4 \sum_{m=1}^{p-1} \frac{(H_{m-1}^{(1)})^2}{m^2} - 4 S_{3,1} \pmod p.
\end{aligned}$$
By Lemma 2(4), $S_{3,1} \equiv 0 \pmod p$. Since $\gcd(4, p) = 1$, $\sum_{m=1}^{p-1} m^{-2} (H_{m-1}^{(1)})^2 \equiv 0 \pmod p$. Finally, $2 e_2(m-1) = (H_{m-1}^{(1)})^2 - H_{m-1}^{(2)}$, so
$$2 \sum_{m=1}^{p-1} \frac{e_2(m-1)}{m^2} = \sum_{m=1}^{p-1} \frac{(H_{m-1}^{(1)})^2}{m^2} - S_{2,2} \equiv 0 - 0 = 0 \pmod p.$$

**Proof of (2).** Similarly extract $[x^p]$ from $(p \cdot g(x))^3 = \bigl((1-x)^p - 1 + x^p\bigr)^3$:
- The $r \ge 2$ terms are divisible by $x^{2p}$, contributing $0$.
- The $r = 1$ term contributes $3 \cdot [x^0]\bigl((1-x)^p - 1\bigr)^2 = 0$.
- The $r = 0$ term gives $p^3 [x^p] g(x)^3 = -3\binom{p}{p} + 3\binom{2p}{p} - \binom{3p}{p}$.

By Lemma 3(2), $p^3 [x^p] g(x)^3 \equiv 3 W \pmod{p^5}$. On the other hand, since $g(x) \equiv f(x) + p d(x) \pmod{p^2}$,
$$[x^p] g(x)^3 \equiv [x^p] f(x)^3 + 3 p [x^p]\bigl(f(x)^2 d(x)\bigr) \pmod{p^2}.$$
We evaluate both terms:
- Modulo $p$, using $d_{p-m} = (p-m)^{-1} H_{p-m-1}^{(1)} \equiv -m^{-1}(H_{m-1}^{(1)} + m^{-1}) \pmod p$:
  $$[x^p]\bigl(f(x)^2 d(x)\bigr) = \sum_{m=1}^{p-1} \bigl([x^m] f(x)^2\bigr) d_{p-m} \equiv -2 \sum_{m=1}^{p-1} \frac{(H_{m-1}^{(1)})^2}{m^2} - 2 S_{3,1} \equiv 0 \pmod p,$$
  by (1) and Lemma 2(4). Hence $3 p [x^p](f(x)^2 d(x)) \equiv 0 \pmod{p^2}$.
- Modulo $p^2$, using $-(p - m)^{-1} \equiv m^{-1} + p m^{-2} \pmod{p^2}$ (since $(p-m)(m+p) = p^2 - m^2 \equiv -m^2 \pmod{p^2}$):
  $$[x^p] f(x)^3 = \sum_{m=1}^{p-1} \bigl([x^m] f(x)^2\bigr)\left(-\frac{1}{p - m}\right) \equiv \sum_{m=1}^{p-1} \frac{2 H_{m-1}^{(1)}}{m} \left(\frac{1}{m} + \frac{p}{m^2}\right) = 2 S_{2,1} + 2 p S_{3,1} \equiv 2 S_{2,1} \pmod{p^2}.$$

Therefore $[x^p] g(x)^3 \equiv 2 S_{2,1} \pmod{p^2}$. Multiplying by $p^3$ gives $2 p^3 S_{2,1} \equiv p^3 [x^p] g(x)^3 \equiv 3 W \pmod{p^5}$. $\square$

### Completion of Proof of Theorem 1 ($p \ge 7$)

For $1 \le k \le p - 1$, write out the exact factorizations in $\mathbb{Z}_{(p)}$:
$$\binom{p-1}{k} = (-1)^k \prod_{j=1}^{k} \left(1 - \frac{p}{j}\right), \qquad \binom{p}{k} = (-1)^{k-1} \frac{p}{k} \prod_{j=1}^{k-1} \left(1 - \frac{p}{j}\right),$$
$$\binom{p-1+k}{k} = \frac{p}{k} \prod_{j=1}^{k-1} \left(1 + \frac{p}{j}\right), \qquad \binom{p+k}{k} = \left(1 + \frac{p}{k}\right) \prod_{j=1}^{k-1} \left(1 + \frac{p}{j}\right).$$

1. **$A(p - 1) \equiv 1 + W \pmod{p^5}$.** For $1 \le k \le p - 1$,
   $$\binom{p-1}{k}^2 \binom{p-1+k}{k}^2 = \frac{p^2}{k^2} \left(1 - \frac{p}{k}\right)^2 \prod_{j=1}^{k-1} \left(1 - \frac{p^2}{j^2}\right)^2 \equiv \frac{p^2}{k^2} \left(1 - \frac{2p}{k} + \frac{p^2}{k^2} - 2 p^2 H_{k-1}^{(2)}\right) \pmod{p^5}.$$
   Summing over $k = 1, \dots, p-1$ and adding the $k = 0$ term $1$:
   $$A(p - 1) \equiv 1 + p^2 H_2 - 2 p^3 H_3 + p^4 H_4 - 2 p^4 S_{2,2} \equiv 1 + W \pmod{p^5},$$
   since $p^2 \mid H_3$, $p \mid H_4$, and $p \mid S_{2,2}$ (Lemma 2).

2. **$A(p) \equiv 5 - 7 W \pmod{p^5}$.** Separate $k = 0$ (term $1$) and $k = p$ (term $\binom{2p}{p}^2$). By Lemma 3(1) and $p^3 \mid W$ (so $W^2 \equiv 0 \pmod{p^5}$):
   $$\binom{2p}{p}^2 \equiv (2 - 2W)^2 \equiv 4 - 8W \pmod{p^5}.$$
   For $1 \le k \le p - 1$,
   $$\binom{p}{k}^2 \binom{p+k}{k}^2 = \frac{p^2}{k^2} \left(1 + \frac{p}{k}\right)^2 \prod_{j=1}^{k-1} \left(1 - \frac{p^2}{j^2}\right)^2 \equiv \frac{p^2}{k^2} \left(1 + \frac{2p}{k} + \frac{p^2}{k^2} - 2 p^2 H_{k-1}^{(2)}\right) \pmod{p^5}.$$
   Summing over $k = 1, \dots, p - 1$ gives $p^2 H_2 + 2 p^3 H_3 + p^4 H_4 - 2 p^4 S_{2,2} \equiv W \pmod{p^5}$. Adding $1 + (4 - 8W)$ yields $A(p) \equiv 5 - 7 W \pmod{p^5}$.

3. **$2 B(p) \equiv 6 - 5 W \pmod{p^5}$.** Separate $k = 0$ (term $1$) and $k = p$ (term $\binom{2p}{p} \equiv 2 - 2W \pmod{p^5}$). For $1 \le k \le p - 1$,
   $$\binom{p}{k}^2 \binom{p+k}{k} = \frac{p^2}{k^2} \left(1 + \frac{p}{k}\right) \prod_{j=1}^{k-1} \left(1 - \frac{p}{j}\right)\left(1 - \frac{p^2}{j^2}\right).$$
   Modulo $p^3$, $\prod_{j=1}^{k-1}(1 - p/j) \equiv 1 - p H_{k-1}^{(1)} + p^2 e_2(k-1)$ and $\prod_{j=1}^{k-1}(1 - p^2/j^2) \equiv 1 - p^2 H_{k-1}^{(2)}$, so multiplying by $(1 + p/k)$ gives
   $$\frac{p^2}{k^2} \left[1 + p\left(\frac{1}{k} - H_{k-1}^{(1)}\right) + p^2\left(e_2(k-1) - H_{k-1}^{(2)} - \frac{H_{k-1}^{(1)}}{k}\right)\right] \pmod{p^5}.$$
   Summing over $1 \le k \le p - 1$:
   $$\sum_{k=1}^{p-1} \binom{p}{k}^2 \binom{p+k}{k} \equiv p^2 H_2 + p^3(H_3 - S_{2,1}) + p^4\left(\sum_{k=1}^{p-1} \frac{e_2(k-1)}{k^2} - S_{2,2} - S_{3,1}\right) \equiv W - p^3 S_{2,1} \pmod{p^5}$$
   by Lemmas 2 and 4(1). Adding $1 + (2 - 2W)$, multiplying by $2$, and substituting $2 p^3 S_{2,1} \equiv 3W \pmod{p^5}$ (Lemma 4(2)):
   $$2 B(p) \equiv 2(3 - W) - 2 p^3 S_{2,1} \equiv 6 - 2W - 3W = 6 - 5W \pmod{p^5}.$$

4. **$2 B(p - 1) \equiv 2 + 5 W \pmod{p^5}$.** By Lemma 1 and the fact that $p - 1$ is even,
   $$B(p - 1) = 1 + \sum_{k=1}^{p-1} (-1)^k \binom{p-1}{k} \binom{p-1+k}{k}^2.$$
   For $1 \le k \le p - 1$,
   $$(-1)^k \binom{p-1}{k} \binom{p-1+k}{k}^2 = \frac{p^2}{k^2} \left(1 - \frac{p}{k}\right) \prod_{j=1}^{k-1} \left(1 + \frac{p}{j}\right)\left(1 - \frac{p^2}{j^2}\right).$$
   Modulo $p^3$, $\prod_{j=1}^{k-1}(1 + p/j) \equiv 1 + p H_{k-1}^{(1)} + p^2 e_2(k-1)$ and $\prod_{j=1}^{k-1}(1 - p^2/j^2) \equiv 1 - p^2 H_{k-1}^{(2)}$, so multiplying by $(1 - p/k)$ gives
   $$\frac{p^2}{k^2} \left[1 + p\left(H_{k-1}^{(1)} - \frac{1}{k}\right) + p^2\left(e_2(k-1) - H_{k-1}^{(2)} - \frac{H_{k-1}^{(1)}}{k}\right)\right] \pmod{p^5}.$$
   Summing over $1 \le k \le p - 1$, applying Lemmas 2 and 4(1), adding $1$, multiplying by $2$, and using $2 p^3 S_{2,1} \equiv 3W \pmod{p^5}$ (Lemma 4(2)):
   $$2 B(p - 1) \equiv 2(1 + W) + 2 p^3 S_{2,1} \equiv 2 + 2W + 3W = 2 + 5W \pmod{p^5}. \qquad \square$$

---

## 3. Proof of Corollary 2 (All 12 Sequences C1(a)–C6(b) Modulo $p^5$)

Let $p \ge 5$ be prime and write $W = p^2 H_2 \in p^3 \mathbb{Z}_{(p)}$, so $W^2 \equiv 0 \pmod{p^5}$. By Theorem 1, each of $U \in \{A(p), A(p-1), B(p), B(p-1)\}$ satisfies $U \equiv u_0 + \alpha W \pmod{p^5}$ in $\mathbb{Z}_{(p)}$ with:
- $A(p): u_0 = 5, \alpha = -7$;
- $A(p-1): u_0 = 1, \alpha = +1$;
- $B(p): u_0 = 3, \alpha = -\frac{5}{2}$;
- $B(p-1): u_0 = 1, \alpha = +\frac{5}{2}$.

For any integer exponents $e, f \ge 1$, binomial expansion modulo $W^2 \equiv 0 \pmod{p^5}$ gives
$$(u_0 + \alpha W)^e (v_0 + \beta W)^f \equiv u_0^e v_0^f + u_0^{e-1} v_0^{f-1} (e \alpha v_0 + f \beta u_0) W \pmod{p^5}.$$
Whenever $a \alpha + b \beta = 0$, the linear combination satisfies $a U + b V \equiv a u_0 + b v_0 \pmod{p^5}$, and for $e = |a| u_0 \ge 1$, $f = |b| v_0 \ge 1$ (with cleared denominators when $a b < 0$), $e \alpha v_0 \pm f \beta u_0 = (a \alpha + b \beta) u_0 v_0 = 0$, giving all 12 rows immediately (with $p = 3$ checked directly where applicable). For row **C2(a)**, note also that $\frac{1}{2}(B(n) + B(n - 1))$ is an integer for every $n \ge 1$: since $\binom{n}{k}^2 \equiv (-1)^{n-k} \binom{n}{k} \pmod 2$, the forward-difference identity of Lemma 1 at $d = a = n$ yields
$$B(n) \equiv \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{n+k}{n} = \binom{n}{0} = 1 \pmod 2,$$
so $B(n)$ is always odd and $2 \mid (B(n) + B(n - 1))$.

| Row | Sequence $u(n)$ | OEIS | Linear/Product Cancellation of $W$ | Prime Threshold |
|---|---|---|---|---|
| **C1(a)** | $A(n) + 7 A(n-1)$ (and $a(n) = \frac{1}{12}(A(n)+7A(n-1))$) | A212334 | $(-7) + 7(1) = 0$ | $p \ge 5$ (even $p \ge 3$ for $A+7A^-$) |
| **C1(b)** | $A(n)^5 A(n-1)^7$ | A357507 | $5(-7)(1) + 7(1)(5) = 0$ | $p \ge 3$ ($p=3$: $1445^5 \cdot 73^7 \equiv 3125 \pmod{3^5}$) |
| **C2(a)** | $\frac{1}{2}(B(n) + B(n-1))$ | A352655 | $\frac{1}{2}(-\frac{5}{2} + \frac{5}{2}) = 0$ | $p \ge 5$ |
| **C2(b)** | $B(n)^3 B(n-1)$ | A357506 | $3(-\frac{5}{2})(1) + 1(\frac{5}{2})(3) = 0$ | $p \ge 3$ ($p=3$: $147^3 \cdot 19 \equiv 27 \pmod{3^5}$) |
| **C3(a)** | $5 A(n) - 14 B(n)$ | A357567 | $5(-7) - 14(-\frac{5}{2}) = 0$ | $p \ge 5$ |
| **C3(b)** | $3^{42} A(n)^{25} - 5^{25} B(n)^{42}$ (and $A(n)^{25}/B(n)^{42}$ in $\mathbb{Z}_{(p)}$) | A357567 (Conj 3) | $25(-7)(3) - 42(-\frac{5}{2})(5) = 0$ | $p \ge 3$ ($p=3$: $3^{45} \mid u(3)$) |
| **C4(a)** | $5 A(n-1) - 2 B(n-1)$ | A357956 | $5(1) - 2(\frac{5}{2}) = 0$ | $p \ge 5$ |
| **C4(b)** | $A(n-1)^5 - B(n-1)^2$ (and $A(n-1)^5/B(n-1)^2$ in $\mathbb{Z}_{(p)}$) | A357957 | $5(1)(1) - 2(\frac{5}{2})(1) = 0$ | $p \ge 5$ |
| **C5(a)** | $5 A(n) + 14 B(n-1)$ | A357958 | $5(-7) + 14(\frac{5}{2}) = 0$ | $p \ge 5$ |
| **C5(b)** | $A(n)^{25} B(n-1)^{14}$ | A357958 (Conj 3) | $25(-7)(1) + 14(\frac{5}{2})(5) = 0$ | $p \ge 5$ |
| **C6(a)** | $5 A(n-1) + 2 B(n)$ | A357959 | $5(1) + 2(-\frac{5}{2}) = 0$ | $p \ge 5$ |
| **C6(b)** | $A(n-1)^5 B(n)^6$ | A357960 | $5(1)(3) + 6(-\frac{5}{2})(1) = 0$ | $p \ge 3$ ($p=3$: $73^5 \cdot 147^6 \equiv 729 \pmod{3^5}$) |

Notice also that for **C3(b)** ($u(n) = 3^{42} A(n)^{25} - 5^{25} B(n)^{42}$), the quotient version $A(p)^{25} / B(p)^{42} \equiv 5^{25} / 3^{42} \pmod{p^5}$ holds in $\mathbb{Z}_{(p)}$ for all primes $p \ge 5$ (since $B(p) \equiv 3 \not\equiv 0 \pmod p$ for $p \ge 5$), and for **C4(b)**, $A(p-1)^5 / B(p-1)^2 \equiv 1 \pmod{p^5}$ holds in $\mathbb{Z}_{(p)}$ for all primes $p \ge 5$ (since $B(p-1) \equiv 1 \not\equiv 0 \pmod p$). $\square$

---

## 4. Proof of Theorem 3 (Unconditional Disproof of OEIS A357567 Conjecture 4)

OEIS A357567 Conjecture 4 (Peter Bala, Oct 25 2022) states that for $u(n) = 3^{42} A(n)^{25} - 5^{25} B(n)^{42}$, one has $u(n) \equiv 0 \pmod{n^5}$ for all integers $n$ of the form $3^i 5^j$ ($i, j \ge 0$, OEIS A003593). We prove this is **false** for every $n = 3^i$ with $i \ge 10$ (smallest $3$-power counterexample $n = 3^{10} = 59049$).

### Lemma 5 (3-Adic Block Congruences for Binomial Coefficients)
For every integer $i \ge 1$ and every $m \ge 0$:
1. For $0 \le m \le 3^{i-1}$, $\displaystyle \binom{3^i}{3m} \equiv \binom{3^{i-1}}{m} \pmod{3^{i+1}}$.
2. For all $m \ge 0$, $\displaystyle \binom{3^i + 3m}{3m} \equiv \binom{3^{i-1} + m}{m} \pmod{3^{i+1}}$.
3. For every $k$ with $1 \le k < 3^i$ and $3 \nmid k$, $3^i \mid \binom{3^i}{k}$.

*Proof.*
- **(3)** From $k \binom{3^i}{k} = 3^i \binom{3^i - 1}{k - 1}$ and $\gcd(k, 3^i) = 1$, it follows immediately that $3^i \mid \binom{3^i}{k}$.
- **(1)** Let $N = 3^{i-1}$ so $3^i = 3N$. To avoid dividing by factors $m + 1$ that may be divisible by $3$ modulo $3^{i+1}$, we first establish the exact integer product identity for all $0 \le m \le N$:
  $$\left(\prod_{a=0}^{m-1} (3a+1)(3a+2)\right) \binom{3N}{3m} = \left(\prod_{a=0}^{m-1} (3N - 3a - 1)(3N - 3a - 2)\right) \binom{N}{m}.$$
  We prove this by induction on $m$. At $m = 0$, both sides equal $1$. For the step $m \to m + 1$ (with $m + 1 \le N$), three applications of $(k+1)\binom{3N}{k+1} = (3N-k)\binom{3N}{k}$ yield
  $$(3m+1)(3m+2)(3m+3) \binom{3N}{3m+3} = (3N - 3m)(3N - 3m - 1)(3N - 3m - 2) \binom{3N}{3m},$$
  and dividing both sides in $\mathbb{N}$ by $3$ gives
  $$(3m+1)(3m+2)(m+1) \binom{3N}{3m+3} = (N - m)(3N - 3m - 1)(3N - 3m - 2) \binom{3N}{3m}.$$
  Multiplying the desired $(m+1)$-identity by $m + 1$, applying the induction hypothesis, and substituting $(N - m)\binom{N}{m} = (m + 1)\binom{N}{m + 1}$ yields
  $$\begin{aligned}
  (m+1) \left(\prod_{a=0}^{m} (3a+1)(3a+2)\right) \binom{3N}{3m+3}
  &= (N-m)(3N-3m-1)(3N-3m-2) \left(\prod_{a=0}^{m-1}(3a+1)(3a+2)\right) \binom{3N}{3m} \\
  &= (N-m)(3N-3m-1)(3N-3m-2) \left(\prod_{a=0}^{m-1}(3N-3a-1)(3N-3a-2)\right) \binom{N}{m} \\
  &= (m+1) \left(\prod_{a=0}^{m} (3N-3a-1)(3N-3a-2)\right) \binom{N}{m+1}.
  \end{aligned}$$
  Cancelling the nonzero natural number $m + 1 > 0$ completes the induction in $\mathbb{N}$. Now reduce modulo $3^{i+1}$: since $9N = 3^{i+1}$ and $9N^2 = 3^{2i}$ with $2i \ge i + 1$ (as $i \ge 1$), every factor satisfies
  $$(3N - 3a - 1)(3N - 3a - 2) = (3a+1)(3a+2) - 9 N (2a + 1) + 9 N^2 \equiv (3a+1)(3a+2) \pmod{3^{i+1}}.$$
  Thus
  $$\left(\prod_{a=0}^{m-1} (3a+1)(3a+2)\right) \binom{3N}{3m} \equiv \left(\prod_{a=0}^{m-1} (3a+1)(3a+2)\right) \binom{N}{m} \pmod{3^{i+1}}.$$
  Because every factor $(3a+1)$ and $(3a+2)$ is coprime to $3$, the product is invertible modulo $3^{i+1}$, giving $\binom{3N}{3m} \equiv \binom{N}{m} \pmod{3^{i+1}}$.
- **(2)** By the identical induction on $m \ge 0$, using $(3m+1)(3m+2)(m+1)\binom{3N+3m+3}{3m+3} = (N+m+1)(3N+3m+1)(3N+3m+2)\binom{3N+3m}{3m}$ and $(m+1)\binom{N+m+1}{m+1} = (N+m+1)\binom{N+m}{m}$, one obtains the exact integer identity
  $$\left(\prod_{a=0}^{m-1} (3a+1)(3a+2)\right) \binom{3N + 3m}{3m} = \left(\prod_{a=0}^{m-1} (3N + 3a + 1)(3N + 3a + 2)\right) \binom{N + m}{m}.$$
  Reducing modulo $3^{i+1}$ via $(3N + 3a + 1)(3N + 3a + 2) = (3a+1)(3a+2) + 9N(2a+1) + 9N^2 \equiv (3a+1)(3a+2) \pmod{3^{i+1}}$ and cancelling the unit $\prod_{a=0}^{m-1} (3a+1)(3a+2)$ yields $\binom{3N+3m}{3m} \equiv \binom{N+m}{m} \pmod{3^{i+1}}$. $\square$

### Proof of Theorem 3
1. **Stabilization modulo $81$.** For any $i \ge 3$, we have $81 = 3^4 \mid 3^{i+1}$ and $81 \mid 3^{2i}$. In $A(3^i)$ and $B(3^i)$:
   - Every term with $3 \nmid k$ contains the factor $\binom{3^i}{k}^2$, which is divisible by $(3^i)^2 = 3^{2i}$ by Lemma 5(3), hence vanishes modulo $81$.
   - For every term with $k = 3m$ ($0 \le m \le 3^{i-1}$), Lemma 5(1)–(2) gives $\binom{3^i}{3m} \equiv \binom{3^{i-1}}{m} \pmod{81}$ and $\binom{3^i + 3m}{3m} \equiv \binom{3^{i-1} + m}{m} \pmod{81}$.
   Summing over $k$ yields
   $$A(3^i) \equiv A(3^{i-1}) \pmod{81}, \qquad B(3^i) \equiv B(3^{i-1}) \pmod{81} \qquad (\forall\, i \ge 3).$$
2. **Base values ($i = 1, 2$).** Direct exact computation gives:
   - $A(3) = 1445 \equiv 68 \pmod{81}$ and $B(3) = 147 \equiv 66 \pmod{81}$;
   - $A(9) = 468690849005 \equiv 68 \pmod{81}$ and $B(9) = 96918753 \equiv 66 \pmod{81}$ (verified directly in `scripts/bala_apery_mod_p5/verify.py` and in Lean 4).
   By induction on $i$, for **every** $i \ge 1$:
   $$A(3^i) \equiv 68 \pmod{81}, \qquad B(3^i) \equiv 66 \pmod{81}.$$
3. **Exact $3$-adic valuation of $u(3^i)$.** Since $B(3^i) \equiv 66 \equiv 0 \pmod 3$, write $B(3^i) = 3 b_i$ with $b_i \in \mathbb{N}$ satisfying $b_i \equiv 22 \pmod{27}$. Because $42 = 3 \cdot 14$, for any $x, y \in \mathbb{Z}$ with $x \equiv y \pmod{27}$ we have $x^3 \equiv y^3 \pmod{81}$ (since $(y + 27 t)^3 = y^3 + 81 y^2 t + 3 \cdot 27^2 y t^2 + 27^3 t^3 \equiv y^3 \pmod{81}$), hence $b_i^{42} = (b_i^3)^{14} \equiv 22^{42} \pmod{81}$. Therefore,
   $$u(3^i) = 3^{42} \Bigl(A(3^i)^{25} - 5^{25} b_i^{42}\Bigr),$$
   and modulo $81$:
   $$A(3^i)^{25} - 5^{25} b_i^{42} \equiv 68^{25} - 5^{25} \cdot 22^{42} \equiv 27 \pmod{81}.$$
   Consequently, $3^{45} \mid u(3^i)$ and $3^{46} \nmid u(3^i)$, i.e., $v_3(u(3^i)) = 45$ for every $i \ge 1$.
4. **Counterexample to A357567 Conjecture 4.** For any $i \ge 10$ and $n = 3^i = 3^i \cdot 5^0 \in \text{A003593}$, we have $n^5 = 3^{5i}$ with $5i \ge 50 > 45$. Since $3^{46} \mid n^5$ whereas $3^{46} \nmid u(3^i)$, it follows that $n^5 \nmid u(n)$. In particular, $n = 3^{10} = 59049$ is an explicit counterexample. $\square$

---

## Theorem 4 (Characterization of OEIS A357567 Conjecture 4 & Minimal Counterexample $46875$)

Define the 58-element region $S_{58} \subset \mathbb{N}^2$:
$$S_{58} := \{(i, j) \in \mathbb{N}^2 : (i = 0 \land j \le 6) \lor (1 \le i \le 8 \land j \le 5) \lor (i = 9 \land j \le 2)\},$$
so $|S_{58}| = 7 + 8 \cdot 6 + 3 = 58$.

**Theorem 4 (Complete Characterization Outside the $(i \ge 10, j \ge 7)$ Tail Corner).**
For every pair $(i, j) \in \mathbb{N}^2$ satisfying $i \le 9 \lor j \le 6$,
$$(3^i \cdot 5^j)^5 \mid u(3^i \cdot 5^j) \iff (i, j) \in S_{58}.$$
Moreover, for any $(i, j)$ in the tail corner $i \ge 10, j \ge 7$, if $v_3(B(5^j)) \ne 1$ (i.e., $3 \nmid B(5^j)$ or $9 \mid B(5^j)$), then $(3^i \cdot 5^j)^5 \nmid u(3^i \cdot 5^j)$; unconditionally, this holds for $j \in \{7, 8, 9\}$ as well by exact computation of $B(5^j) \bmod 81$.

**Corollary (True Minimal Counterexample to OEIS A357567 Conjecture 4).**
Every $n \in \text{A003593}$ ($n = 3^i 5^j$) with $n < 46875$ satisfies $n^5 \mid u(n)$, and
$$n = 46875 = 3^1 \cdot 5^6$$
is unconditionally the **unique smallest counterexample** to OEIS A357567 Conjecture 4 (having $v_3(u(46875)) = 42 \ge 5$ but $v_5(u(46875)) = 25 < 30$).

### Lemma 6 (General $3$-adic Block Congruences & Lucas mod $3$ for $A(n)$)
1. For every $m \ge 0$, $i \ge 1$, and $0 \le r \le m \cdot 3^{i-1}$,
   $$\binom{m \cdot 3^i}{3r} \equiv \binom{m \cdot 3^{i-1}}{r} \pmod{3^{i+1}}, \qquad \binom{m \cdot 3^i + 3r}{3r} \equiv \binom{m \cdot 3^{i-1} + r}{r} \pmod{3^{i+1}},$$
   and $3^i \mid \binom{m \cdot 3^i}{k}$ whenever $k \ge 1$ and $3 \nmid k$. Consequently, for $K = \min(2i, i+1)$ (in particular $K = 4$, modulus $81$, when $i \ge 3$, and $K = 2$, modulus $9$, for all $i \ge 1$),
   $$A(m \cdot 3^i) \equiv A(m \cdot 3^{i-1}) \pmod{3^K}, \qquad B(m \cdot 3^i) \equiv B(m \cdot 3^{i-1}) \pmod{3^K}.$$
2. **(Lucas mod $3$ for $A(n)$):** For every $n \in \mathbb{N}$,
   $$A(n) \equiv (-1)^n \pmod{3}, \qquad \text{hence } 3 \nmid A(n).$$

*Proof of Lemma 6.*
- **(1)** Put $N = m \cdot 3^{i-1}$, so $3N = m \cdot 3^i$ and $9N = m \cdot 3^{i+1} \equiv 0 \pmod{3^{i+1}}$. The exact integer product identities from Lemma 5 hold verbatim for general $N$:
  $$\left(\prod_{a=0}^{r-1}(3a+1)(3a+2)\right)\binom{3N}{3r} = \left(\prod_{a=0}^{r-1}(3N-3a-1)(3N-3a-2)\right)\binom{N}{r},$$
  $$\left(\prod_{a=0}^{r-1}(3a+1)(3a+2)\right)\binom{3N+3r}{3r} = \left(\prod_{a=0}^{r-1}(3N+3a+1)(3N+3a+2)\right)\binom{N+r}{r}.$$
  Reducing modulo $3^{i+1}$ using $(3N \mp 3a - 1)(3N \mp 3a - 2) \equiv (3a+1)(3a+2) \pmod{3^{i+1}}$ (as $9N$ and $9N^2$ vanish $\bmod 3^{i+1}$) and cancelling the unit product gives the binomial congruences. For $3 \nmid k$ and $k \ge 1$, $k\binom{m \cdot 3^i}{k} = m \cdot 3^i \binom{m \cdot 3^i - 1}{k-1}$ gives $3^i \mid \binom{m \cdot 3^i}{k}$, so $(3^i)^2 = 3^{2i} \mid \binom{m \cdot 3^i}{k}^2$. Splitting the sum for $A(3N)$ and $B(3N)$ into $3 \nmid k$ (which vanish $\bmod 3^K$) and $k = 3r$ yields the stabilization congruences.
- **(2)** By strong induction on $n$. Base cases $n \in \{0, 1, 2, 3\}$ hold directly ($A(0)=1, A(1)=5 \equiv 2, A(2)=73 \equiv 1, A(3)=1445 \equiv 2 \pmod 3$). For $n = 3q + s$ ($q \ge 1$, $s \in \{0, 1, 2\}$):
  - When $s = 0$: part (1) with $i = 1$ gives $A(3q) \equiv A(q) \equiv (-1)^q = (-1)^{3q} \pmod 3$.
  - When $s = 1$ or $s = 2$: splitting $k = 3r + t$ ($t \in \{0, 1, 2\}$) and applying Lucas's theorem modulo $3$ (via Pascal's identity on part (1) for $i = 1$) gives $\binom{3q+1}{3r+t} \equiv \binom{q}{r}\binom{1}{t} \pmod 3$ and $\binom{3q+3r+1+t}{3r+t} \equiv \binom{q+r}{r}\binom{1+t}{t} \pmod 3$; for $s = 2$, note the ternary carry at $t \in \{1, 2\}$ gives $(3q+2)+(3r+t) = 3(q+r+1)+(t-1)$, so Lucas yields $\binom{3q+2}{3r+t} \equiv \binom{q}{r}\binom{2}{t}$ and $\binom{3q+3r+2+t}{3r+t} \equiv \binom{q+r+1}{r}\binom{t-1}{t} \equiv 0 \pmod 3$ for $t \in \{1, 2\}$ (specifically $\binom{0}{1} = 0$ and $\binom{1}{2} = 0$).
    - For $s = 1$: only $t \in \{0, 1\}$ survive; at $t = 0$, $\binom{1}{0}^2\binom{1}{0}^2 = 1$, and at $t = 1$, $\binom{1}{1}^2\binom{2}{1}^2 = 4 \equiv 1 \pmod 3$, giving $A(3q+1) \equiv (1+4)A(q) \equiv 2 A(q) \equiv -(-1)^q = (-1)^{3q+1} \pmod 3$.
    - For $s = 2$: only $t = 0$ survives ($\binom{2}{0}^2\binom{2}{0}^2 = 1$, whereas $\binom{2}{1}^2\binom{0}{1}^2 = 0$ and $\binom{2}{2}^2\binom{1}{2}^2 = 0$), giving $A(3q+2) \equiv A(q) \equiv (-1)^{3q+2} \pmod 3$. $\square$

### Lemma 7 (General $5$-adic Block Congruences)
For every $m \ge 0$, $j \ge 1$, and $0 \le r \le m \cdot 5^{j-1}$,
$$\binom{m \cdot 5^j}{5r} \equiv \binom{m \cdot 5^{j-1}}{r} \pmod{5^{j+2}}, \qquad \binom{m \cdot 5^j + 5r}{5r} \equiv \binom{m \cdot 5^{j-1} + r}{r} \pmod{5^{j+2}},$$
and $5^j \mid \binom{m \cdot 5^j}{k}$ whenever $k \ge 1$ and $5 \nmid k$. Consequently, for $K = \min(2j, j + 2)$,
$$A(m \cdot 5^j) \equiv A(m \cdot 5^{j-1}) \pmod{5^K}, \qquad B(m \cdot 5^j) \equiv B(m \cdot 5^{j-1}) \pmod{5^K}.$$

*Proof of Lemma 7.* Put $N = m \cdot 5^{j-1}$, so $5N = m \cdot 5^j$ and $125N = m \cdot 5^{j+2} \equiv 0 \pmod{5^{j+2}}$. Five applications of Pascal's multiplicative identity $(k+1)\binom{M}{k+1} = (M-k)\binom{M}{k}$ and cancellation of $5$ and $(r+1)$ in $\mathbb{N}$ yield the exact integer product identities:
$$\left(\prod_{a=0}^{r-1} \prod_{c=1}^{4} (5a+c)\right)\binom{5N}{5r} = \left(\prod_{a=0}^{r-1} \prod_{c=1}^{4} (5N - 5a - c)\right)\binom{N}{r},$$
$$\left(\prod_{a=0}^{r-1} \prod_{c=1}^{4} (5a+c)\right)\binom{5N+5r}{5r} = \left(\prod_{a=0}^{r-1} \prod_{c=1}^{4} (5N + 5a + c)\right)\binom{N+r}{r}.$$
In $\mathbb{Z}[x, N]$, expanding $\prod_{c=1}^{4} (5N \mp 5x - c) - \prod_{c=1}^{4} (5x + c)$ yields
$$125 N \cdot \Bigl(\mp 2(10x^3 + 15x^2 + 7x + 1) + N(30x^2 + 30x + 7) \mp 10 N^2 (2x + 1) + 5 N^3\Bigr) \equiv 0 \pmod{5^{j+2}}$$
(the $25N$-term cancels identically!). Cancelling the unit product $\prod_{a=0}^{r-1} \prod_{c=1}^{4}(5a+c)$ modulo $5^{j+2}$ gives both binomial congruences. For $5 \nmid k$ and $k \ge 1$, $k\binom{5N}{k} = 5N \binom{5N-1}{k-1}$ gives $5^j \mid \binom{m \cdot 5^j}{k}$, so $5^{2j} \mid \binom{m \cdot 5^j}{k}^2$. Splitting the sums for $A(5N)$ and $B(5N)$ modulo $5^{\min(2j, j+2)}$ completes the proof. $\square$

### Finite Base Case Certificate & Exact Valuation Classification
Exact deterministic computations (verified in `scripts/bala_apery_mod_p5/verify.py`, using `exact_div` and prime-factor modular arithmetic cross-checked against full sums for $n \le 225$) establish all base values for `FiniteBaseCertificate`:
1. **$3$-adic valuations:**
   - $j = 0, i \ge 1$: $v_3(u(3^i)) = 45$ (Theorem 3).
   - $j = 1, i \ge 1$: $A(15) \equiv A(45) \equiv 23 \pmod{81}$ and $B(15) \equiv B(45) \equiv 48 \pmod{81}$. By Lemma 6(1) with $m = 5$, $A(5 \cdot 3^i) \equiv 23$, $B(5 \cdot 3^i) \equiv 48 \pmod{81}$ for all $i \ge 1$. Since $48/3 = 16$ and $23^{25} - 5^{25} \cdot 16^{42} \equiv 54 \pmod{81}$, we obtain $v_3(u(3^i \cdot 5)) = 45$ for all $i \ge 1$.
   - $j = 2, i \ge 1$: $A(75) \equiv A(225) \equiv 50 \pmod{81}$ and $B(75) \equiv B(225) \equiv 6 \pmod{81}$. By Lemma 6(1) with $m = 25$, $A(25 \cdot 3^i) \equiv 50$, $B(25 \cdot 3^i) \equiv 6 \pmod{81}$ for all $i \ge 1$. Since $6/3 = 2$ and $50^{25} - 5^{25} \cdot 2^{42} \equiv 54 \pmod{81}$, we obtain $v_3(u(3^i \cdot 25)) = 45$ for all $i \ge 1$.
   - $j \in \{3, 4, 5, 6\}$ (and verified directly for $j \in \{7, 8, 9\}$ too): $B(5^j) \bmod 81 \in \{27, 54, 0\}$, so $9 \mid B(5^j)$. By Lemma 6(1) ($\bmod 9$), $9 \mid B(3^i 5^j)$ for all $i \ge 0$, whence $3^{43} \mid 5^{25} B(3^i 5^j)^{42}$. Combined with $3 \nmid A(3^i 5^j)$ (Lemma 6(2)), $v_3(u(3^i 5^j)) = 42$ unconditionally for all $i \ge 0$ and all $j$ with $9 \mid B(5^j)$.
   - Likewise, for any $j$ with $3 \nmid B(5^j)$, $9 \mid B(3^i 5^j)$ fails mod $3$ via Lemma 6(1), giving $v_3(u(3^i 5^j)) = 0$ for all $i \ge 0$.
2. **$5$-adic valuations:**
   - Column $i = 0$ ($j \ge 1$): Direct check gives $v_5(u(5^j)) = 33$ for $1 \le j \le 5$, and $A(5^6) \equiv 303380 \pmod{5^9}$, $B(5^6) \equiv 245628 \pmod{5^9}$. By Lemma 7 with $m = 1$, $A(5^j) \equiv 303380$ and $B(5^j) \equiv 245628 \pmod{5^9}$ for all $j \ge 6$. Writing $A(5^j) = 5a$ gives $a \equiv 60676 \pmod{5^8}$, hence $a^5 \equiv 60676^5 \pmod{5^9}$ and $3^{42} a^{25} - B(5^j)^{42} \equiv 781250 = 2 \cdot 5^8 \pmod{5^9}$. Thus $v_5(u(5^j)) = 25 + 8 = 33$ for **all** $j \ge 1$.
   - Columns $i \in \{1, 3, 4, 5, 7, 8, 9\}$ ($j \ge 1$): Direct check at $j = 1$ gives $5 \mid A(3^i \cdot 5)$ and $5 \nmid \bigl(3^{42}(A(3^i \cdot 5)/5)^{25} - B(3^i \cdot 5)^{42}\bigr)$, i.e., $v_5(u(3^i \cdot 5)) = 25$. By Lemma 7 ($\bmod 5^4$, valid for all $j \ge 1$ since $\min(2j, j+2) \ge 4$ for $j \ge 2$), $A(3^i 5^j)/5 \bmod 5$ and $B(3^i 5^j) \bmod 5$ stabilize, so $v_5(u(3^i 5^j)) = 25$ for all $j \ge 1$.
   - Columns $i \in \{2, 6\}$ ($j \ge 1$): Direct check at $j = 1$ gives $v_5(u(3^i \cdot 5)) = 29$, and at $j = 2$ gives $5 \mid A(3^i \cdot 25)$ and $5^5 \nmid \bigl(3^{42}(A(3^i \cdot 25)/5)^{25} - B(3^i \cdot 25)^{42}\bigr)$ (exact valuation $v_5 = 29$). By Lemma 7 ($\bmod 5^5$, valid for all $j \ge 2$), $(A(3^i 5^j)/5)^5 \bmod 5^5$ and $B(3^i 5^j) \bmod 5^5$ stabilize, so $v_5(u(3^i 5^j)) \in [25, 29]$ (specifically $29$) for all $j \ge 1$.

### Proof of Theorem 4 and the Minimal Counterexample Corollary
- **If $(i, j) \in S_{58}$:**
  - $i = 0, j = 0$: $u(1) = 3^{42}\cdot 5^{25} - 5^{25}\cdot 3^{42} = 0$, so $1^5 \mid 0$.
  - $i = 0, 1 \le j \le 6$: $v_5(u(5^j)) = 33 \ge 5j$ since $5j \le 30$.
  - $1 \le i \le 8, j \le 5$: $3 \mid B(5^j)$ for $0 \le j \le 5$ gives $3 \mid B(3^i 5^j)$ by Lemma 6(1), hence $3^{42} \mid u(3^i 5^j)$ and $5i \le 40 \le 42$; for $j \ge 1$, $v_5(u(3^i 5^j)) \ge 25 \ge 5j$.
  - $i = 9, j \le 2$: $v_3(u(3^9 5^j)) = 45 \ge 5 \cdot 9$; for $j \ge 1$, $v_5(u(3^9 5^j)) = 25 \ge 5j$.
  Combining coprime prime powers $3^{5i}$ and $5^{5j}$ yields $(3^i 5^j)^5 \mid u(3^i 5^j)$ for all 58 pairs.
- **If $(i, j) \notin S_{58}$ and $i \le 9 \lor j \le 6$:**
  - $i = 0, j \ge 7$: $v_5(u(5^j)) = 33 < 35 \le 5j$.
  - $1 \le i \le 8, j \ge 6$: $v_5(u(3^i 5^j)) \le 29 < 30 \le 5j$.
  - $i = 9, 3 \le j \le 5$: $v_3(u(3^9 5^j)) = 42 < 45 = 5i$.
  - $i = 9, j \ge 6$: $v_5(u(3^9 5^j)) = 25 < 30 \le 5j$.
  - $i \ge 10, j \le 2$: $v_3(u(3^i 5^j)) = 45 < 50 \le 5i$.
  - $i \ge 10, 3 \le j \le 6$: $v_3(u(3^i 5^j)) = 42 < 50 \le 5i$.
- **Tail corner ($i \ge 10, j \ge 7$):** If $3 \nmid B(5^j)$ ($v_3(u) = 0$) or $9 \mid B(5^j)$ ($v_3(u) = 42$), then $v_3(u(3^i 5^j)) < 50 \le 5i$, so $(3^i 5^j)^5 \nmid u(3^i 5^j)$. (Only the hypothetical sub-case $v_3(B(5^j)) = 1$ for some $j \ge 10$ remains outside this unconditional $3$-adic bound; note that empirically for $n < 300$, $9 \mid B(n)$ whenever the base-$3$ representation of $n$ contains at least two `1` digits, and $5^j$ has been verified directly to satisfy $9 \mid B(5^j)$ for $j = 3,\dots,9$ and to contain $\ge 3$ ternary `1` digits for $3 \le j \le 100$.)
- **Minimal Counterexample Corollary:** Since $3^{10} = 59049 > 46875$ and $5^7 = 78125 > 46875$, every $n = 3^i 5^j < 46875$ has $i \le 9$ and $j \le 5$ (and if $i = 9$, then $3^9 \cdot 5^3 = 2460375 > 46875$, so $j \le 2$; if $i = 0$ and $j = 6$, $5^6 = 15625 < 46875$ is in $S_{58}$). Hence every $n \in \text{A003593}$ with $n < 46875$ lies in $S_{58}$ and satisfies $n^5 \mid u(n)$. At $n = 46875 = 3^1 \cdot 5^6 \notin S_{58}$, $v_5(u(46875)) = 25 < 30$, so $46875^5 \nmid u(46875)$. Thus $46875$ is unconditionally the unique smallest counterexample to OEIS A357567 Conjecture 4. $\square$
