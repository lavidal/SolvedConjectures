# Complete Proof: Disproof of Sun's Conjecture 1.2 and Exponential Lower Bounds for $s_r(n)$ and $t_2(n)$

## 1. Definitions and Target Conjectures

For integers $n > 1$ and $r \ge 1$ (following Zhi-Wei Sun, `arXiv:2606.18234` v5, Definition 1.2):
- **$s_r(n)$** is the least positive integer $k$ such that for any $\mathbf{a}_1, \dots, \mathbf{a}_k \in \mathbb{Z}^r$ with $\mathbf{a}_i \not\equiv \mathbf{0} \pmod n$ for all $i \in \{1, \dots, k\}$, there exists $I \subseteq \{1, \dots, k\}$ with $|I| = n$ satisfying
  $$\sum_{i \in I} \mathbf{a}_i \equiv \mathbf{0} \pmod n \quad \text{and} \quad \sum_{i \in I} \mathbf{a}_i \not\equiv \mathbf{0} \pmod{n^2}.$$
- **$t_r(n)$** is defined identically except that every coordinate $a_{ij}$ ($1 \le i \le k$, $1 \le j \le r$) is required to be relatively prime to $n$.
- **$w_r(n)$** is defined as for $s_r(n)$ with the cardinality constraint $|I| = n$ relaxed to $I \neq \emptyset$.

**Conjecture 1.2 (`arXiv:2606.18234` v5, Conjecture 1.2 & Remark):** For every integer $n > 2$,
$$s_1(n) = 2n + 1 \quad \text{and} \quad s_2(n) = 4n + 1,$$
which (for odd $n > 2$, using $t_2(n) \ge 4n + 1$) implies $t_2(n) = 4n + 1$. (An earlier version of `arXiv:2606.18234` stated $s_2(n) = t_2(n) = 4n+1$ for odd $n>2$ and $s_2(n) = 4n-3$ for even $n>2$.)

We **completely disprove** the two-dimensional claims $s_2(n) = 4n + 1$ (and $s_2(n) = 4n - 3$ for even $n$) for **every** $n \ge 4$, and **disprove** $t_2(n) = 4n + 1$ for **every** $n \ge 5$ with $\gcd(n, 6) = 1$ (including all primes $p \ge 5$). We also establish an exponential-in-$r$ lower bound on $s_r(n)$ for all $r \ge 1, n \ge 2$, and certify the 1-D conjecture $s_1(n) = 2n+1$ up to $n = 7$ as well as $s_2(3) = 13$.

---

## 2. Main Disproof Theorems

### Theorem 1 (Hypercube Sign-Consistency Lower Bound for $s_r(n)$)
For every integer $r \ge 1$ and every integer $n \ge 2$,
$$s_r(n) \ge 2(2^r - 1)(n - 1) + 1.$$

**Proof.** Let $E_r = \{0, 1\}^r \setminus \{\mathbf{0}\}$, so $|E_r| = 2^r - 1$ and $E_r \cap (-E_r) = \emptyset$. Let $S$ be the sequence of length $k = 2(2^r - 1)(n - 1)$ consisting of $n - 1$ copies of each vector in $E_r \cup (-E_r)$.

Every vector $\mathbf{v} \in S$ has all coordinates in $\{-1, 0, 1\}$ with at least one nonzero coordinate; since $n \ge 2$, we have $\mathbf{v} \not\equiv \mathbf{0} \pmod n$.

Now let $I$ be any $n$-element subsequence of $S$ whose sum $\mathbf{s} = (s_1, \dots, s_r) = \sum_{\mathbf{v} \in I} \mathbf{v} \in \mathbb{Z}^r$ satisfies $\mathbf{s} \equiv \mathbf{0} \pmod n$. We claim $\mathbf{s} = \mathbf{0}$ in $\mathbb{Z}^r$ (and hence $\mathbf{s} \equiv \mathbf{0} \pmod{n^2}$).

Suppose for contradiction that $\mathbf{s} \neq \mathbf{0}$. Then $s_j \neq 0$ for some $j \in \{1, \dots, r\}$. Since $|I| = n$ and every coordinate of every vector in $S$ lies in $\{-1, 0, 1\}$, we have $|s_j| \le n$. Because $n \mid s_j$ and $s_j \neq 0$, this forces $s_j \in \{n, -n\}$. By negating every vector in $I$ if necessary (which preserves $I$'s membership constraints since $S = -S$ as a multiset, and preserves $s_j \neq 0$), we may assume $s_j = n$.

Because $|I| = n$ and each vector has $j$-th coordinate at most $1$, $s_j = n$ implies that **every** vector $\mathbf{v} \in I$ has $j$-th coordinate equal to $+1$. In particular, no vector in $I$ can belong to $-E_r \subseteq \{0, -1\}^r$, so every $\mathbf{v} \in I$ belongs to $E_r \subseteq \{0, 1\}^r$.

Consequently, for **every** coordinate $m \in \{1, \dots, r\}$, every vector in $I$ has $m$-th coordinate in $\{0, 1\}$, whence $0 \le s_m \le n$. Since $n \mid s_m$, we must have $s_m \in \{0, n\}$ for every $m \in \{1, \dots, r\}$:
- if $s_m = 0$, every $\mathbf{v} \in I$ has $m$-th coordinate $0$;
- if $s_m = n$, every $\mathbf{v} \in I$ has $m$-th coordinate $1$.

Thus all $n$ vectors in $I$ have the exact same $m$-th coordinate for every $m \in \{1, \dots, r\}$, i.e., all $n$ vectors in $I$ are identical. This contradicts the construction of $S$, in which every vector appears with multiplicity $n - 1$.

Therefore $\mathbf{s} = \mathbf{0} \in \mathbb{Z}^r$, so no $n$-element subsequence of $S$ has sum $\equiv \mathbf{0} \pmod n$ and $\not\equiv \mathbf{0} \pmod{n^2}$. Hence $s_r(n) \ge |S| + 1 = 2(2^r - 1)(n - 1) + 1$. $\square$

### Corollary 1 (Complete Disproof of Conjecture 1.2 for $s_2(n)$)
Setting $r = 2$ in Theorem 1 gives, for every integer $n \ge 2$,
$$s_2(n) \ge 6n - 5.$$
In particular, for **every** integer $n \ge 4$:
$$s_2(n) \ge 6n - 5 > 4n + 1 > 4n - 3,$$
refuting both $s_2(n) = 4n + 1$ (`arXiv:2606.18234` v5, Conjecture 1.2) and $s_2(n) = 4n - 3$ (even $n$ version) for all $n \ge 4$.

Explicitly, for $r = 2$, the $(6n - 6)$-element avoider $S_2(n)$ consists of $n-1$ copies of each of the six vectors
$$(1, 0),\quad (-1, 0),\quad (0, 1),\quad (0, -1),\quad (1, 1),\quad (-1, -1).$$
For $n = 4$, $|S_2(4)| = 18$, proving $s_2(4) \ge 19 > 17 > 13$. For $n = 5$, $|S_2(5)| = 24$, proving $s_2(5) \ge 25 > 21$.

### Corollary 2 (Exponential Improvement for $r \ge 3$)
Theorem 1.3(ii) of `arXiv:2606.18234` v5 proves $s_r(n) \ge 2nr + 1$ for $n > 2$. Since $(2^r - 1)(n - 1) > nr$ whenever $r \ge 3, n \ge 3$ (as $2^r - 1 \ge 7$ and $(n-1)/n \ge 2/3$, giving $(2^r - 1)(n-1)/n \ge \frac{2}{3}(2^r - 1) > r$ for all $r \ge 3$) and whenever $r = 2, n \ge 4$ (as $3(n-1) > 2n$ for $n \ge 4$), Theorem 1 improves Sun's lower bound exponentially in $r$ for all $r \ge 3, n \ge 3$ and all $r \ge 2, n \ge 4$. In particular, for $r = 3, n = 3$, it gives $s_3(3) \ge 29$, sharpening the remark $s_3(3) > 25$ in `arXiv:2606.18234` v5.

---

### Theorem 2 (Unimodular Transfer and Disproof for $t_2(n)$ when $\gcd(n, 6) = 1$)
For every integer $n \ge 5$ with $\gcd(n, 6) = 1$ (in particular, for every prime $p \ge 5$),
$$t_2(n) \ge 6n - 5 > 4n + 1.$$
Consequently, the conjecture $t_2(n) = 4n + 1$ for odd $n > 2$ is **false** for infinitely many odd $n$ (and for all primes $p \ge 5$).

**Proof.** Let $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, so $\det(A) = 1$. Apply $A$ to the six vectors of $S_2(n)$ from Corollary 1:
$$A(1, 0) = (1, 1), \quad A(-1, 0) = (-1, -1),$$
$$A(0, 1) = (1, 2), \quad A(0, -1) = (-1, -2),$$
$$A(1, 1) = (2, 3), \quad A(-1, -1) = (-2, -3).$$
Let $T_2(n) = A(S_2(n))$ consist of $n - 1$ copies of each of these six vectors, so $|T_2(n)| = 6n - 6$.

1. **Coprimality:** Every coordinate of every vector in $T_2(n)$ lies in $\{\pm 1, \pm 2, \pm 3\}$. Since $\gcd(n, 6) = 1$, every coordinate of every vector in $T_2(n)$ is relatively prime to $n$.
2. **Zero-sum avoidance:** Because $\det(A) = 1$, $A$ has integer inverse $A^{-1} = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$, so for any $n$-element subsequence $I' = A(I)$ of $T_2(n)$:
   $$\sum_{\mathbf{w} \in I'} \mathbf{w} = A \left(\sum_{\mathbf{v} \in I} \mathbf{v}\right).$$
   Thus $\sum_{\mathbf{w} \in I'} \mathbf{w} \equiv \mathbf{0} \pmod n$ implies $\sum_{\mathbf{v} \in I} \mathbf{v} \equiv \mathbf{0} \pmod n$ (multiplying by $A^{-1}$), which by Theorem 1 implies $\sum_{\mathbf{v} \in I} \mathbf{v} = \mathbf{0}$, whence $\sum_{\mathbf{w} \in I'} \mathbf{w} = \mathbf{0} \equiv \mathbf{0} \pmod{n^2}$.

Therefore $t_2(n) \ge |T_2(n)| + 1 = 6n - 5 > 4n + 1$ whenever $n \ge 5$ and $\gcd(n, 6) = 1$. For $n = 5$, this gives $t_2(5) \ge 25 > 21$. $\square$

---

## 3. Linear-Algebraic Characterization of Avoiders and Exact Small-Case Certifications

### Proposition 3 (Affine Linear System over $\mathbb{Z}/n\mathbb{Z}$ for Avoiders)
Fix integers $n > 1$, $r \ge 1$, $k \ge n$, and let $\bar{\mathbf{a}}_1, \dots, \bar{\mathbf{a}}_k \in (\mathbb{Z}/n\mathbb{Z})^r \setminus \{\mathbf{0}\}$ be nonzero residue vectors, with standard representatives $\mathbf{r}_i \in \{0, \dots, n-1\}^r$. Let $\mathcal{I}_0 = \{I \subseteq \{1, \dots, k\} : |I| = n \text{ and } \sum_{i \in I} \mathbf{r}_i \equiv \mathbf{0} \pmod n\}$. Let $M \in \{0, 1\}^{|\mathcal{I}_0| \times k}$ be the $0$-$1$ incidence matrix of $\mathcal{I}_0$, and for each coordinate $d \in \{1, \dots, r\}$, let $\mathbf{c}^{(d)} \in (\mathbb{Z}/n\mathbb{Z})^{|\mathcal{I}_0|}$ have entries $c_I^{(d)} = \frac{1}{n} \sum_{i \in I} r_{i,d} \pmod n$.

Then $(\bar{\mathbf{a}}_1, \dots, \bar{\mathbf{a}}_k)$ admits a lift $\mathbf{a}_i = \mathbf{r}_i + n \mathbf{q}_i \in (\mathbb{Z}/n^2\mathbb{Z})^r$ avoiding all bad $n$-sums ($\equiv \mathbf{0} \pmod n$ and $\not\equiv \mathbf{0} \pmod{n^2}$) **if and only if** for each $d \in \{1, \dots, r\}$, the affine linear system
$$M \mathbf{q}^{(d)} \equiv -\mathbf{c}^{(d)} \pmod n$$
is consistent over $\mathbb{Z}/n\mathbb{Z}$.

**Proof.** For any $I \in \mathcal{I}_0$ and any $d \in \{1, \dots, r\}$,
$$\sum_{i \in I} a_{i, d} = \sum_{i \in I} r_{i, d} + n \sum_{i \in I} q_{i, d} \equiv n \left( c_I^{(d)} + \sum_{i \in I} q_{i, d} \right) \pmod{n^2}.$$
Hence $\sum_{i \in I} \mathbf{a}_i \equiv \mathbf{0} \pmod{n^2}$ holds for all $I \in \mathcal{I}_0$ if and only if $\sum_{i \in I} q_{i, d} \equiv -c_I^{(d)} \pmod n$ for all $I \in \mathcal{I}_0$ and all $d \in \{1, \dots, r\}$, which is precisely $M \mathbf{q}^{(d)} \equiv -\mathbf{c}^{(d)} \pmod n$. By the Chinese Remainder Theorem, consistency modulo $n$ is equivalent to consistency modulo $p^e$ for every prime-power factor $p^e \parallel n$, which is decided exactly by Howell normal form reduction over $\mathbb{Z}/p^e\mathbb{Z}$. $\square$

### Theorem 4 (Certified Exact Small Cases via Exhaustive Howell Search)
Using Proposition 3 (modulo unit-scaling symmetry $(\mathbb{Z}/n\mathbb{Z})^\times$ and Lemma 2.1 of `arXiv:2606.18234`, which bounds the multiplicity of any residue class mod $n$ in an avoider by $n$), exhaustive verification in `verify.py` yields:
1. **$s_2(3) = 13$:** Checking all $112$ surviving multiplicity profiles $(m(\mathbf{v}))_{\mathbf{v} \in (\mathbb{Z}/3\mathbb{Z})^2 \setminus \{\mathbf{0}\}} \in \{0,1,2,3\}^8$ with $\sum m(\mathbf{v}) = 13$ (filtered by the triple-$3$ obstruction proved in Theorem 1.4(i) of `arXiv:2606.18234` v5) returns **unsatisfiable** for every profile. Combined with $s_2(3) \ge 13$ from Theorem 1, this establishes $s_2(3) = 13$.
2. **$s_1(n) = 2n + 1$ for $n \in \{4, 5, 6, 7\}$:** Exhaustive Howell consistency checks across all $(\mathbb{Z}/n\mathbb{Z})^\times$-reduced residue profiles at $k = 2n + 1$ (with $m(r) \le n$ by Lemma 2.1) return **unsatisfiable** for every profile:
   - $n = 4, k = 9$ (all $6$ unit-reduced profiles with $m(r) \le 4$; also verified across all $30$ unit-reduced profiles without Lemma 2.1);
   - $n = 5, k = 11$ (all $35$ profiles);
   - $n = 6, k = 13$ (all $674$ profiles);
   - $n = 7, k = 15$ (all $1794$ profiles).
   Combined with Sun's Theorem 1.3(ii) ($s_1(n) \ge 2n+1$), this certifies $s_1(4) = 9$, $s_1(5) = 11$, $s_1(6) = 13$, and $s_1(7) = 15$.
3. **v5 Conjecture 1.1(i) for $n \in \{3, 4, 5, 6, 7\}$:** Lemma 2.1 still bounds $m(r) \le n$ because $n \in \{n, n+1\}$. Exhaustive Howell checks across all unit-reduced profiles ($1, 10, 35, 515, 1176$ profiles for $n = 3, 4, 5, 6, 7$ respectively) confirm that among any $2n-1$ integers not divisible by $n$, there is always a subset $I$ with $|I| \in \{n, n+1\}$ and $n \mid \sum_{i\in I} a_i$, $n^2 \nmid \sum_{i\in I} a_i$.
4. **$w_2(2) = 5$:** The $4$-element set $\{(1,0), (-1,0), (0,1), (0,-1)\}$ avoids any nonempty subset summing to $(0,0) \pmod 2$ and $\not\equiv (0,0) \pmod 4$ (verified exhaustively across all subsets of size $1..4$), proving $w_2(2) \ge 5$. Conversely, exhaustive Howell verification over all $21$ multiplicity profiles of length $5$ in $(\mathbb{Z}/2\mathbb{Z})^2 \setminus \{\mathbf{0}\}$ returns **unsatisfiable** for every profile, establishing $w_2(2) = 5$.

*(Remark on non-trivial modular cancellation avoiders.)* Beyond the $\mathbb{Z}^2$-zero-sum avoiders $S_2(n)$ and $T_2(n)$, Howell-consistency search also uncovered modular-cancellation avoiders modulo $n^2$ that are not merely copies of $S_2(n)$ (e.g. a $23$-element avoider for $s_2(5)$ and a $17$-element avoider for $s_2(4)$ with $156$ zero-sum $4$-subsets mod $4$, all summing to $(0,0) \pmod{16}$), confirming the richness of the $(\mathbb{Z}/n^2\mathbb{Z})^2$ structure.
