# Real-Exponent Exponential Moment Inequality (arXiv:2512.12254, Conjecture 4.8)

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact & high-precision verification: [`scripts/brazitikos_pandis_real_exponent_exponential_moment/verify.py`](../../scripts/brazitikos_pandis_real_exponent_exponential_moment/verify.py) (exact `Fraction` identities + `mpmath` 60-digit quadrature) and [`test_verify.py`](../../scripts/brazitikos_pandis_real_exponent_exponential_moment/test_verify.py) (`7` tests)

## Main Statements

Let $X_1, \dots, X_n$ be i.i.d. $\mathrm{Exp}(1)$ random variables, and for $k \ge 1$ and real $q > 0$ define
$$\rho(k, q) := \mathbb{E}\!\left[\left(\frac{X_1 + \cdots + X_k}{\sqrt{k}}\right)^q\right] = \frac{\Gamma(k + q)}{\Gamma(k)\,k^{q/2}}.$$

1. **Theorem 1 (Full Resolution of Brazitikos–Pandis Conjecture 4.8):** For every integer $n \ge 1$, every real $q > 0$, and all $a_1, \dots, a_n \ge 0$ satisfying $\sum_{i=1}^n a_i^2 = 1$,
   $$\mathbb{E}\!\left[\left(a_1 X_1 + \cdots + a_n X_n\right)^q\right] \ge \min\big\{\rho(1, q), \dots, \rho(n, q)\big\},$$
   with equality if and only if $a$ is a permutation of $(k^{-1/2}, \dots, k^{-1/2}, 0, \dots, 0)$ for some $k \in \{1, \dots, n\}$ attaining $\min_{1 \le j \le n} \rho(j, q)$.
2. **Proof Structure (Self-Contained on $(0, \infty)$):**
   - For $0 < q \le 2$, elementary transfer monotonicity (using the Laplace integral for non-integer $q$) forces minimizers onto basis vectors $e_j$ (value $\rho(1, q)$).
   - For $q > 2$, induction on $n$ combined with exponential integration by parts and strict convexity (`Lemma 3`), spherical second-variation exclusion (`Lemma 4`), and an exact Beta–Gamma ODE $(t-1)I_0'(t) + (n-1)I_0(t) = t^q$ (`Lemma 5`, yielding a critical-value envelope $\Phi_{n,q}(t)$ with logarithmic-derivative numerator $q(t-1)(-(n-1)t^2+(q-2)t-1)$) eliminates all interior non-uniform critical points across both $2 < q \le n + 2$ and $q > n + 2$.

## Related Literature

- **Primary source:** S. Brazitikos and C. Pandis, *Sharp inequalities for symmetric polynomials, Hunter's conjecture, and moments of exponential random variables*, [`arXiv:2512.12254`](https://arxiv.org/abs/2512.12254) (Dec 13, 2025), proving Conjecture 4.8 for integer $q \in \mathbb{N}_0$ and for $n = 2$ (all real $q \ge 0$).
- **Subsequent Schur-monotonicity results:** S. Brazitikos, C. Tang, and T. Tkocz, *Moments of sums of exponentials, beyond CHS*, [`arXiv:2602.03058`](https://arxiv.org/abs/2602.03058) (Feb 3, 2026), establishing Schur-concavity for $0 \le q \le 4$ (resolving $0 < q \le 4$) and showing Schur-monotonicity fails for $q > 4$, leaving non-integer $q > 4$, $n \ge 3$ open prior to the present proof.
