# Hypercube Lower Bounds and Disproof of Sun's Zero-Sum Conjecture 1.2 (arXiv:2606.18234)

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact verification: [`scripts/sun_2606_18234_zero_sum/verify.py`](../../scripts/sun_2606_18234_zero_sum/verify.py) (`199` exact checks, zero floats) and [`test_verify.py`](../../scripts/sun_2606_18234_zero_sum/test_verify.py) (`6` tests)
- Lean 4 module: [`SolvedConjectures/SunZeroSum2D.lean`](../../SolvedConjectures/SunZeroSum2D.lean)

## Main Statements

For integers $n > 1$ and $r \ge 1$, let $s_r(n)$ be the least $k \ge 1$ such that any $\mathbf{a}_1, \dots, \mathbf{a}_k \in \mathbb{Z}^r$ with $\mathbf{a}_i \not\equiv \mathbf{0} \pmod n$ admit an $n$-element subset $I$ with $\sum_{i \in I} \mathbf{a}_i \equiv \mathbf{0} \pmod n$ and $\not\equiv \mathbf{0} \pmod{n^2}$; let $t_r(n)$ be the analogous threshold when every coordinate of every $\mathbf{a}_i$ is coprime to $n$. Conjecture 1.2 of Sun (`arXiv:2606.18234` v5) predicted $s_1(n) = 2n + 1$ and $s_2(n) = 4n + 1$ for all $n > 2$ (and $t_2(n) = 4n + 1$ for odd $n > 2$).

1. **Theorem 1 (Hypercube Lower Bound):** For every $r \ge 1$ and $n \ge 2$,
   $$s_r(n) \ge 2(2^r - 1)(n - 1) + 1.$$
   Setting $r = 2$ gives $s_2(n) \ge 6n - 5 > 4n + 1$ for every $n \ge 4$, **disproving Conjecture 1.2 for $s_2(n)$** for all $n \ge 4$, and sharpening the general bound $s_r(n) \ge 2nr + 1$ exponentially in $r$ (e.g., $s_3(3) \ge 29$).
2. **Theorem 2 (Unimodular Transfer for $t_2(n)$):** Applying $A = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 2 \end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{Z})$ yields
   $$t_2(n) \ge 6n - 5 > 4n + 1 \qquad \forall\, n \ge 5 \text{ with } \gcd(n, 6) = 1,$$
   **disproving $t_2(n) = 4n + 1$** for infinitely many odd $n$ (including all primes $p \ge 5$).
3. **Theorem 3 (Howell Normal Form Certificates):** Exhaustive Howell linear-system checks over $\mathbb{Z}/p^e\mathbb{Z}$ certify $s_2(3) = 13$, $w_2(2) = 5$, and the 1-dimensional values $s_1(n) = 2n + 1$ for $n \in \{4, 5, 6, 7\}$ (leaving $s_1(n) = 2n + 1$ open for general $n$).

## Lean 4 Declaration Map

All 24 public `theorem` declarations in [`SolvedConjectures/SunZeroSum2D.lean`](../../SolvedConjectures/SunZeroSum2D.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| Threshold existence via Pigeonhole | `pigeonhole_forcesBadNSum`, `forcesBadNSum_nonempty`, `forcesCoprimeBadNSum_nonempty`, `sThreshold_ge_of_avoider`, `tThreshold_ge_of_avoider` | All $r \ge 1, n \ge 2$ |
| **Theorem 1** (Hypercube lower bound) | `hypercubeVec_sum_eq_zero`, `hypercubeAvoider_isSunAvoider`, `hypercube_avoider_exists`, `sr_lower_bound` | All $r \ge 1, n \ge 2$ |
| **Corollary 1** (Disproof of $s_2(n)=4n+1$) | `s2_lower_bound`, `disproof_sun_conj12_s2` | All $n \ge 2$ / $n \ge 4$ |
| **Corollary 2** (Exponential bound over $2nr+1$) | `hypercube_beats_2nr_plus_1`, `s3_3_ge_29` | $r \ge 3, n \ge 3$ and $r=2, n \ge 4$ |
| **Theorem 2** (Unimodular transfer & $t_2(n)$ disproof) | `unimodularAvoider_isCoprimeSunAvoider`, `unimodular_transfer_t2`, `disproof_sun_conj12_t2`, `disproof_sun_conj12_t2_prime` | All $n \ge 5, \gcd(n,6)=1$ & primes $p \ge 5$ |
| **Proposition 3** (Affine $\mathbb{Z}/n\mathbb{Z}$ linear system) | `lift_avoids_bad_n_sums_iff`, `affine_lift_iff_linear_system` | Arbitrary finite lifts mod $n^2$ |
| Small lower bound $w_2(2) \ge 5$ | `w2Avoider_isSunWeakAvoider`, `w2_2_ge_5` | Explicit 4-vector certificate |

*(Exhaustive Howell normal form upper-bound searches for $s_2(3)=13$, $s_1(4\text{--}7)$, and $w_2(2) \le 5$ are verified in exact integer arithmetic by `verify.py`.)*

## Related Literature

- **Primary source:** Zhi-Wei Sun, *On zero-sum problems of new types*, [`arXiv:2606.18234`](https://arxiv.org/abs/2606.18234) (v5, 2026), Theorems 1.3–1.4, Conjecture 1.1, and Conjecture 1.2.
- **Earlier 1-D zero-sum work:** W. Gao, Y. Li, P. Yuan, and J. Zeng, *Acta Arith.* 219 (2025), 347–363; C. Reiher, *Ramanujan J.* 13 (2007), 333–337 (Kemnitz's conjecture $s(\mathbb{Z}_n^2) = 4n - 3$).
