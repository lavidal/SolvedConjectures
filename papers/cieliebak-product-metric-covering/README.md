# Product Metric Covering Numbers (arXiv:2611.15599, Conjecture 1.1)

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact verification: [`scripts/cieliebak_product_metric_covering/verify.py`](../../scripts/cieliebak_product_metric_covering/verify.py), [`verify_minimality_z3.py`](../../scripts/cieliebak_product_metric_covering/verify_minimality_z3.py), and [`test_verify.py`](../../scripts/cieliebak_product_metric_covering/test_verify.py) (`5` tests)
- Lean 4 module: [`SolvedConjectures/ProductMetricCovering.lean`](../../SolvedConjectures/ProductMetricCovering.lean)

## Main Statements

For a metric space $(X, d)$ and $r > 0$, let $\operatorname{cov}(X, d, r)$ denote the minimum number of closed $r$-balls needed to cover $X$, and let $d_1((x_1, y_1), (x_2, y_2)) := d_X(x_1, x_2) + d_Y(y_1, y_2)$ be the $\ell_1$-sum metric on $X \times Y$. Conjecture 1.1 of Cieliebak and Cieliebak (`arXiv:2611.15599`, Nov 2026) asked whether $\operatorname{cov}(X \times Y, d_1, r) \ge \operatorname{cov}(X, d_X, r)\,\operatorname{cov}(Y, d_Y, r)$ holds universally.

1. **Theorem 1 (Minimal $4 \times 7$ Disproof):** With circle arc-length metrics on $X_4 = \{0, 2, 6, 8\} \subset \mathbb{R}/12\mathbb{Z}$ and $Y_7 = \{0, 3, 8, 9, 14, 15, 20\} \subset \mathbb{R}/23\mathbb{Z}$ at $r = 5$, we have $\operatorname{cov}(X_4, 5) = 2$, $\operatorname{cov}(Y_7, 5) = 3$, and $\operatorname{cov}(X_4 \times Y_7, d_1, 5) = 5 < 6$.
2. **Theorem 2 (Componentwise Minimality for $(2, 3) \to 5$):** No $(2, 3) \to 5$ counterexample exists with $|X| \le 3$, $|Y| \le 3$, or $(|X|, |Y|) \in \{4, 5, 6\}^2$.
3. **Theorem 3 (Strict-Margin, Positive-Measure, Ratio $3/4$, and Euclidean-Hybrid Variants):** A $2/11$-rescaling gives a strict-margin ($\varepsilon = 1/11$) counterexample whose $\delta = 1/33$ interval thickening produces compact $1$-manifolds with boundary; a $6 \times 10$ rational space gives $\operatorname{cov} = 6 < 2 \cdot 4$ (ratio $3/4$); and a Euclidean rectangle gives a $4 \times 7$ hybrid counterexample at $r = 25$.
4. **Theorem 4 (General $(2, 2)$ Lower Bound):** For **all** metric spaces $(X, d_X), (Y, d_Y)$ and every $r \in \mathbb{R}$, $\operatorname{cov}(X, d_X, r) \ge 2$ and $\operatorname{cov}(Y, d_Y, r) \ge 2$ imply $\operatorname{cov}(X \times Y, d_1, r) \ge 4$.

## Lean 4 Declaration Map

All 10 public `theorem`/`lemma` declarations (plus the definitions `cov`, `SumProd`, `X4`, `Y7` and their metric/topological instances) in [`SolvedConjectures/ProductMetricCovering.lean`](../../SolvedConjectures/ProductMetricCovering.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| Covering number & $\ell_1$-product metric | `cov`, `cov_le_card`, `exists_not_covered_of_lt_cov`, `SumProd`, `sumProd_dist_def` | All metric spaces $X, Y$ |
| **Theorem 4** (General $(2,2)$ bound) | `cov_two_two_ge_four` | All metric spaces $(X, d_X), (Y, d_Y)$ and $r \in \mathbb{R}$ |
| Circle spaces $X_4, Y_7$ and distance tables | `X4`, `Y7`, `x4_dist_eq`, `y7_dist_eq` | Finite metric spaces |
| **Theorem 1** ($\operatorname{cov}(X_4, 5) = 2$, $\operatorname{cov}(Y_7, 5) = 3$, $\operatorname{cov}(X_4 \times Y_7, 5) \le 5$) | `cov_X4_eq_two`, `cov_Y7_eq_three`, `cov_X4_Y7_le_five` | $X_4, Y_7$ at $r = 5$ |
| Unconditional disproof of Conjecture 1.1 | `not_cieliebak_covering_conjecture` | Negation of universal $\ge$ |

## Related Literature

- **Primary source:** Kai Cieliebak and Milan Cieliebak, *Covering numbers of metric spaces*, [`arXiv:2611.15599`](https://arxiv.org/abs/2611.15599) (Nov 11, 2026), Conjecture 1.1, §3 (Lemma 3.5, Corollary 3.10), and §§4–5. Theorem 4 settles the general $(2,2)$ question posed in §3 of that preprint.
