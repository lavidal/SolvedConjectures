# Refutation of Universal Real Stability in Question 9.2 and Real-Rootedness for Stack-Sorting Fibers (`arXiv:2611.13479` Sec. 9)

**Problem:** Section 9 (Conjectures 9.1 & 9.3 and Questions 9.2 & 9.4) of Colin Defant, *Log-Concavity in Narayana Transforms and Stack-Sorting Fibers*, [`arXiv:2611.13479`](https://arxiv.org/abs/2611.13479) (2026).

**Status:** **Partial Result (`Question 9.2 Universal Real Stability Refuted`, including $r=2$ binary nestohedra trees; Hurwitz/positive-real reduction Lemma 2.2, infinite $r=2$ Jacobi/Rolle families including $(2,0)/(0,2)$, and all $d \in \{0,1,2,3,4\}$ for arbitrary $p, q \ge 0$ proved; remaining $r=2$ $d \ge 5$ and general Conjectures 9.1 & 9.3 remain open).**

- **Theorem 1 (Negative Answer to Universal Real Stability in Question 9.2):** Exhibits $\pi = 2\,1\,4\,5\,6\,3\,7\,8\,9\,10\,11 \in S_{11}$ ($|s^{-1}(\pi)| = 5231$) whose laminar matroid basis generating polynomial $Z_{\mathcal{F}_\pi, \operatorname{Des}(\pi)}(\mathbf{x}, \mathbf{y})$ specializes to $2310 z^4 + 2200 z^3 + 660 z^2 + 60 z + 1$ with exact primitive Sturm root count `2` across squarefree degree `4` (a complex conjugate pair). Additional counterexamples are verified at $n = 12$ (cubic discriminant $-35760400 < 0$), $N = 9$ (plane-forest truncation $P_1$), and the 13-vertex $r = 2$ binary nestohedron tree $T_{4,3,4}$ ($173208z^4 + 106416z^3 + 20574z^2 + 1232z + 14$, exact Sturm count `2/4`), proving multivariate real stability fails even inside $r = 2$ binary nestohedra trees.
- **Theorem 2 & Lemmas 2.1–2.2 (Hurwitz Reduction & Exact Real-Rootedness for $r = 2$ Binary Nestohedra):** Proves exact Jacobi $(2,2)$ differential-raising identities (Lemma 2.1), establishes a general Hurwitz/positive-real interlacing reduction (Lemma 2.2) reducing real-rootedness of $S_{p,q,d}(z)$ to positivity of $\Sigma_{p,q,d}(t)$, and proves all-negative real-rootedness of $S_{p,q,d}(z)$ (and hence log-concavity of $\Gamma_\pi(z)$) for $(p,q) \in \{(0,0), (1,0), (0,1), (1,1), (2,0), (0,2), (d+1,0), (0,d+1)\}$ (all $d \ge 0$) and **all** $p, q \ge 0$ when $d \in \{0, 1, 2, 3, 4\}$ (via $\Sigma_{p,q,2} \ge 1$ and exact strictly-positive bivariate integer discriminant polynomials of 25 terms at $d=3$ and 169 terms at $d=4$). The remaining $r=2$ cases with $d \ge 5$ outside these infinite families remain open beyond certified finite ranges (`0 <= p, q, d <= 12`).
- **Theorem 3 (Path Legendre-Derivative Formula & $r=2$ Tree Correspondence):** Proves $s^{p-k} B_{p,k}((s^2-1)/(4s^2)) = \frac{p! 2^{k+1}(k+1)}{(p+k+2)!} P_{p+1}^{(k+1)}(s)$, consecutive interlacing $B_{p, k+1} \preceq B_{p, k}$, and $[t^0] R^d(P_{\operatorname{path}(q)} \cdot R(t P_{\operatorname{path}(p)})) = z S_{p,q,d}(z)$ for all $p, q, d \ge 0$.
- **Theorem 4 ($1$-Step Root Operator):** Proves $1$-step real-rootedness preservation under $R(P)_k = P_{k-1} + P_k + z P_{k+1}$ and $P_k \preceq R(P)_k$ (whenever $\deg R(P)_k \in \{\deg P_k, \deg P_k+1\}$) for interlacing sequences in $(-\infty, 0)$.

## Files

- [`paper.tex`](paper.tex) — Self-contained pure-ASCII AMS LaTeX manuscript.
- [`PROOF.md`](PROOF.md) — Complete line-by-line mathematical exposition.
- [`../../scripts/defant_stack_sorting_fiber_real_rootedness/verify.py`](../../scripts/defant_stack_sorting_fiber_real_rootedness/verify.py) — Exact primitive integer/rational & Sturm PRS verifier (zero floats).
- [`../../scripts/defant_stack_sorting_fiber_real_rootedness/test_verify.py`](../../scripts/defant_stack_sorting_fiber_real_rootedness/test_verify.py) — Automated regression suite (`pytest` / `unittest`, 9 tests).
- [`../../SolvedConjectures/DefantStackSorting.lean`](../../SolvedConjectures/DefantStackSorting.lean) — Partial Lean 4 formalization (28 audited declarations covering Theorem 1, Lemma 2.1, Theorem 2(6) $\Sigma_{p,q,2..4} > 0$, Theorem 3, and Theorem 4).

## Lean 4 Declaration Map

All 28 public `theorem` declarations in [`SolvedConjectures/DefantStackSorting.lean`](../../SolvedConjectures/DefantStackSorting.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| **Theorem 1** (All 4 Question 9.2 non-real-rooted refutations) | `westS_pi11`, `westS_pi12`, `eval_treeN11_coeff0`, `eval_treeN12_coeff0`, `eval_treeN9_coeff1`, `eval_treeT434_coeff0`, `splits_cubic_disc3_nonneg`, `splits_quartic_disc4_nonneg`, `not_splits_Q_n11`, `not_splits_Q_n12`, `not_splits_P1_N9`, `not_splits_Q_T434` | Complete refutation ($n=11, 12$, $N=9$, $T_{4,3,4}$) |
| **Lemma 2.1** (All 6 Jacobi identities) | `lemma2_1_part1a`, `lemma2_1_part1b`, `lemma2_1_part2`, `lemma2_1_part3`, `lemma2_1_part4`, `lemma2_1_part5`, `lemma2_1_part6a`, `lemma2_1_part6b` | All integers $d \ge 0$ |
| **Theorem 2(6)** ($\Sigma_{p,q,d} > 0$ for $d \in \{2, 3, 4\}$) | `Sigma_pq2_eq`, `Sigma_pq2_ge_one`, `Sigma_pq2_pos`, `Sigma_pq3_pos`, `cubic_pos_of_disc_neg`, `Sigma_pq4_pos` | All $p, q \ge 0$ (complex Hurwitz Lemma 2.2 in `PROOF.md`) |
| **Theorem 3** (Path Legendre-derivative formula) | `theorem3_path_legendre` | All $p \ge 1, 0 \le k \le p$ |
| **Theorem 4** ($1$-step $R$-operator preservation & interlacing) | `theorem4_rootOp_real_rooted` | All finite negative-rooted interlacing sequences |

## Verification

```sh
python -B scripts/defant_stack_sorting_fiber_real_rootedness/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/defant_stack_sorting_fiber_real_rootedness/test_verify.py -v
```
