# Cyclic Arrangement Inequality Conjecture (arXiv:2610.33653)

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact verification: [`scripts/javaheri_cyclic_arrangement_inequality/verify.py`](../../scripts/javaheri_cyclic_arrangement_inequality/verify.py), [`sos_certificates.json`](../../scripts/javaheri_cyclic_arrangement_inequality/sos_certificates.json), and [`test_verify.py`](../../scripts/javaheri_cyclic_arrangement_inequality/test_verify.py) (`7` tests)
- Lean 4 module: [`SolvedConjectures/JavaheriCyclicIneq.lean`](../../SolvedConjectures/JavaheriCyclicIneq.lean)

## Main Statements

For $a, b \ge 0$ with $a + b \ne 1$ and $c := (1 + a + b)/2$, let $N(a, b)$ be the largest $n \ge 1$ such that
$$\left(\sum_{i=1}^n x_i\right)\left(\sum_{i=1}^n x_i^a x_{i+1}^b\right) \le \left(\sum_{i=1}^n x_i^c\right)^2 \qquad \forall\, x_1,\dots,x_n \ge 0 \quad (x_{n+1} = x_1),$$
and set $N^*(a, b) := \max\{n \ge 1 : n = 1 \text{ or } (a+b-1)^2 \le 8ab \sin^2(\pi/n)\}$. Conjecture 1.3 (`conj:main`) of Javaheri (`arXiv:2610.33653`, Oct 2026) posited $N(a, b) = N^*(a, b)$ for all $a, b \ge 0$ with $a + b \ne 1$.

1. **Disproof of Conjecture 1.3 at $n = 3$ (Theorems 1.1–1.2):** Along the entire boundary curve $(a+b-1)^2 = 6ab$ ($a, b > 0$, $a + b \ne 1$), $N^*(a, b) = 3$ yet $N(a, b) \le 2$ via exact cubic Taylor coefficient $\frac{9}{4}(a+b-1)^2 \varepsilon^3 > 0$. Explicit integer witnesses violate the inequality both on the boundary, $(1, 6)$ at $(2, 3, 4)$, and in the strict interior, $(2, 9)$ at $(5, 6, 7)$.
2. **Disproof at $n = 4$ (Theorem 2.1, Proposition 2.2):** Explicit counterexamples at $(1, 4)$, $(1/4, 1/4)$, and strict-interior $(501/500, 1999/500)$ disprove the $n = 4$ triangle prediction $\sqrt{a}, \sqrt{b}, 1$ via quartic $k = 1 \leftrightarrow k = 2$ Fourier resonance.
3. **Complete $n = 2$ Characterization (Theorem 3.1):** For all $a, b > 0$, $N(a, b) \ge 2$ if and only if $(a + b - 1)^2 \le 8ab$, proved via $\cosh$ power series.
4. **Resolution of Three Open Polynomial Subcases (Theorems 4.1–4.3):** Exact rational $LDL^T$ Sum-of-Squares / Putinar certificates establish $N(1, 2) = 6$, $N(1, 3) = 4$, and $N(2, 2) = 5$ (combined with a $\kappa_0 = 1/3 > \cos(2\pi/5)$ spectral step for $(2, 2)$ and explicit $n = N^* + 1$ counterexamples).

## Lean 4 Declaration Map

All 9 public `theorem` declarations in [`SolvedConjectures/JavaheriCyclicIneq.lean`](../../SolvedConjectures/JavaheriCyclicIneq.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| $n = 3$ boundary & strict-interior disproofs | `conjecture1_false_boundary_1_6_n3`, `conjecture1_false_strict_interior_2_9_n3` | $(1,6)$ and $(2,9)$ |
| $n = 4$ boundary & symmetric disproofs | `conjecture1_false_boundary_1_4_n4`, `conjecture1_false_symmetric_quarter_n4` | $(1,4)$ and $(1/4, 1/4)$ |
| $n = N^* + 1$ counterexamples for $(1,2), (1,3), (2,2)$ | `counterexample_1_2_n7`, `counterexample_1_3_n5`, `counterexample_2_2_n6` | Upper bounds on $N(a,b)$ |
| **Theorem 4.1(1):** Global $n = 6$ inequality for $(1,2)$ | `ineq_1_2_n6`, `ineq_1_2_n6_rpow` | All $x \in \mathbb{R}^6$ and $x \in \mathbb{R}_{\ge 0}^6$ |

## Related Literature

- **Primary source:** M. Javaheri, *A new arrangement inequality (revised and extended version)*, [`arXiv:2610.33653`](https://arxiv.org/abs/2610.33653) (Oct 24, 2026), Theorem 1.2 ($N \le N^*$), Lemma 5.1 (spectral bound), and Section 8 (Conjecture `conj:main` and Table 1). An earlier boundary counterexample $N(6,1) = 2 < 3 = N^*(6,1)$ (equivalent by cyclic reversal to $(1,6)$) was also noted in `the-omega-institute/trureturing`.
