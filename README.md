# SolvedConjectures

[![CI](https://github.com/lavidal/SolvedConjectures/actions/workflows/ci.yml/badge.svg)](https://github.com/lavidal/SolvedConjectures/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Self-contained proofs, counterexamples, LaTeX preprints, Lean 4 formalizations, and exact computational verifications for open conjectures across mathematics.

## Results

| # | Problem | Area | Main Result | Status | Artifacts |
| :---: | :--- | :--- | :--- | :---: | :--- |
| 1 | [OEIS A357567 Conj. 4 & Bala mod $p^5$ Apéry supercongruences](papers/bala-apery-mod-p5/) | Number Theory | Disproof ($v_3(u(3^i)) = 45$); $S_{58}$ characterization & unique minimal counterexample $46875 = 3 \cdot 5^6$; unified elementary proof of C1(a)–C6(b) | Lean 4 (Thms 1–3 complete; Thm 4 formal + exact cert) | [Paper](papers/bala-apery-mod-p5/paper.tex) · [Proof](papers/bala-apery-mod-p5/PROOF.md) · [Lean](SolvedConjectures/A357567Characterization.lean) · [Script](scripts/bala_apery_mod_p5/verify.py) |
| 2 | [OEIS A008793 MacMahon plane partition supercongruences](papers/macmahon-a008793/) | Combinatorics / Number Theory | Proof of $a(np^r) \equiv a(np^{r-1})^p \pmod{p^{4r}}$ for all primes $p$, plus sharper $\bmod\, 3^{4r+1}$ refinement at $p = 3$ | Lean 4 (complete, unconditional) | [Paper](papers/macmahon-a008793/paper.tex) · [Proof](papers/macmahon-a008793/PROOF.md) · [Lean](SolvedConjectures/MacMahonA008793.lean) · [Script](scripts/macmahon_a008793/verify.py) |
| 3 | [Product metric covering numbers (`arXiv:2611.15599` Conj. 1.1)](papers/cieliebak-product-metric-covering/) | Metric & Discrete Geometry | Minimal $4 \times 7$ circle disproof ($\operatorname{cov} = 5 < 2 \cdot 3$), minimality & manifold/hybrid variants, plus general $(2, 2) \to \ge 4$ theorem | Lean 4 (Disproof & $(2,2)$ bound) + Z3 | [Paper](papers/cieliebak-product-metric-covering/paper.tex) · [Proof](papers/cieliebak-product-metric-covering/PROOF.md) · [Lean](SolvedConjectures/ProductMetricCovering.lean) · [Script](scripts/cieliebak_product_metric_covering/verify.py) |
| 4 | [Cyclic arrangement inequality (`arXiv:2610.33653` Conj. 1.3)](papers/javaheri-cyclic-arrangement-inequality/) | Analysis / Inequalities | Disproof on boundary & interior ($n = 3, 4$), full $n = 2$ characterization, and exact SOS proofs of $N(1, 2) = 6$, $N(1, 3) = 4$, $N(2, 2) = 5$ | Lean 4 (Disproofs & $N(1,2)$) + Exact SOS | [Paper](papers/javaheri-cyclic-arrangement-inequality/paper.tex) · [Proof](papers/javaheri-cyclic-arrangement-inequality/PROOF.md) · [Lean](SolvedConjectures/JavaheriCyclicIneq.lean) · [Script](scripts/javaheri_cyclic_arrangement_inequality/verify.py) |
| 5 | [Zombie damage number of cographs (`arXiv:2607.16382` Conj. 20)](papers/zombie-damage-cograph-exact/) | Graph Theory | Complete proof of $\operatorname{zdmg}(G) = q(H_{(1)}) + q(H_{(2)})$ for all finite simple connected universal-free cographs | Lean 4 (complete, unconditional) | [Paper](papers/zombie-damage-cograph-exact/paper.tex) · [Proof](papers/zombie-damage-cograph-exact/PROOF.md) · [Lean](SolvedConjectures/ZombieDamageCograph.lean) · [Script](scripts/zombie_damage_cograph_exact/verify.py) |
| 6 | [Sun 2D zero-sum conjecture (`arXiv:2606.18234` Conj. 1.2)](papers/sun-2606-18234-zero-sum/) | Additive Combinatorics | Hypercube bound $s_r(n) \ge 2(2^r-1)(n-1)+1$; disproof of $s_2(n)=4n+1$ ($n \ge 4$) and $t_2(n)=4n+1$ ($\gcd(n,6)=1, n \ge 5$); Howell certificates ($s_2(3)=13, s_1(4\text{--}7)$) | Lean 4 (Thms 1–2, Prop 3, $w_2(2) \ge 5$) + Exact Howell | [Paper](papers/sun-2606-18234-zero-sum/paper.tex) · [Proof](papers/sun-2606-18234-zero-sum/PROOF.md) · [Lean](SolvedConjectures/SunZeroSum2D.lean) · [Script](scripts/sun_2606_18234_zero_sum/verify.py) |
| 7 | [Real-exponent exponential moments (`arXiv:2512.12254` Conj. 4.8)](papers/brazitikos-pandis-real-exponent-exponential-moment/) | Analysis / Probability | Complete proof of $\mathbb{E}[(\sum a_i X_i)^q] \ge \min_{k \le n} \rho(k,q)$ for **all** $n \ge 1$ and **all** real $q > 0$, closing $q > 4, n \ge 3$, plus equality characterization | Complete proof + exact / 60-digit verifier | [Paper](papers/brazitikos-pandis-real-exponent-exponential-moment/paper.tex) · [Proof](papers/brazitikos-pandis-real-exponent-exponential-moment/PROOF.md) · [Script](scripts/brazitikos_pandis_real_exponent_exponential_moment/verify.py) |
| 8 | [Chordal zombie damage bound (`arXiv:2607.16382` Conj. 21 & Prob. 25)](papers/zombie-damage-chordal-bound/) | Graph Theory / Pursuit-Evasion | Proof of $\operatorname{dmg}(G)=\operatorname{zdmg}(G) \le \gamma_c(G)-1$ for all connected chordal $G$; disproof of $\lfloor \gamma_c(G)/2 \rfloor$ bound via 12-vertex $G_3$ & infinite family $G_t$ | Lean 4 (complete, unconditional) | [Paper](papers/zombie-damage-chordal-bound/paper.tex) · [Proof](papers/zombie-damage-chordal-bound/PROOF.md) · [Lean](SolvedConjectures/ZombieDamageChordal.lean) · [Script](scripts/zombie_damage_chordal_bound/verify.py) |

See each entry's overview page and `paper.tex` for full theorem statements, Lean declaration maps, and prior-work attribution.

## Selected Partial Results & Bounds

Verified breakthroughs and counterexamples to conjectured proof strategies where the broader parent conjecture remains open in general:

| # | Problem | Area | Verified Result | Status | Artifacts |
| :---: | :--- | :--- | :--- | :---: | :--- |
| **P1** | [3D unit cube cubic TSP constant (`arXiv:2611.03403` Sec. 4)](papers/bollobas-meir-gordeev-3d-cube-cubic-tour/) | Discrete Geometry | Certified upper bound $C \le \frac{2321939220567163}{37500000000000} \approx 61.91838$ (**$29.8\%$ below** Gordeev's $36\sqrt{6} \approx 88.18163$); $n \in \{2,3\}$ ($6\sqrt{3}$), cube-vertex $k=3\text{--}8$, and $5$-obtuse witness | Certified bound (`C = 2^{7/2}` open) | [Paper](papers/bollobas-meir-gordeev-3d-cube-cubic-tour/paper.tex) · [Proof](papers/bollobas-meir-gordeev-3d-cube-cubic-tour/PROOF.md) · [Script](scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/verify.py) |
| **P2** | [Stack-sorting fiber real stability & $r=2$ real-rootedness (`arXiv:2611.13479` Sec. 9)](papers/defant-stack-sorting-fiber-real-rootedness/) | Algebraic Combinatorics | **Question 9.2 universal real stability refuted** ($n=11, 12$, $N=9$, & $r=2$ tree $T_{4,3,4}$); Hurwitz positive-real reduction (Lemma 2.2); exact real-rootedness of $S_{p,q,d}$ for $(0,0), (1,0), (0,1), (1,1), (2,0), (0,2), (d+1,0), (0,d+1)$ (all $d \ge 0$) & **all** $p,q \ge 0$ when $d \in \{0,1,2,3,4\}$; path Legendre-derivative + $r=2$ tree correspondence + $1$-step $R$-operator | Lean 4 (Q9.2, Lem 2.1, $\Sigma_{p,q,2..4}>0$, Thms 3–4) + Hurwitz | [Paper](papers/defant-stack-sorting-fiber-real-rootedness/paper.tex) · [Proof](papers/defant-stack-sorting-fiber-real-rootedness/PROOF.md) · [Lean](SolvedConjectures/DefantStackSorting.lean) · [Script](scripts/defant_stack_sorting_fiber_real_rootedness/verify.py) |

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Root Lean 4 (`v4.33.1`) / Mathlib (`v4.33.1`) Lake project (`autoImplicit = false`) |
| [`SolvedConjectures.lean`](SolvedConjectures.lean), [`SolvedConjectures/`](SolvedConjectures/) | Lean 4 library modules (`HarmonicModP5`, `BalaAperyModP5`, `A357567Characterization`, `MacMahonA008793`, `ProductMetricCovering`, `JavaheriCyclicIneq`, `ZombieDamageCograph`, `SunZeroSum2D`, `ZombieDamageChordal`, `DefantStackSorting`) |
| [`AuditAxioms.lean`](AuditAxioms.lean) | Axiom audit checking all 395 public `theorem`/`lemma` declarations (`[propext, Classical.choice, Quot.sound]`) |
| [`papers/`](papers/) | AMS LaTeX preprints (`paper.tex`), complete written proofs (`PROOF.md`), and declaration maps |
| [`scripts/`](scripts/) | Exact integer/rational, symbolic (`sympy`), SMT (`z3-solver`), and high-precision (`mpmath`) verification scripts (`verify.py`) and `pytest` suites |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | Continuous integration: exact verification suites and `pdflatex` compilation of all preprints |

## Building and Verifying

### Lean 4 Formalization

Requires [`elan`](https://github.com/leanprover/elan). From the repository root:

```sh
lake exe cache get      # fetch precompiled Mathlib olean cache (first time)
lake --wfail build
lake env lean AuditAxioms.lean
```

All **395** public `theorem` and `lemma` declarations across the ten modules (`64 + 55 + 49 + 56 + 10 + 9 + 24 + 28 + 42 + 58`) compile with zero `sorry`, zero `native_decide`, and zero custom axioms, depending solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

### Computational Verification Suites

Requires `pytest`, `sympy` (for symbolic/SOS checks), `z3-solver` (for finite-metric minimality checks), and `mpmath` (for $60$-digit quadrature cross-checks):

```sh
python -B scripts/bala_apery_mod_p5/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/bala_apery_mod_p5/test_verify.py -v

python -B scripts/macmahon_a008793/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/macmahon_a008793/test_verify.py -v

python -B scripts/cieliebak_product_metric_covering/verify.py
python -B scripts/cieliebak_product_metric_covering/verify_minimality_z3.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/cieliebak_product_metric_covering/test_verify.py -v

python -B scripts/javaheri_cyclic_arrangement_inequality/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/javaheri_cyclic_arrangement_inequality/test_verify.py -v

python -B scripts/zombie_damage_cograph_exact/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/zombie_damage_cograph_exact/test_verify.py -v

python -B scripts/sun_2606_18234_zero_sum/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/sun_2606_18234_zero_sum/test_verify.py -v

python -B scripts/brazitikos_pandis_real_exponent_exponential_moment/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/brazitikos_pandis_real_exponent_exponential_moment/test_verify.py -v

python -B scripts/zombie_damage_chordal_bound/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/zombie_damage_chordal_bound/test_verify.py -v

python -B scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/test_verify.py -v

python -B scripts/defant_stack_sorting_fiber_real_rootedness/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/defant_stack_sorting_fiber_real_rootedness/test_verify.py -v
```

### LaTeX Preprints

```sh
for d in papers/*; do (cd "$d" && pdflatex -interaction=nonstopmode -halt-on-error paper.tex); done
```

## Acknowledgments

Portions of the Lean 4 formalization and computational verification scripts were developed with AI assistance. All formal theorems are machine-checked by the Lean 4 kernel (`v4.33.1`), and all finite certificates and computational checks are verified in exact arithmetic.

## Citation

If you use these results or formalizations, please cite [`CITATION.cff`](CITATION.cff). Licensed under the [MIT License](LICENSE).
