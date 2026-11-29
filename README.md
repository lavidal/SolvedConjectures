# SolvedConjectures

[![CI](https://github.com/lavidal/SolvedConjectures/actions/workflows/ci.yml/badge.svg)](https://github.com/lavidal/SolvedConjectures/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Self-contained proofs, counterexamples, LaTeX preprints, Lean 4 formalizations, and exact computational verifications for open conjectures across mathematics.

## Results

| # | Problem | Area | Main Result | Status | Artifacts |
| :---: | :--- | :--- | :--- | :---: | :--- |
| 1 | [OEIS A357567 Conj. 4 & Bala mod $p^5$ Apéry supercongruences](papers/bala-apery-mod-p5/) | Number Theory | Disproof ($v_3(u(3^i)) = 45$); $S_{58}$ characterization & unique minimal counterexample $46875 = 3 \cdot 5^6$; unified elementary proof of C1(a)–C6(b) | Lean 4 (Thms 1–3 complete; Thm 4 formal + exact cert) | [Paper](papers/bala-apery-mod-p5/paper.tex) · [Proof](papers/bala-apery-mod-p5/PROOF.md) · [Lean](SolvedConjectures/A357567Characterization.lean) · [Script](scripts/bala_apery_mod_p5/verify.py) |
| 2 | [OEIS A008793 MacMahon plane partition supercongruences](papers/macmahon-a008793/) | Combinatorics / Number Theory | Proof of $a(np^r) \equiv a(np^{r-1})^p \pmod{p^{4r}}$ for all primes $p$, plus sharper $\bmod\, 3^{4r+1}$ refinement at $p = 3$ | Lean 4 (complete, unconditional) | [Paper](papers/macmahon-a008793/paper.tex) · [Proof](papers/macmahon-a008793/PROOF.md) · [Lean](SolvedConjectures/MacMahonA008793.lean) · [Script](scripts/macmahon_a008793/verify.py) |

See each entry's overview page and `paper.tex` for full theorem statements, Lean declaration maps, and prior-work attribution.

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Root Lean 4 (`v4.33.1`) / Mathlib (`v4.33.1`) Lake project (`autoImplicit = false`) |
| [`SolvedConjectures.lean`](SolvedConjectures.lean), [`SolvedConjectures/`](SolvedConjectures/) | Lean 4 library modules (`HarmonicModP5`, `BalaAperyModP5`, `A357567Characterization`, `MacMahonA008793`) |
| [`AuditAxioms.lean`](AuditAxioms.lean) | Axiom audit checking all 224 public `theorem`/`lemma` declarations (`[propext, Classical.choice, Quot.sound]`) |
| [`papers/`](papers/) | AMS LaTeX preprints (`paper.tex`), complete written proofs (`PROOF.md`), and declaration maps |
| [`scripts/`](scripts/) | Exact standard-library integer/rational verification scripts (`verify.py`, zero floats) and `pytest` suites |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | Continuous integration: exact verification suites and `pdflatex` compilation of both papers |

## Building and Verifying

### Lean 4 Formalization

Requires [`elan`](https://github.com/leanprover/elan). From the repository root:

```sh
lake exe cache get      # fetch precompiled Mathlib olean cache (first time)
lake --wfail build
lake env lean AuditAxioms.lean
```

All **224** public `theorem` and `lemma` declarations across the four modules (`64 + 55 + 49 + 56`) compile with zero `sorry`, zero `native_decide`, and zero custom axioms, depending solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

### Exact Computational Certificates (Python, Zero Floats)

```sh
python -B scripts/bala_apery_mod_p5/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/bala_apery_mod_p5/test_verify.py -v

python -B scripts/macmahon_a008793/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/macmahon_a008793/test_verify.py -v
```

### LaTeX Preprints

```sh
cd papers/bala-apery-mod-p5 && pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../macmahon-a008793 && pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Acknowledgments

Portions of the Lean 4 formalization and computational verification scripts were developed with AI assistance. All formal theorems are machine-checked by the Lean 4 kernel (`v4.33.1`), and all finite certificates and computational checks are verified in exact arithmetic.

## Citation

If you use these results or formalizations, please cite [`CITATION.cff`](CITATION.cff). Licensed under the [MIT License](LICENSE).
