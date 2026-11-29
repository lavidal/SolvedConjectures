# SolvedConjectures

[![CI](https://github.com/lavidal/SolvedConjectures/actions/workflows/ci.yml/badge.svg)](https://github.com/lavidal/SolvedConjectures/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Self-contained proofs, LaTeX preprints, exact integer/rational verification scripts, and unconditional Lean 4 formalizations for conjectures in number theory and enumerative combinatorics from the [OEIS](https://oeis.org/).

## Results

1. **Disproof and Characterization of OEIS [A357567](https://oeis.org/A357567) Conjecture 4 & Bala's Modulo $p^5$ Apéry Supercongruences**
   - [Paper (`paper.tex`)](papers/bala-apery-mod-p5/paper.tex) · [Detailed Proof](papers/bala-apery-mod-p5/PROOF.md) · [Overview & Theorem Map](papers/bala-apery-mod-p5/) · [Lean Modules](SolvedConjectures/A357567Characterization.lean)
   - Let $A(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$ (`A005259`), $B(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}$ (`A005258`), and $u(n) = 3^{42} A(n)^{25} - 5^{25} B(n)^{42}$.
   - **Disproof (`disproof_A357567_conj4`, `SolvedConjectures/BalaAperyModP5.lean`):** Unconditional Lean 4 proof that $v_3(u(3^i)) = 45$ for all $i \ge 1$, refuting $(3^i)^5 \mid u(3^i)$ for every $i \ge 10$ ($3^{10} = 59049$).
   - **Characterization and Minimal Counterexample (`SolvedConjectures/A357567Characterization.lean` + `scripts/bala_apery_mod_p5/verify.py`):** Exact characterization on $i \le 9 \lor j \le 6$ identifying the 58-element surviving set $S_{58} \subset \mathbb{N}^2$ (plus exclusion of $(i \ge 10, j \ge 7)$ whenever $v_3(B(5^j)) \ne 1$, verified for $j \in \{7,8,9\}$), establishing relative to a finite deterministic modular certificate (up to $n = 98415$) that **$n = 46875 = 3 \cdot 5^6$** is the unique smallest counterexample in `A003593`.
   - **Unified Elementary Modulo $p^5$ Framework (`SolvedConjectures/HarmonicModP5.lean`, `BalaAperyModP5.lean`):** Self-contained proof of all 12 coupled congruences **C1(a)–C6(b)** across ten OEIS entries (`A212334`, `A357507`, `A352655`, `A357506`, `A357567`, `A357956`–`A357960`) without $p$-adic Gamma functions or Bernoulli numbers, providing unconditional Lean 4 formalizations including `A357506`, `A357956`, `A357957`, `A357959`, and `A357960`.
   - **Related Work:** Paper/SymPy proofs of C1(a)–C6(b) mod $p^5$ (and $r \ge 2, p \ge 7$) were published by Roberto Blanco Gómez (`doi:10.5281/zenodo.23444846` / `23444847`, Oct 2026); independent Lean 4 proofs of individual entries appeared on `google-deepmind/formal-conjectures` (`tanclary` PR `#8325` for `A212334`) and `lefttosolve2/open-math-agents` (`A357507`, `A352655`, `A357958`, and PR `#72263` disproving `A357567` Conj 4 at $59049$).

2. **MacMahon Box Plane Partition Supercongruences (OEIS [A008793](https://oeis.org/A008793)) and Modulo $3^{4r+1}$ Refinement**
   - [Paper (`paper.tex`)](papers/macmahon-a008793/paper.tex) · [Detailed Proof](papers/macmahon-a008793/PROOF.md) · [Overview & Theorem Map](papers/macmahon-a008793/) · [Lean Module](SolvedConjectures/MacMahonA008793.lean)
   - Let $a(n) = H(n)^3 H(3n) / H(2n)^3$ where $H(m) = \prod_{k=0}^{m-1} k!$.
   - **Main Supercongruence (`bala_A008793_supercongruence`):** Unconditional Lean 4 proof of $a(n p^r) \equiv a(n p^{r-1})^p \pmod{p^{4r}}$ for every prime $p$ and all $n, r \ge 1$.
   - **Sharper $p = 3$ Refinement (`bala_A008793_three`):** Unconditional Lean 4 proof of the stronger congruence $a(n \cdot 3^r) \equiv a(n \cdot 3^{r-1})^3 \pmod{3^{4r+1}}$ for all $n, r \ge 1$.
   - **Related Work:** Earlier proofs of the $\bmod p^{4r}$ congruence appeared in `rbajaj5/a183068-supercongruence#78` (Jul 2026, informal + Python) and `lefttosolve2/open-math-agents#13260` (Nov 2026, Lean 4). Neither addresses the sharper $\bmod 3^{4r+1}$ bound.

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

Portions of the Lean 4 formalization and computational verification scripts were developed with AI assistance. All formal theorems are machine-checked by the Lean 4 kernel (`v4.33.1`), and all finite modular certificates are checked in exact integer arithmetic.

## Citation

If you use these results or formalizations, please cite [`CITATION.cff`](CITATION.cff). Licensed under the [MIT License](LICENSE).
