# MacMahon Box Plane Partition Supercongruences (OEIS A008793)

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact verification: [`scripts/macmahon_a008793/verify.py`](../../scripts/macmahon_a008793/verify.py) (`5,657` exact checks, zero floats) and [`test_verify.py`](../../scripts/macmahon_a008793/test_verify.py) (`7` tests)
- Lean 4 module: [`SolvedConjectures/MacMahonA008793.lean`](../../SolvedConjectures/MacMahonA008793.lean)

## Main Statements

Let $H(m) = \prod_{k=0}^{m-1} k!$ and $a(n) = H(n)^3 H(3n) / H(2n)^3$ ([A008793](https://oeis.org/A008793)), the count of plane partitions inside an $n \times n \times n$ box.

1. **Theorem 1 (Bala's OEIS A008793 Supercongruence):** For every prime $p$ and all integers $n, r \ge 1$,
   $$a(n p^r) \equiv a(n p^{r-1})^p \pmod{p^{4r}}.$$
2. **Theorem 2 (Sharper $p = 3$ Refinement):** For all integers $n, r \ge 1$,
   $$a(n \cdot 3^r) \equiv a(n \cdot 3^{r-1})^3 \pmod{3^{4r+1}}.$$

## Lean 4 Declaration Map

All 56 public `theorem`/`lemma` declarations (plus 8 definitions; 64 public declarations total) in [`SolvedConjectures/MacMahonA008793.lean`](../../SolvedConjectures/MacMahonA008793.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| Definitions $H(n), a(n)$ and initial values | `hyperfactorial`, `macMahonA`, `hyperfactorial_pos`, `macMahonA_pos`, `macMahonA_0`–`macMahonA_3` | All $n \in \mathbb{N}$ |
| Lemma 1 (Divisor kernel, integrality, 2-adic parity) | `Tsum`, `Sd`, `Sd_nonneg`, `Sd_two_of_odd`, `hyperfactorial_cube_dvd`, `two_dvd_macMahonA_of_pos`, `four_dvd_macMahonA_sq` | All $n \ge 0$ ($n \ge 1$ for $2 \mid a(n)$) |
| Lemma 2 (Cleared prime-power identity) | `hyperfactorialCoprime`, `hyperfactorial_mul_prime`, `macMahonA_mul_prime_identity` | All $p > 0$, $N \ge 0$ |
| Lemma 3 (Unit-group lift and pairing) | `unitPow`, `hCoprimeUnit`, `Tunit`, `ratio_unit_eq_prod_Tunit`, `Tunit_mul_symm` | Prime $p$, $p \mid M$ |
| Lemmas 4–5 (Nilpotent collapse & inverse-square blocks) | `one_add_pow_of_sq_eq_zero`, `prod_one_add_mul_of_sq_eq_zero`, `pow_dvd_sum_sq_not_dvd`, `sum_inv_sq_block_zmod` | Prime $p$, $p^a \mid L$ |
| **Theorem 1** ($p \ge 5, p=3, p=2$) & **Theorem 2** ($p=3$) | `bala_A008793_ge5`, `bala_A008793_three`, `bala_A008793_two`, `bala_A008793_supercongruence` | All primes $p$, $n, r \ge 1$ |

## Related Literature

- **Main $\bmod p^{4r}$ congruence (Theorem 1):** An informal proof with Python checks was posted in [`rbajaj5/a183068-supercongruence#78`](https://github.com/rbajaj5/a183068-supercongruence/pull/78) (July 30, 2026), and a Lean 4 formalization was merged in [`lefttosolve2/open-math-agents#13260`](https://github.com/lefttosolve2/open-math-agents/pull/13260) (November 28, 2026). Neither notes or proves the sharper $\bmod 3^{4r+1}$ refinement (**Theorem 2**).
- **Fixed-length factorial ratios:** Roberto Blanco Gómez (`doi:10.5281/zenodo.23426706` / `23433599`, Oct 2026) proves $\bmod p^{3k}$ congruences for fixed-length balanced factorial ratios via Jacobsthal–Kazandzidis congruences, whereas `A008793` is a growing-length hyperfactorial ratio with a Frobenius $p$-th power and $\bmod p^{4r}$ ($\bmod 3^{4r+1}$) modulus.
