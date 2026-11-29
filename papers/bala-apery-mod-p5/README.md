# Bala Modulo $p^5$ Apéry Supercongruences & OEIS A357567 Conjecture 4

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact verification: [`scripts/bala_apery_mod_p5/verify.py`](../../scripts/bala_apery_mod_p5/verify.py) (`4,821` exact checks, zero floats) and [`test_verify.py`](../../scripts/bala_apery_mod_p5/test_verify.py) (`10` tests)
- Lean 4 modules: [`HarmonicModP5.lean`](../../SolvedConjectures/HarmonicModP5.lean), [`BalaAperyModP5.lean`](../../SolvedConjectures/BalaAperyModP5.lean), [`A357567Characterization.lean`](../../SolvedConjectures/A357567Characterization.lean)

## Main Statements

Let $A(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2$ ([A005259](https://oeis.org/A005259)), $B(n) = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}$ ([A005258](https://oeis.org/A005258)), and $u(n) = 3^{42} A(n)^{25} - 5^{25} B(n)^{42}$.

1. **Theorem 1 (Master Apéry $\bmod p^5$ Theorem):** For every prime $p \ge 5$, with $H_2 = \sum_{k=1}^{p-1} k^{-2} \in \mathbb{Z}_{(p)}$ and $W = p^2 H_2 \in p^3 \mathbb{Z}_{(p)}$,
   $$A(p - 1) \equiv 1 + W, \quad A(p) \equiv 5 - 7W, \quad 2 B(p - 1) \equiv 2 + 5W, \quad 2 B(p) \equiv 6 - 5W \pmod{p^5}.$$
2. **Corollary 2 (All 12 Bala Congruences C1(a)–C6(b)):** All twelve congruences modulo $p^5$ follow simultaneously by cancelling the linear $W$-term ($W^2 \equiv 0 \pmod{p^5}$), including $p = 3$ cases and $\mathbb{Z}_{(p)}$-quotient forms.
3. **Theorem 3 (Unconditional Disproof of A357567 Conjecture 4 at Powers of $3$):** $v_3(u(3^i)) = 45$ for every $i \ge 1$, so $(3^i)^5 \nmid u(3^i)$ for all $i \ge 10$ ($3^{10} = 59049$).
4. **Theorem 4 & Minimal Counterexample Corollary:** Define
   $$S_{58} := \{(i, j) \in \mathbb{N}^2 : (i = 0 \land j \le 6) \lor (1 \le i \le 8 \land j \le 5) \lor (i = 9 \land j \le 2)\}.$$
   For all $i \le 9 \lor j \le 6$, $(3^i 5^j)^5 \mid u(3^i 5^j) \iff (i, j) \in S_{58}$, and $(i \ge 10, j \ge 7)$ fails unconditionally whenever $v_3(B(5^j)) \ne 1$ (verified for $j \in \{7, 8, 9\}$). Relative to the finite deterministic certificate `FiniteBaseCertificate` ($n \le 98415$), **$n = 46875 = 3^1 \cdot 5^6$** is the unique smallest counterexample to OEIS `A357567` Conjecture 4.

## Lean 4 Declaration Map

All 168 public theorems/lemmas across the three modules (`64` in `HarmonicModP5`, `55` in `BalaAperyModP5`, `49` in `A357567Characterization`) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`.

| Result (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope & Notes |
| :--- | :--- | :--- |
| Lemma 1 (Dual identity for $B(n)$) | `aperyB_dual`, `aperyB_odd`, `two_dvd_aperyB_add_pred` | Unconditional, all $n \in \mathbb{N}$ |
| Lemma 2 (Harmonic congruences mod $p^5$) | `pow_dvd_H1`–`pow_dvd_H4`, `two_mul_p_H1_eq_neg_W`, `pow_dvd_S22`, `pow_dvd_S31` | Unconditional, prime $p \ge 7$ |
| Lemma 3 ($\binom{ap}{p} \bmod p^5$) | `choose_mul_prime_zmod`, `two_mul_choose_mul_prime_mod_p5`, `fd3_choose_mod_p5`, `fd4_choose_mod_p5` | Unconditional, prime $p \ge 7$ |
| Lemma 4 ($g(x)$ method) | `pow_dvd_sum_h1_sq_div_sq`, `pow_dvd_sum_e2_div_sq`, `two_mul_p3_S21_eq_three_W` | Unconditional, prime $p \ge 7$ |
| **Theorem 1** | `aperyA_pred_mod_p5`, `aperyA_mod_p5`, `two_mul_aperyB_mod_p5`, `two_mul_aperyB_pred_mod_p5` | Unconditional, all primes $p \ge 5$ |
| **Corollary 2** (C1(a)–C6(b)) | `bala_C1a_A212334` through `bala_C6b_A357960`, `bala_C1a_A212334_quot`, `bala_C3b_A357567_quot`, `bala_C4b_A357957_quot` | Unconditional ($p \ge 3$ or $p \ge 5$) |
| Lemma 5 & **Theorem 3** | `aperyA_three_pow_mod_81`, `aperyB_three_pow_mod_81`, `uA357567_three_pow_valuation`, `disproof_A357567_conj4` | Unconditional ($i \ge 1$, counterexample $59049$) |
| Lemmas 6–7 ($3$-/$5$-adic blocks & Lucas mod $3$) | `aperyA_mul_three_pow_mod_81`, `aperyB_mul_three_pow_mod_81`, `aperyA_mod_3`, `aperyA_mul_five_pow_mod_step`, `aperyB_mul_five_pow_mod_step` | Unconditional |
| **Theorem 4** & **Min Counterexample** | `S58`, `FiniteBaseCertificate`, `uA357567_S58_dvd`, `theorem4_outside_tail_corner`, `minimal_counterexample_46875`, `theorem4_tail_corner_of_three_dvd_or_not_dvd`, `theorem4_full_characterization_conditional` | Conditional on `FiniteBaseCertificate` (checked in `verify.py`); full $\mathbb{N}^2$ conditional on `htail` |

## Related Literature

- **Roberto Blanco Gómez**, *Second-order supercongruences: Apéry numbers, sums of binomial powers and Bala's $p^{3r+3}$ conjectures*, Zenodo, Oct 18, 2026 (`doi:10.5281/zenodo.23444846` / `23444847`): paper/SymPy proofs of C1(a)–C6(b) mod $p^5$ and $r \ge 2$ ($p \ge 7$) via $p$-adic Gamma expansions and creative telescoping, without Lean 4 formalization or `A357567` Conjecture 4.
- **Individual Lean 4 formalizations**: `tanclary` (`google-deepmind/formal-conjectures` PR `#8325` for `A212334`) and `lefttosolve2/open-math-agents` (`A357507`, `A352655`, `A357958`, and PR `#72263` disproving `A357567` Conj 4 at $59049$). This package contributes the $S_{58}$ characterization + unique minimal counterexample $46875$, the unified elementary $\bmod p^5$ framework, and the first unconditional Lean 4 formalization of `A357506`, `A357567` (Conj 1 & 3), `A357956`, `A357957`, `A357959`, and `A357960`.
