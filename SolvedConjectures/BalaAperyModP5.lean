import SolvedConjectures.HarmonicModP5

/-!
# Peter Bala's Modulo $p^5$ Apéry Supercongruences and Disproof of OEIS A357567 Conjecture 4

This module provides a complete, unconditional, zero-`sorry`, zero-external-theorem Lean 4
formalization of:
1. **Theorem 1** (`aperyA_pred_mod_p5`, `aperyA_mod_p5`, `two_mul_aperyB_mod_p5`,
   `two_mul_aperyB_pred_mod_p5`): For every prime $p \ge 5$, in `ZMod (p ^ 5)`,
   $$A(p - 1) = 1 + W, \quad A(p) = 5 - 7W, \quad 2 B(p - 1) = 2 + 5W, \quad 2 B(p) = 6 - 5W,$$
   where $W = p^2 \sum_{k=1}^{p-1} k^{-2}$.
2. **Corollary 2** (`bala_C1a_A212334` through `bala_C6b_A357960`): All 12 modulo $p^5$
   supercongruence conjectures (C1(a)–C6(b)) from Peter Bala's October 27, 2022 note
   *Some conjectural supercongruences for the Apéry numbers* (OEIS `A212334`, `A357507`,
   `A352655`, `A357506`, `A357567`, `A357956`, `A357957`, `A357958`, `A357959`, `A357960`),
   including the $p = 3$ cases wherever claimed on OEIS.
3. **Theorem 3** (`uA357567_three_pow_valuation`, `disproof_A357567_conj4`): Complete
   unconditional disproof of OEIS `A357567` Conjecture 4, showing $3^{45} \mid u(3^i)$ and
   $3^{46} \nmid u(3^i)$ for every $i \ge 1$, so $n^5 \nmid u(n)$ for all $n = 3^i$ ($i \ge 10$),
   with explicit counterexample $n = 3^{10} = 59049$.
-/

namespace BalaAperyModP5

open Finset BigOperators

/-- Apéry numbers for $\zeta(3)$ (OEIS A005259):
$A(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$. -/
def aperyA (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

/-- Apéry numbers for $\zeta(2)$ (OEIS A005258):
$B(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}$. -/
def aperyB (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (n + k).choose k

/-- The sequence $u(n) = 3^{42} A(n)^{25} - 5^{25} B(n)^{42}$ from OEIS A357567 Conj 3 & 4. -/
def uA357567 (n : ℕ) : ℤ :=
  (3 : ℤ) ^ 42 * (aperyA n : ℤ) ^ 25 - (5 : ℤ) ^ 25 * (aperyB n : ℤ) ^ 42

theorem aperyA_0 : aperyA 0 = 1 := by decide
theorem aperyA_1 : aperyA 1 = 5 := by decide
theorem aperyA_2 : aperyA 2 = 73 := by decide
theorem aperyA_3 : aperyA 3 = 1445 := by decide
theorem aperyA_4 : aperyA 4 = 33001 := by decide
theorem aperyA_5 : aperyA 5 = 819005 := by decide

theorem aperyB_0 : aperyB 0 = 1 := by decide
theorem aperyB_1 : aperyB 1 = 3 := by decide
theorem aperyB_2 : aperyB 2 = 19 := by decide
theorem aperyB_3 : aperyB 3 = 147 := by decide
theorem aperyB_4 : aperyB 4 = 1251 := by decide
theorem aperyB_5 : aperyB 5 = 11253 := by decide

section Lemma1DualB

/-- Forward-difference identity for binomial coefficients:
$\sum_{m=0}^d (-1)^{d-m} \binom{d}{m} \binom{a+m}{n} = \binom{a}{n-d}$ for $d \le n$. -/
lemma forward_diff_choose (d a n : ℕ) (hd : d ≤ n) :
    ∑ m ∈ range (d + 1), (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose n : ℤ) =
      (a.choose (n - d) : ℤ) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have hdn : d ≤ n := by omega
    have hsplit :
        ∑ m ∈ range (d + 2), (-1 : ℤ) ^ (d + 1 - m) * ((d + 1).choose m : ℤ) * ((a + m).choose n : ℤ) =
        (∑ m ∈ range (d + 1), (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * (((a + 1) + m).choose n : ℤ)) -
        (∑ m ∈ range (d + 1), (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose n : ℤ)) := by
      -- Peel off `m = 0` from LHS, then apply Pascal's identity `(d+1).choose (m+1) = d.choose m + d.choose (m+1)`.
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.add_zero, Nat.cast_one, mul_one]
      have hterm : ∀ m ∈ range (d + 1),
          (-1 : ℤ) ^ (d + 1 - (m + 1)) * ((d + 1).choose (m + 1) : ℤ) * ((a + (m + 1)).choose n : ℤ) =
          (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * (((a + 1) + m).choose n : ℤ) +
          (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose n : ℤ) := by
        intro m _
        rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
        have hadd : a + (m + 1) = (a + 1) + m := by omega
        rw [hadd]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      -- Now match the second sum plus the `m = 0` term with `-(∑ m ∈ range (d+1), (-1)^(d-m) C(d,m) C(a+m,n))`.
      have hsec :
          (∑ m ∈ range (d + 1), (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose n : ℤ)) +
            (-1 : ℤ) ^ (d + 1) * (a.choose n : ℤ) =
          -(∑ m ∈ range (d + 1), (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose n : ℤ)) := by
        rw [Finset.sum_range_succ (fun m => (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose n : ℤ)) d]
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d), Nat.cast_zero, mul_zero, zero_mul, add_zero]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.add_zero, Nat.cast_one, mul_one, neg_add]
        rw [← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl (fun m hm => ?_)
          have hmd : m < d := Finset.mem_range.mp hm
          have hsub : d - m = (d - (m + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · rw [pow_succ]; ring
      linear_combination hsec
    rw [hsplit, ih (a + 1) hdn, ih a hdn]
    have hnd : n - d = (n - (d + 1)) + 1 := by omega
    rw [hnd, Nat.choose_succ_succ]
    push_cast
    ring

/-- Lemma 1 (Dual Binomial Identity for $B(n)$):
$B(n) = \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} \binom{n+k}{k}^2$. -/
theorem aperyB_dual (n : ℕ) :
    (aperyB n : ℤ) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 := by
  -- Expand one factor of `(n + k).choose k` via Chu–Vandermonde:
  -- `(n + k).choose k = ∑ j ∈ range (k + 1), n.choose j * k.choose j`.
  have hvand : ∀ k : ℕ, (n + k).choose k = ∑ j ∈ range (k + 1), n.choose j * k.choose j := by
    intro k
    rw [Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * k.choose j) k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.choose_symm hjk]
  have hrhs_expand :
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ) * (n.choose j : ℤ) * ((n + k).choose k : ℤ) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h1 : ((n + k).choose k : ℤ) ^ 2 =
        ((n + k).choose k : ℤ) * ∑ j ∈ range (k + 1), (n.choose j : ℤ) * (k.choose j : ℤ) := by
      rw [sq]
      congr 1
      rw [hvand k]
      push_cast
      rfl
    rw [h1, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hrhs_expand]
  -- Swap the order of summation: `0 ≤ j ≤ k ≤ n`.
  have hswap :
      (∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ) * (n.choose j : ℤ) * ((n + k).choose k : ℤ)) =
      ∑ j ∈ range (n + 1), ∑ m ∈ range (n - j + 1),
        (-1 : ℤ) ^ (n - (j + m)) * (n.choose (j + m) : ℤ) * ((j + m).choose j : ℤ) *
          (n.choose j : ℤ) * ((n + (j + m)).choose (j + m) : ℤ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun s => ⟨s.2, s.1 - s.2⟩)
      (fun t => ⟨t.1 + t.2, t.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢
      omega
    · rintro ⟨j, m⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢
      omega
    · rintro ⟨k, j⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨j, m⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_range] at ht
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · rintro ⟨k, j⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      dsimp
      rw [Nat.add_sub_of_le (by omega : j ≤ k)]
  rw [hswap]
  unfold aperyB
  push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hinner :
      ∑ m ∈ range (n - j + 1),
        (-1 : ℤ) ^ (n - (j + m)) * (n.choose (j + m) : ℤ) * ((j + m).choose j : ℤ) *
          (n.choose j : ℤ) * ((n + (j + m)).choose (j + m) : ℤ) =
      (n.choose j : ℤ) ^ 2 *
        ∑ m ∈ range (n - j + 1), (-1 : ℤ) ^ ((n - j) - m) * ((n - j).choose m : ℤ) * ((n + j + m).choose n : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmnj : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmul_choose : n.choose (j + m) * (j + m).choose j = n.choose j * (n - j).choose m := by
      have h1 := Nat.choose_mul (n := n) (by omega : j ≤ j + m)
      have h2 : j + m - j = m := by omega
      rw [h2] at h1
      exact h1
    have hmul_z : (n.choose (j + m) : ℤ) * ((j + m).choose j : ℤ) =
        (n.choose j : ℤ) * ((n - j).choose m : ℤ) := by exact_mod_cast hmul_choose
    have hsymm_choose : (n + (j + m)).choose (j + m) = (n + j + m).choose n := by
      rw [show n + (j + m) = n + j + m by omega]
      have h := Nat.choose_symm (by omega : n ≤ n + j + m)
      simpa [show n + j + m - n = j + m by omega] using h
    have hsub : n - (j + m) = (n - j) - m := by omega
    rw [hsub, hsymm_choose]
    linear_combination ((-1 : ℤ) ^ ((n - j) - m) * (n.choose j : ℤ) * ((n + j + m).choose n : ℤ)) * hmul_z
  rw [hinner, forward_diff_choose (n - j) (n + j) n (by omega)]
  have hsub2 : n - (n - j) = j := by omega
  rw [hsub2]

end Lemma1DualB

section Theorem1Master

lemma prod_one_sub_mul_one_add_eq {R : Type*} [CommRing R] (f : ℕ → R) (t : R) (k : ℕ) :
    (∏ j ∈ Ico 1 k, (1 - t * f j)) * (∏ j ∈ Ico 1 k, (1 + t * f j)) =
      ∏ j ∈ Ico 1 k, (1 - t ^ 2 * (f j) ^ 2) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun _ _ => by ring)

/-- Helper: `5 ≤ p` and `p.Prime` implies `p = 5 ∨ 7 ≤ p`. -/
lemma prime_ge_five_cases {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p = 5 ∨ 7 ≤ p := by
  by_cases h6 : p = 6
  · subst h6; exact absurd hp (by decide)
  · omega

lemma inv5_eq_of_mul {p k v : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p)
    (h : (k : ZMod (p ^ 5)) * (v : ZMod (p ^ 5)) = 1) : inv5 p k = (v : ZMod (p ^ 5)) :=
  (isUnit_natCast_zmod_pow hp hk1 hkp).mul_left_cancel ((mul_inv5 hp hk1 hkp).trans h.symm)

/-- Exact evaluation $W = 5^2 H_2 \equiv 1750 \pmod{5^5}$ for $p = 5$. -/
lemma Wparam_five : Wparam 5 = 1750 := by
  have h5 : Nat.Prime 5 := by decide
  have hi1 : inv5 5 1 = 1 := inv5_eq_of_mul h5 (by omega) (by omega) (by decide)
  have hi2 : inv5 5 2 = 1563 := inv5_eq_of_mul h5 (by omega) (by omega) (by decide)
  have hi3 : inv5 5 3 = 1042 := inv5_eq_of_mul h5 (by omega) (by omega) (by decide)
  have hi4 : inv5 5 4 = 2344 := inv5_eq_of_mul h5 (by omega) (by omega) (by decide)
  have hIco : Ico 1 5 = {1, 2, 3, 4} := by decide
  unfold Wparam Hsum hPow
  rw [hIco]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    hi1, hi2, hi3, hi4]
  decide

/-- Theorem 1(a): For every prime $p \ge 5$, $A(p - 1) = 1 + W$ in `ZMod (p ^ 5)`. -/
theorem aperyA_pred_mod_p5 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (aperyA (p - 1) : ZMod (p ^ 5)) = 1 + Wparam p := by
  rcases prime_ge_five_cases hp hp5 with rfl | hp7
  · rw [show 5 - 1 = 4 by rfl, aperyA_4, Wparam_five]
    decide
  · -- Split off `k = 0` from `aperyA (p - 1)`.
    have hsplit : (aperyA (p - 1) : ZMod (p ^ 5)) =
        1 + ∑ k ∈ Ico 1 p,
          (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 := by
      unfold aperyA
      have hsub : p - 1 + 1 = p := by omega
      rw [hsub]
      have hrange : range p = insert 0 (Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    rw [hsplit]
    congr 1
    -- Expand each term `1 ≤ k < p` in `ZMod (p ^ 5)`.
    have hterm : ∀ k ∈ Ico 1 p,
        (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 -
        2 * (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 -
        2 * (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 k * (inv5 p k) ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      rw [choose_pred_prime_zmod hp hkp, choose_pred_add_prime_zmod hp hk1 hkp,
        Finset.prod_Ico_succ_top hk1]
      have hsign_sq : ((-1 : ZMod (p ^ 5)) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hprod_comb :
          (((-1 : ZMod (p ^ 5)) ^ k *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (1 - (p : ZMod (p ^ 5)) * inv5 p k))) ^ 2) *
            (((p : ZMod (p ^ 5)) * inv5 p k *
              ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2) =
          (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 * (1 - (p : ZMod (p ^ 5)) * inv5 p k) ^ 2 *
            (∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2)) ^ 2 := by
        rw [← prod_one_sub_mul_one_add_eq (inv5 p) (p : ZMod (p ^ 5)) k]
        calc ((-1 : ZMod (p ^ 5)) ^ k *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (1 - (p : ZMod (p ^ 5)) * inv5 p k))) ^ 2 *
              ((p : ZMod (p ^ 5)) * inv5 p k *
                ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2
            = ((-1 : ZMod (p ^ 5)) ^ k) ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 *
              (1 - (p : ZMod (p ^ 5)) * inv5 p k) ^ 2 *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j))) ^ 2 := by ring
          _ = _ := by rw [hsign_sq, one_mul]
      rw [hprod_comb]
      rcases prod_one_sub_sq_mod_pow4 (inv5 p) (p : ZMod (p ^ 5)) k with ⟨q, hq⟩
      have hP : ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2) =
          1 - (p : ZMod (p ^ 5)) ^ 2 * Hpref p 2 k + (p : ZMod (p ^ 5)) ^ 4 * q := by
        unfold Hpref
        linear_combination hq
      rw [hP]
      have hp5_zero : (p : ZMod (p ^ 5)) ^ 5 = 0 := zmod_pow_eq_zero p 5
      linear_combination
        (inv5 p k) ^ 2 * (1 - (p : ZMod (p ^ 5)) * inv5 p k) ^ 2 *
          ((p : ZMod (p ^ 5)) * (Hpref p 2 k) ^ 2 +
            2 * (p : ZMod (p ^ 5)) * q - 2 * (p : ZMod (p ^ 5)) ^ 3 * Hpref p 2 k * q +
            (p : ZMod (p ^ 5)) ^ 5 * q ^ 2) * hp5_zero +
        (inv5 p k) ^ 2 * (-2 * (inv5 p k) * (-2 * Hpref p 2 k) +
          (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 * (-2 * Hpref p 2 k)) * hp5_zero
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum_eq :
        (p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ Ico 1 p, (inv5 p k) ^ 2) -
        2 * (p : ZMod (p ^ 5)) ^ 3 * (∑ k ∈ Ico 1 p, (inv5 p k) ^ 3) +
        (p : ZMod (p ^ 5)) ^ 4 * (∑ k ∈ Ico 1 p, (inv5 p k) ^ 4) -
        2 * (p : ZMod (p ^ 5)) ^ 4 * (∑ k ∈ Ico 1 p, Hpref p 2 k * (inv5 p k) ^ 2) =
        Wparam p - 2 * (p : ZMod (p ^ 5)) ^ 3 * Hsum p 3 +
          (p : ZMod (p ^ 5)) ^ 4 * Hsum p 4 - 2 * (p : ZMod (p ^ 5)) ^ 4 * S22 p := by
      unfold Wparam Hsum S22 hPow; ring
    have hmul_sum :
        (∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 2 * (inv5 p x) ^ 2) -
        (∑ x ∈ Ico 1 p, 2 * (p : ZMod (p ^ 5)) ^ 3 * (inv5 p x) ^ 3) +
        (∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * (inv5 p x) ^ 4) -
        (∑ x ∈ Ico 1 p, 2 * (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 x * (inv5 p x) ^ 2) =
        Wparam p - 2 * (p : ZMod (p ^ 5)) ^ 3 * Hsum p 3 +
          (p : ZMod (p ^ 5)) ^ 4 * Hsum p 4 - 2 * (p : ZMod (p ^ 5)) ^ 4 * S22 p := by
      have h1 : ∑ x ∈ Ico 1 p, 2 * (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 x * (inv5 p x) ^ 2 =
          2 * (p : ZMod (p ^ 5)) ^ 4 * ∑ x ∈ Ico 1 p, Hpref p 2 x * (inv5 p x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [← Finset.mul_sum, h1]
      exact hsum_eq
    rw [hmul_sum]
    have hz3 : (p : ZMod (p ^ 5)) ^ 3 * Hsum p 3 = 0 :=
      mul_eq_zero_of_pow_dvd (a := 3) (b := 2) (by omega) (pow_dvd_H3 hp hp7)
    have hz4 : (p : ZMod (p ^ 5)) ^ 4 * Hsum p 4 = 0 :=
      mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_H4 hp hp7)
    have hz22 : (p : ZMod (p ^ 5)) ^ 4 * S22 p = 0 :=
      mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_S22 hp hp7)
    linear_combination -2 * hz3 + hz4 - 2 * hz22

/-- Theorem 1(b): For every prime $p \ge 5$, $A(p) = 5 - 7W$ in `ZMod (p ^ 5)`. -/
theorem aperyA_mod_p5 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (aperyA p : ZMod (p ^ 5)) = 5 - 7 * Wparam p := by
  rcases prime_ge_five_cases hp hp5 with rfl | hp7
  · rw [aperyA_5, Wparam_five]
    decide
  · -- Split off `k = 0` and `k = p` from `aperyA p`.
    have hsplit : (aperyA p : ZMod (p ^ 5)) =
        1 + (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) ^ 2 +
        ∑ k ∈ Ico 1 p, ((p.choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 := by
      unfold aperyA
      rw [Finset.sum_range_succ]
      have hrange : range p = insert 0 (Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp [show p + p = 2 * p by ring]
      ring
    rw [hsplit]
    have hcb : (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) ^ 2 = 4 - 8 * Wparam p := by
      rw [choose_two_mul_prime_mod_p5 hp hp7]
      have hW2 : (Wparam p) ^ 2 = 0 := by
        rcases pow_dvd_Wparam hp hp7 with ⟨q, hq⟩
        have hp5_zero : (p : ZMod (p ^ 5)) ^ 5 = 0 := zmod_pow_eq_zero p 5
        rw [hq]
        linear_combination (p : ZMod (p ^ 5)) * q ^ 2 * hp5_zero
      linear_combination 4 * hW2
    have hterm : ∀ k ∈ Ico 1 p,
        ((p.choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
        2 * (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 -
        2 * (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 k * (inv5 p k) ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      rw [choose_prime_zmod hp hk1 hkp, choose_add_prime_zmod hp hkp, Finset.prod_Ico_succ_top hk1]
      have hsign_sq : ((-1 : ZMod (p ^ 5)) ^ (k - 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hprod_comb :
          (((-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
              ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2) *
            (((∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) *
                (1 + (p : ZMod (p ^ 5)) * inv5 p k)) ^ 2) =
          (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 * (1 + (p : ZMod (p ^ 5)) * inv5 p k) ^ 2 *
            (∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2)) ^ 2 := by
        rw [← prod_one_sub_mul_one_add_eq (inv5 p) (p : ZMod (p ^ 5)) k]
        calc ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
                ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2 *
              ((∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) *
                (1 + (p : ZMod (p ^ 5)) * inv5 p k)) ^ 2
            = ((-1 : ZMod (p ^ 5)) ^ (k - 1)) ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 *
              (1 + (p : ZMod (p ^ 5)) * inv5 p k) ^ 2 *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j))) ^ 2 := by ring
          _ = _ := by rw [hsign_sq, one_mul]
      rw [hprod_comb]
      rcases prod_one_sub_sq_mod_pow4 (inv5 p) (p : ZMod (p ^ 5)) k with ⟨q, hq⟩
      have hP : ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2) =
          1 - (p : ZMod (p ^ 5)) ^ 2 * Hpref p 2 k + (p : ZMod (p ^ 5)) ^ 4 * q := by
        unfold Hpref; linear_combination hq
      rw [hP]
      have hp5_zero : (p : ZMod (p ^ 5)) ^ 5 = 0 := zmod_pow_eq_zero p 5
      linear_combination
        (inv5 p k) ^ 2 * (1 + (p : ZMod (p ^ 5)) * inv5 p k) ^ 2 *
          ((p : ZMod (p ^ 5)) * (Hpref p 2 k) ^ 2 +
            2 * (p : ZMod (p ^ 5)) * q - 2 * (p : ZMod (p ^ 5)) ^ 3 * Hpref p 2 k * q +
            (p : ZMod (p ^ 5)) ^ 5 * q ^ 2) * hp5_zero +
        (inv5 p k) ^ 2 * (2 * (inv5 p k) * (-2 * Hpref p 2 k) +
          (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 * (-2 * Hpref p 2 k)) * hp5_zero
    have hmid :
        ∑ k ∈ Ico 1 p, ((p.choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 =
        Wparam p := by
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ x ∈ Ico 1 p, 2 * (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 x * (inv5 p x) ^ 2 =
          2 * (p : ZMod (p ^ 5)) ^ 4 * S22 p := by
        unfold S22; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [← Finset.mul_sum, h1]
      have heq :
          (p : ZMod (p ^ 5)) ^ 2 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 2) +
          2 * (p : ZMod (p ^ 5)) ^ 3 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 3) +
          (p : ZMod (p ^ 5)) ^ 4 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 4) -
          2 * (p : ZMod (p ^ 5)) ^ 4 * S22 p =
          Wparam p + 2 * (p : ZMod (p ^ 5)) ^ 3 * Hsum p 3 +
            (p : ZMod (p ^ 5)) ^ 4 * Hsum p 4 - 2 * (p : ZMod (p ^ 5)) ^ 4 * S22 p := by
        unfold Wparam Hsum hPow; ring
      rw [heq]
      have hz3 := mul_eq_zero_of_pow_dvd (a := 3) (b := 2) (by omega) (pow_dvd_H3 hp hp7)
      have hz4 := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_H4 hp hp7)
      have hz22 := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_S22 hp hp7)
      linear_combination 2 * hz3 + hz4 - 2 * hz22
    rw [hcb, hmid]
    ring

/-- Theorem 1(c): For every prime $p \ge 5$, $2 B(p) = 6 - 5W$ in `ZMod (p ^ 5)`. -/
theorem two_mul_aperyB_mod_p5 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    2 * (aperyB p : ZMod (p ^ 5)) = 6 - 5 * Wparam p := by
  rcases prime_ge_five_cases hp hp5 with rfl | hp7
  · rw [aperyB_5, Wparam_five]
    decide
  · have hsplit : (aperyB p : ZMod (p ^ 5)) =
        1 + (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) +
        ∑ k ∈ Ico 1 p, ((p.choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) := by
      unfold aperyB
      rw [Finset.sum_range_succ]
      have hrange : range p = insert 0 (Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp [show p + p = 2 * p by ring]
      ring
    have hterm : ∀ k ∈ Ico 1 p,
        ((p.choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 -
        (p : ZMod (p ^ 5)) ^ 3 * Hpref p 1 k * (inv5 p k) ^ 2 +
        (p : ZMod (p ^ 5)) ^ 4 * E2pref p k * (inv5 p k) ^ 2 -
        (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 k * (inv5 p k) ^ 2 -
        (p : ZMod (p ^ 5)) ^ 4 * Hpref p 1 k * (inv5 p k) ^ 3 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      rw [choose_prime_zmod hp hk1 hkp, choose_add_prime_zmod hp hkp, Finset.prod_Ico_succ_top hk1]
      have hsign_sq : ((-1 : ZMod (p ^ 5)) ^ (k - 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hprod_comb :
          (((-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
              ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2) *
            ((∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) *
              (1 + (p : ZMod (p ^ 5)) * inv5 p k)) =
          (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 * (1 + (p : ZMod (p ^ 5)) * inv5 p k) *
            (∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
            (∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2)) := by
        rw [← prod_one_sub_mul_one_add_eq (inv5 p) (p : ZMod (p ^ 5)) k]
        calc ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
                ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2 *
              ((∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) *
                (1 + (p : ZMod (p ^ 5)) * inv5 p k))
            = ((-1 : ZMod (p ^ 5)) ^ (k - 1)) ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 *
              (1 + (p : ZMod (p ^ 5)) * inv5 p k) *
              (∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j))) := by ring
          _ = _ := by rw [hsign_sq, one_mul]
      rw [hprod_comb]
      have hneg_prod : ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) =
          ∏ j ∈ Ico 1 k, (1 + (-(p : ZMod (p ^ 5))) * inv5 p j) :=
        Finset.prod_congr rfl (fun _ _ => by ring)
      rw [hneg_prod]
      rcases prod_one_add_mul_mod_cube (inv5 p) (-(p : ZMod (p ^ 5))) k with ⟨q1, hq1⟩
      rcases prod_one_sub_sq_mod_pow4 (inv5 p) (p : ZMod (p ^ 5)) k with ⟨q2, hq2⟩
      have hP1 : ∏ j ∈ Ico 1 k, (1 + (-(p : ZMod (p ^ 5))) * inv5 p j) =
          1 - (p : ZMod (p ^ 5)) * Hpref p 1 k + (p : ZMod (p ^ 5)) ^ 2 * E2pref p k -
            (p : ZMod (p ^ 5)) ^ 3 * q1 := by
        unfold Hpref E2pref
        rw [← e1_eq_hPow_one]
        linear_combination hq1
      have hP2 : ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2) =
          1 - (p : ZMod (p ^ 5)) ^ 2 * Hpref p 2 k + (p : ZMod (p ^ 5)) ^ 4 * q2 := by
        unfold Hpref; linear_combination hq2
      rw [hP1, hP2]
      have hp5_zero : (p : ZMod (p ^ 5)) ^ 5 = 0 := zmod_pow_eq_zero p 5
      linear_combination
        (inv5 p k) ^ 2 * (
          (inv5 p k) * (E2pref p k - Hpref p 2 k) - q1 + Hpref p 1 k * Hpref p 2 k +
          (p : ZMod (p ^ 5)) * (-(inv5 p k) * q1 + (inv5 p k) * Hpref p 1 k * Hpref p 2 k -
            E2pref p k * Hpref p 2 k + q2) +
          (p : ZMod (p ^ 5)) ^ 2 * (-(inv5 p k) * E2pref p k * Hpref p 2 k +
            (inv5 p k) * q2 + q1 * Hpref p 2 k - Hpref p 1 k * q2) +
          (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p k) * q1 * Hpref p 2 k -
            (inv5 p k) * Hpref p 1 k * q2 + E2pref p k * q2) +
          (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p k) * E2pref p k * q2 - q1 * q2) -
          (p : ZMod (p ^ 5)) ^ 5 * (inv5 p k) * q1 * q2
        ) * hp5_zero
    have hmid :
        ∑ k ∈ Ico 1 p, ((p.choose k : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) =
        Wparam p - (p : ZMod (p ^ 5)) ^ 3 * S21 p := by
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 3 * Hpref p 1 x * (inv5 p x) ^ 2 =
          (p : ZMod (p ^ 5)) ^ 3 * S21 p := by
        unfold S21; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hB : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * E2pref p x * (inv5 p x) ^ 2 =
          (p : ZMod (p ^ 5)) ^ 4 * ∑ x ∈ Ico 1 p, E2pref p x * (inv5 p x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hC : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 x * (inv5 p x) ^ 2 =
          (p : ZMod (p ^ 5)) ^ 4 * S22 p := by
        unfold S22; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hD : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * Hpref p 1 x * (inv5 p x) ^ 3 =
          (p : ZMod (p ^ 5)) ^ 4 * S31 p := by
        unfold S31; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [← Finset.mul_sum, hA, hB, hC, hD]
      have heq :
          (p : ZMod (p ^ 5)) ^ 2 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 2) +
          (p : ZMod (p ^ 5)) ^ 3 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 3) -
          (p : ZMod (p ^ 5)) ^ 3 * S21 p +
          (p : ZMod (p ^ 5)) ^ 4 * (∑ x ∈ Ico 1 p, E2pref p x * (inv5 p x) ^ 2) -
          (p : ZMod (p ^ 5)) ^ 4 * S22 p -
          (p : ZMod (p ^ 5)) ^ 4 * S31 p =
          Wparam p - (p : ZMod (p ^ 5)) ^ 3 * S21 p +
          (p : ZMod (p ^ 5)) ^ 3 * Hsum p 3 +
          (p : ZMod (p ^ 5)) ^ 4 * (∑ x ∈ Ico 1 p, E2pref p x * (inv5 p x) ^ 2) -
          (p : ZMod (p ^ 5)) ^ 4 * S22 p - (p : ZMod (p ^ 5)) ^ 4 * S31 p := by
        unfold Wparam Hsum hPow; ring
      rw [heq]
      have hz3 := mul_eq_zero_of_pow_dvd (a := 3) (b := 2) (by omega) (pow_dvd_H3 hp hp7)
      have hzE := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_sum_e2_div_sq hp hp7)
      have hz22 := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_S22 hp hp7)
      have hz31 := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_S31 hp hp7)
      linear_combination hz3 + hzE - hz22 - hz31
    rw [hsplit, choose_two_mul_prime_mod_p5 hp hp7, hmid]
    have hS21 := two_mul_p3_S21_eq_three_W hp hp7
    linear_combination -hS21

/-- Theorem 1(d): For every prime $p \ge 5$, $2 B(p - 1) = 2 + 5W$ in `ZMod (p ^ 5)`. -/
theorem two_mul_aperyB_pred_mod_p5 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    2 * (aperyB (p - 1) : ZMod (p ^ 5)) = 2 + 5 * Wparam p := by
  rcases prime_ge_five_cases hp hp5 with rfl | hp7
  · rw [show 5 - 1 = 4 by rfl, aperyB_4, Wparam_five]
    decide
  · have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hpm1_even : Even (p - 1) := by
      rcases hp_odd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hdual_z : (aperyB (p - 1) : ZMod (p ^ 5)) =
        1 + ∑ k ∈ Ico 1 p,
          (-1 : ZMod (p ^ 5)) ^ k * (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) *
            (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 := by
      have hd := congrArg (Int.cast (R := ZMod (p ^ 5))) (aperyB_dual (p - 1))
      push_cast at hd
      rw [hd]
      have hsub : p - 1 + 1 = p := by omega
      rw [hsub]
      have hrange : range p = insert 0 (Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hsign0 : (-1 : ZMod (p ^ 5)) ^ (p - 1) = 1 := hpm1_even.neg_one_pow
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.add_zero, Nat.cast_one, mul_one, one_pow, hsign0]
      congr 1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkp : k ≤ p - 1 := by have := (Finset.mem_Ico.mp hk).2; omega
      have hsign : (-1 : ZMod (p ^ 5)) ^ (p - 1 - k) = (-1 : ZMod (p ^ 5)) ^ k := by
        have h1 : (-1 : ZMod (p ^ 5)) ^ (p - 1 - k) * (-1 : ZMod (p ^ 5)) ^ k = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hkp, hsign0]
        have h2 : (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ k = 1 := by
          rw [← mul_pow]; simp
        linear_combination (-1 : ZMod (p ^ 5)) ^ k * h1 - (-1 : ZMod (p ^ 5)) ^ (p - 1 - k) * h2
      rw [hsign]
    have hterm : ∀ k ∈ Ico 1 p,
        (-1 : ZMod (p ^ 5)) ^ k * (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) *
          (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
        (p : ZMod (p ^ 5)) ^ 3 * Hpref p 1 k * (inv5 p k) ^ 2 -
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
        (p : ZMod (p ^ 5)) ^ 4 * E2pref p k * (inv5 p k) ^ 2 -
        (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 k * (inv5 p k) ^ 2 -
        (p : ZMod (p ^ 5)) ^ 4 * Hpref p 1 k * (inv5 p k) ^ 3 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      rw [choose_pred_prime_zmod hp hkp, choose_pred_add_prime_zmod hp hk1 hkp,
        Finset.prod_Ico_succ_top hk1]
      have hsign_sq : (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ k = 1 := by
        rw [← mul_pow]; simp
      have hprod_comb :
          (-1 : ZMod (p ^ 5)) ^ k *
            ((-1 : ZMod (p ^ 5)) ^ k *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (1 - (p : ZMod (p ^ 5)) * inv5 p k))) *
            (((p : ZMod (p ^ 5)) * inv5 p k *
              ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2) =
          (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 * (1 - (p : ZMod (p ^ 5)) * inv5 p k) *
            (∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) *
            (∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2)) := by
        rw [← prod_one_sub_mul_one_add_eq (inv5 p) (p : ZMod (p ^ 5)) k]
        calc (-1 : ZMod (p ^ 5)) ^ k *
              ((-1 : ZMod (p ^ 5)) ^ k *
                ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                  (1 - (p : ZMod (p ^ 5)) * inv5 p k))) *
              ((p : ZMod (p ^ 5)) * inv5 p k *
                ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) ^ 2
            = ((-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ k) *
              (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 * (1 - (p : ZMod (p ^ 5)) * inv5 p k) *
              (∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) *
              ((∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
                (∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j))) := by ring
          _ = _ := by rw [hsign_sq, one_mul]
      rw [hprod_comb]
      rcases prod_one_add_mul_mod_cube (inv5 p) (p : ZMod (p ^ 5)) k with ⟨q1, hq1⟩
      rcases prod_one_sub_sq_mod_pow4 (inv5 p) (p : ZMod (p ^ 5)) k with ⟨q2, hq2⟩
      have hP1 : ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j) =
          1 + (p : ZMod (p ^ 5)) * Hpref p 1 k + (p : ZMod (p ^ 5)) ^ 2 * E2pref p k +
            (p : ZMod (p ^ 5)) ^ 3 * q1 := by
        unfold Hpref E2pref
        rw [← e1_eq_hPow_one]
        linear_combination hq1
      have hP2 : ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p j) ^ 2) =
          1 - (p : ZMod (p ^ 5)) ^ 2 * Hpref p 2 k + (p : ZMod (p ^ 5)) ^ 4 * q2 := by
        unfold Hpref; linear_combination hq2
      rw [hP1, hP2]
      have hp5_zero : (p : ZMod (p ^ 5)) ^ 5 = 0 := zmod_pow_eq_zero p 5
      linear_combination
        (inv5 p k) ^ 2 * (
          -(inv5 p k) * (E2pref p k - Hpref p 2 k) + q1 - Hpref p 1 k * Hpref p 2 k +
          (p : ZMod (p ^ 5)) * (-(inv5 p k) * q1 + (inv5 p k) * Hpref p 1 k * Hpref p 2 k -
            E2pref p k * Hpref p 2 k + q2) +
          (p : ZMod (p ^ 5)) ^ 2 * ((inv5 p k) * E2pref p k * Hpref p 2 k -
            (inv5 p k) * q2 - q1 * Hpref p 2 k + Hpref p 1 k * q2) +
          (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p k) * q1 * Hpref p 2 k -
            (inv5 p k) * Hpref p 1 k * q2 + E2pref p k * q2) +
          (p : ZMod (p ^ 5)) ^ 4 * (-(inv5 p k) * E2pref p k * q2 + q1 * q2) -
          (p : ZMod (p ^ 5)) ^ 5 * (inv5 p k) * q1 * q2
        ) * hp5_zero
    have hmid :
        ∑ k ∈ Ico 1 p, (-1 : ZMod (p ^ 5)) ^ k * (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) *
          (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) ^ 2 =
        Wparam p + (p : ZMod (p ^ 5)) ^ 3 * S21 p := by
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 3 * Hpref p 1 x * (inv5 p x) ^ 2 =
          (p : ZMod (p ^ 5)) ^ 3 * S21 p := by
        unfold S21; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hB : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * E2pref p x * (inv5 p x) ^ 2 =
          (p : ZMod (p ^ 5)) ^ 4 * ∑ x ∈ Ico 1 p, E2pref p x * (inv5 p x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hC : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * Hpref p 2 x * (inv5 p x) ^ 2 =
          (p : ZMod (p ^ 5)) ^ 4 * S22 p := by
        unfold S22; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hD : ∑ x ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * Hpref p 1 x * (inv5 p x) ^ 3 =
          (p : ZMod (p ^ 5)) ^ 4 * S31 p := by
        unfold S31; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [← Finset.mul_sum, hA, hB, hC, hD]
      have heq :
          (p : ZMod (p ^ 5)) ^ 2 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 2) +
          (p : ZMod (p ^ 5)) ^ 3 * S21 p -
          (p : ZMod (p ^ 5)) ^ 3 * (∑ x ∈ Ico 1 p, (inv5 p x) ^ 3) +
          (p : ZMod (p ^ 5)) ^ 4 * (∑ x ∈ Ico 1 p, E2pref p x * (inv5 p x) ^ 2) -
          (p : ZMod (p ^ 5)) ^ 4 * S22 p -
          (p : ZMod (p ^ 5)) ^ 4 * S31 p =
          Wparam p + (p : ZMod (p ^ 5)) ^ 3 * S21 p -
          (p : ZMod (p ^ 5)) ^ 3 * Hsum p 3 +
          (p : ZMod (p ^ 5)) ^ 4 * (∑ x ∈ Ico 1 p, E2pref p x * (inv5 p x) ^ 2) -
          (p : ZMod (p ^ 5)) ^ 4 * S22 p - (p : ZMod (p ^ 5)) ^ 4 * S31 p := by
        unfold Wparam Hsum hPow; ring
      rw [heq]
      have hz3 := mul_eq_zero_of_pow_dvd (a := 3) (b := 2) (by omega) (pow_dvd_H3 hp hp7)
      have hzE := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_sum_e2_div_sq hp hp7)
      have hz22 := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_S22 hp hp7)
      have hz31 := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) (pow_dvd_S31 hp hp7)
      linear_combination -hz3 + hzE - hz22 - hz31
    rw [hdual_z, hmid]
    have hS21 := two_mul_p3_S21_eq_three_W hp hp7
    linear_combination hS21

end Theorem1Master

section Corollary2BalaTable

lemma Wparam_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Wparam p) ^ 2 = 0 := by
  rcases prime_ge_five_cases hp hp5 with rfl | hp7
  · rw [Wparam_five]
    decide
  · rcases pow_dvd_Wparam hp hp7 with ⟨q, hq⟩
    have hp5_zero : (p : ZMod (p ^ 5)) ^ 5 = 0 := zmod_pow_eq_zero p 5
    rw [hq]
    linear_combination (p : ZMod (p ^ 5)) * q ^ 2 * hp5_zero

lemma add_mul_pow_of_sq_zero {R : Type*} [CommRing R] {c a w : R} (hw : w ^ 2 = 0) (e : ℕ) :
    (c + a * w) ^ e = c ^ e + (e : R) * c ^ (e - 1) * a * w := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ih]
    cases e with
    | zero => simp
    | succ e' =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      have hmul : (c ^ (e' + 1) + ((e' : R) + 1) * c ^ e' * a * w) * (c + a * w) =
          c ^ (e' + 2) + ((e' : R) + 2) * c ^ (e' + 1) * a * w +
            ((e' : R) + 1) * c ^ e' * a ^ 2 * w ^ 2 := by ring
      rw [hmul, hw, mul_zero, add_zero]
      ring

lemma prime_ge_three_cases {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : p = 3 ∨ 5 ≤ p := by
  by_cases h4 : p = 4
  · subst h4; exact absurd hp (by decide)
  · omega

lemma two_isUnit_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (2 : ZMod (p ^ 5)) := by
  simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)

/-- Helper: `B(n)` is odd for every `n`, since `B(n) ≡ ∑_{k=0}^n (-1)^{n-k} C(n,k) C(n+k,n) = 1 (mod 2)`. -/
theorem aperyB_odd (n : ℕ) : Odd (aperyB n) := by
  have h1 := forward_diff_choose n n n (le_refl n)
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at h1
  have hmod2 : (aperyB n : ℤ) % 2 = 1 := by
    have hdiff : 2 ∣ ((aperyB n : ℤ) - 1) := by
      rw [← h1]
      unfold aperyB
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun k hk => ?_)
      have hsymm : (n + k).choose n = (n + k).choose k := by
        have := Nat.choose_symm (by omega : n ≤ n + k)
        simpa [show n + k - n = k by omega] using this.symm
      rw [hsymm]
      have hpar : 2 ∣ ((n.choose k : ℤ) ^ 2 - (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) := by
        have hsq : 2 ∣ ((n.choose k : ℤ) ^ 2 - (n.choose k : ℤ)) := by
          have : (n.choose k : ℤ) ^ 2 - (n.choose k : ℤ) = (n.choose k : ℤ) * ((n.choose k : ℤ) - 1) := by ring
          rw [this]
          rcases Int.even_or_odd (n.choose k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * ((n.choose k : ℤ) - 1), by rw [ht]; ring⟩
          · exact ⟨(n.choose k : ℤ) * t, by rw [ht]; ring⟩
        have hsign : 2 ∣ (1 - (-1 : ℤ) ^ (n - k)) := by
          rcases Nat.even_or_odd (n - k) with he | ho
          · rw [he.neg_one_pow]; simp
          · rw [ho.neg_one_pow]; norm_num
        rcases hsq with ⟨q1, hq1⟩
        rcases hsign with ⟨q2, hq2⟩
        refine ⟨q1 + (n.choose k : ℤ) * q2, ?_⟩
        linear_combination hq1 + (n.choose k : ℤ) * hq2
      rcases hpar with ⟨q, hq⟩
      exact ⟨q * ((n + k).choose k : ℤ), by linear_combination ((n + k).choose k : ℤ) * hq⟩
    omega
  rw [Nat.odd_iff]
  omega

theorem two_dvd_aperyB_add_pred (n : ℕ) : 2 ∣ (aperyB n + aperyB (n - 1)) := by
  have h1 := aperyB_odd n
  have h2 := aperyB_odd (n - 1)
  exact Even.two_dvd (h1.add_odd h2)

/-- **C1(a)** (OEIS A212334, $r = 1$; paper proof Blanco Gómez Oct 2026; Lean `tanclary` PR #8325):
$A(p) + 7 A(p - 1) \equiv 12 \pmod{p^5}$ for all primes $p \ge 5$ (and also $p = 3$). -/
theorem bala_C1a_A212334 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((aperyA p + 7 * aperyA (p - 1) : ℕ) : ZMod (p ^ 5)) = 12 := by
  rcases prime_ge_three_cases hp hp3 with rfl | hp5
  · rw [aperyA_3, show 3 - 1 = 2 by rfl, aperyA_2]
    decide
  · push_cast
    rw [aperyA_mod_p5 hp hp5, aperyA_pred_mod_p5 hp hp5]
    ring

/-- **C1(b)** (OEIS A357507, Conjecture 1 — independent unified Lean 4 proof; paper proof Blanco Gómez Oct 2026; concurrent `open-math-agents` PRs `#43057`/`#49736`):
$A(p)^5 A(p - 1)^7 \equiv 3125 \pmod{p^5}$ for all primes $p \ge 3$. -/
theorem bala_C1b_A357507 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((aperyA p ^ 5 * aperyA (p - 1) ^ 7 : ℕ) : ZMod (p ^ 5)) = 3125 := by
  rcases prime_ge_three_cases hp hp3 with rfl | hp5
  · rw [aperyA_3, show 3 - 1 = 2 by rfl, aperyA_2]
    push_cast
    decide
  · push_cast
    rw [aperyA_mod_p5 hp hp5, aperyA_pred_mod_p5 hp hp5]
    have hw : (Wparam p) ^ 2 = 0 := Wparam_sq_eq_zero hp hp5
    have h1 : (5 - 7 * Wparam p) ^ 5 = (5 : ZMod (p ^ 5)) ^ 5 + 5 * 5 ^ 4 * (-7) * Wparam p := by
      simpa [sub_eq_add_neg, neg_mul] using add_mul_pow_of_sq_zero (c := (5 : ZMod (p ^ 5))) (a := -7) hw 5
    have h2 : (1 + Wparam p) ^ 7 = 1 + 7 * Wparam p := by
      simpa [one_mul, one_pow] using add_mul_pow_of_sq_zero (c := (1 : ZMod (p ^ 5))) (a := 1) hw 7
    rw [h1, h2]
    linear_combination (-5 * 5 ^ 4 * 49) * hw

/-- **C2(a)** (OEIS A352655, Conjecture 1 — independent unified Lean 4 proof; paper proof Blanco Gómez Oct 2026; concurrent `open-math-agents` PRs `#24132`/`#41566`):
$\frac{1}{2}(B(p) + B(p - 1)) \equiv 2 \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C2a_A352655 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (((aperyB p + aperyB (p - 1)) / 2 : ℕ) : ZMod (p ^ 5)) = 2 := by
  have h2u := two_isUnit_of_prime_ge_five hp hp5
  apply h2u.mul_left_cancel
  have hmul_nat : 2 * ((aperyB p + aperyB (p - 1)) / 2) = aperyB p + aperyB (p - 1) :=
    Nat.mul_div_cancel' (two_dvd_aperyB_add_pred p)
  have hmul_z : (2 : ZMod (p ^ 5)) * (((aperyB p + aperyB (p - 1)) / 2 : ℕ) : ZMod (p ^ 5)) =
      (aperyB p : ZMod (p ^ 5)) + (aperyB (p - 1) : ZMod (p ^ 5)) := by
    simpa [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast (R := ZMod (p ^ 5))) hmul_nat
  rw [hmul_z]
  apply h2u.mul_left_cancel
  have hBp := two_mul_aperyB_mod_p5 hp hp5
  have hBm := two_mul_aperyB_pred_mod_p5 hp hp5
  linear_combination hBp + hBm

/-- **C2(b)** (OEIS A357506, Conjecture 1 — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$B(p)^3 B(p - 1) \equiv 27 \pmod{p^5}$ for all primes $p \ge 3$. -/
theorem bala_C2b_A357506 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((aperyB p ^ 3 * aperyB (p - 1) : ℕ) : ZMod (p ^ 5)) = 27 := by
  rcases prime_ge_three_cases hp hp3 with rfl | hp5
  · rw [aperyB_3, show 3 - 1 = 2 by rfl, aperyB_2]
    push_cast
    decide
  · have h2u := two_isUnit_of_prime_ge_five hp hp5
    have h16u : IsUnit ((2 : ZMod (p ^ 5)) ^ 4) := h2u.pow 4
    apply h16u.mul_left_cancel
    push_cast
    have h1 : (2 : ZMod (p ^ 5)) ^ 4 * ((aperyB p : ZMod (p ^ 5)) ^ 3 * (aperyB (p - 1) : ZMod (p ^ 5))) =
        (2 * (aperyB p : ZMod (p ^ 5))) ^ 3 * (2 * (aperyB (p - 1) : ZMod (p ^ 5))) := by ring
    rw [h1, two_mul_aperyB_mod_p5 hp hp5, two_mul_aperyB_pred_mod_p5 hp hp5]
    have hw : (Wparam p) ^ 2 = 0 := Wparam_sq_eq_zero hp hp5
    linear_combination (-1800 + 2000 * Wparam p - 625 * (Wparam p) ^ 2) * hw

/-- **C3(a)** (OEIS A357567, Conjecture 1 — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$5 A(p) - 14 B(p) \equiv -17 \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C3a_A357567 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((5 * (aperyA p : ℤ) - 14 * (aperyB p : ℤ)) : ZMod (p ^ 5)) = -17 := by
  push_cast
  have hA := aperyA_mod_p5 hp hp5
  have hB := two_mul_aperyB_mod_p5 hp hp5
  linear_combination 5 * hA - 7 * hB

/-- **C3(b)** (OEIS A357567, Conjecture 3 at $r = 1$ — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$3^{42} A(p)^{25} - 5^{25} B(p)^{42} \equiv 0 \pmod{p^5}$ for all primes $p \ge 3$. -/
theorem bala_C3b_A357567_conj3 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (uA357567 p : ZMod (p ^ 5)) = 0 := by
  rcases prime_ge_three_cases hp hp3 with rfl | hp5
  · unfold uA357567
    rw [aperyA_3, aperyB_3]
    push_cast
    decide
  · have h2u := two_isUnit_of_prime_ge_five hp hp5
    have h42u : IsUnit ((2 : ZMod (p ^ 5)) ^ 42) := h2u.pow 42
    apply h42u.mul_left_cancel
    rw [mul_zero]
    unfold uA357567
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    have hmul : (2 : ZMod (p ^ 5)) ^ 42 *
        ((3 : ZMod (p ^ 5)) ^ 42 * (aperyA p : ZMod (p ^ 5)) ^ 25 -
          (5 : ZMod (p ^ 5)) ^ 25 * (aperyB p : ZMod (p ^ 5)) ^ 42) =
        (6 : ZMod (p ^ 5)) ^ 42 * (aperyA p : ZMod (p ^ 5)) ^ 25 -
          (5 : ZMod (p ^ 5)) ^ 25 * (2 * (aperyB p : ZMod (p ^ 5))) ^ 42 := by ring
    rw [hmul, aperyA_mod_p5 hp hp5, two_mul_aperyB_mod_p5 hp hp5]
    have hw : (Wparam p) ^ 2 = 0 := Wparam_sq_eq_zero hp hp5
    have hA25 : (5 - 7 * Wparam p) ^ 25 =
        (5 : ZMod (p ^ 5)) ^ 25 + 25 * 5 ^ 24 * (-7) * Wparam p := by
      simpa [sub_eq_add_neg, neg_mul] using add_mul_pow_of_sq_zero (c := (5 : ZMod (p ^ 5))) (a := -7) hw 25
    have hB42 : (6 - 5 * Wparam p) ^ 42 =
        (6 : ZMod (p ^ 5)) ^ 42 + 42 * 6 ^ 41 * (-5) * Wparam p := by
      simpa [sub_eq_add_neg, neg_mul] using add_mul_pow_of_sq_zero (c := (6 : ZMod (p ^ 5))) (a := -5) hw 42
    rw [hA25, hB42]
    ring

/-- **C4(a)** (OEIS A357956, Conjecture 1 — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$5 A(p - 1) - 2 B(p - 1) \equiv 3 \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C4a_A357956 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((5 * (aperyA (p - 1) : ℤ) - 2 * (aperyB (p - 1) : ℤ)) : ZMod (p ^ 5)) = 3 := by
  push_cast
  have hA := aperyA_pred_mod_p5 hp hp5
  have hB := two_mul_aperyB_pred_mod_p5 hp hp5
  linear_combination 5 * hA - hB

/-- **C4(b)** (OEIS A357957, Conjecture 1 — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$A(p - 1)^5 - B(p - 1)^2 \equiv 0 \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C4b_A357957 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (((aperyA (p - 1) : ℤ) ^ 5 - (aperyB (p - 1) : ℤ) ^ 2) : ZMod (p ^ 5)) = 0 := by
  have h2u := two_isUnit_of_prime_ge_five hp hp5
  have h4u : IsUnit ((2 : ZMod (p ^ 5)) ^ 2) := h2u.pow 2
  apply h4u.mul_left_cancel
  rw [mul_zero]
  push_cast
  have hmul : (2 : ZMod (p ^ 5)) ^ 2 *
      ((aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 - (aperyB (p - 1) : ZMod (p ^ 5)) ^ 2) =
      4 * (aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 - (2 * (aperyB (p - 1) : ZMod (p ^ 5))) ^ 2 := by ring
  rw [hmul, aperyA_pred_mod_p5 hp hp5, two_mul_aperyB_pred_mod_p5 hp hp5]
  have hw : (Wparam p) ^ 2 = 0 := Wparam_sq_eq_zero hp hp5
  have hA5 : (1 + Wparam p) ^ 5 = 1 + 5 * Wparam p := by
    simpa [one_mul, one_pow] using add_mul_pow_of_sq_zero (c := (1 : ZMod (p ^ 5))) (a := 1) hw 5
  rw [hA5]
  linear_combination (-25) * hw

/-- **C5(a)** (OEIS A357958, Conjecture 1 — independent unified Lean 4 proof; paper proof Blanco Gómez Oct 2026; concurrent `open-math-agents` PRs `#24705`/`#29031`):
$5 A(p) + 14 B(p - 1) \equiv 39 \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C5a_A357958 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((5 * aperyA p + 14 * aperyB (p - 1) : ℕ) : ZMod (p ^ 5)) = 39 := by
  push_cast
  have hA := aperyA_mod_p5 hp hp5
  have hB := two_mul_aperyB_pred_mod_p5 hp hp5
  linear_combination 5 * hA + 7 * hB

/-- **C5(b)** (OEIS A357958, Conjecture 3 at $r = 1$ — independent unified Lean 4 proof; paper proof Blanco Gómez Oct 2026; concurrent `open-math-agents` PR `#29108`):
$A(p)^{25} B(p - 1)^{14} \equiv 5^{25} \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C5b_A357958_conj3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((aperyA p ^ 25 * aperyB (p - 1) ^ 14 : ℕ) : ZMod (p ^ 5)) = (5 : ZMod (p ^ 5)) ^ 25 := by
  have h2u := two_isUnit_of_prime_ge_five hp hp5
  have h14u : IsUnit ((2 : ZMod (p ^ 5)) ^ 14) := h2u.pow 14
  apply h14u.mul_left_cancel
  push_cast
  have hmul : (2 : ZMod (p ^ 5)) ^ 14 *
      ((aperyA p : ZMod (p ^ 5)) ^ 25 * (aperyB (p - 1) : ZMod (p ^ 5)) ^ 14) =
      (aperyA p : ZMod (p ^ 5)) ^ 25 * (2 * (aperyB (p - 1) : ZMod (p ^ 5))) ^ 14 := by ring
  rw [hmul, aperyA_mod_p5 hp hp5, two_mul_aperyB_pred_mod_p5 hp hp5]
  have hw : (Wparam p) ^ 2 = 0 := Wparam_sq_eq_zero hp hp5
  have hA25 : (5 - 7 * Wparam p) ^ 25 =
      (5 : ZMod (p ^ 5)) ^ 25 + 25 * 5 ^ 24 * (-7) * Wparam p := by
    simpa [sub_eq_add_neg, neg_mul] using add_mul_pow_of_sq_zero (c := (5 : ZMod (p ^ 5))) (a := -7) hw 25
  have hB14 : (2 + 5 * Wparam p) ^ 14 =
      (2 : ZMod (p ^ 5)) ^ 14 + 14 * 2 ^ 13 * 5 * Wparam p := by
    simpa using add_mul_pow_of_sq_zero (c := (2 : ZMod (p ^ 5))) (a := 5) hw 14
  rw [hA25, hB14]
  linear_combination (25 * 5 ^ 24 * (-7) * 14 * 2 ^ 13 * 5) * hw

/-- **C6(a)** (OEIS A357959, Conjecture 1 — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$5 A(p - 1) + 2 B(p) \equiv 11 \pmod{p^5}$ for all primes $p \ge 5$. -/
theorem bala_C6a_A357959 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((5 * aperyA (p - 1) + 2 * aperyB p : ℕ) : ZMod (p ^ 5)) = 11 := by
  push_cast
  have hA := aperyA_pred_mod_p5 hp hp5
  have hB := two_mul_aperyB_mod_p5 hp hp5
  linear_combination 5 * hA + hB

/-- **C6(b)** (OEIS A357960, Conjecture 1 — first Lean 4 formalization; paper proof Blanco Gómez Oct 2026):
$A(p - 1)^5 B(p)^6 \equiv 729 \pmod{p^5}$ for all primes $p \ge 3$. -/
theorem bala_C6b_A357960 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((aperyA (p - 1) ^ 5 * aperyB p ^ 6 : ℕ) : ZMod (p ^ 5)) = 729 := by
  rcases prime_ge_three_cases hp hp3 with rfl | hp5
  · rw [show 3 - 1 = 2 by rfl, aperyA_2, aperyB_3]
    push_cast
    decide
  · have h2u := two_isUnit_of_prime_ge_five hp hp5
    have h6u : IsUnit ((2 : ZMod (p ^ 5)) ^ 6) := h2u.pow 6
    apply h6u.mul_left_cancel
    push_cast
    have hmul : (2 : ZMod (p ^ 5)) ^ 6 *
        ((aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 * (aperyB p : ZMod (p ^ 5)) ^ 6) =
        (aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 * (2 * (aperyB p : ZMod (p ^ 5))) ^ 6 := by ring
    rw [hmul, aperyA_pred_mod_p5 hp hp5, two_mul_aperyB_mod_p5 hp hp5]
    have hw : (Wparam p) ^ 2 = 0 := Wparam_sq_eq_zero hp hp5
    have hA5 : (1 + Wparam p) ^ 5 = 1 + 5 * Wparam p := by
      simpa [one_mul, one_pow] using add_mul_pow_of_sq_zero (c := (1 : ZMod (p ^ 5))) (a := 1) hw 5
    have hB6 : (6 - 5 * Wparam p) ^ 6 =
        (6 : ZMod (p ^ 5)) ^ 6 + 6 * 6 ^ 5 * (-5) * Wparam p := by
      simpa [sub_eq_add_neg, neg_mul] using add_mul_pow_of_sq_zero (c := (6 : ZMod (p ^ 5))) (a := -5) hw 6
    rw [hA5, hB6]
    linear_combination (5 * 6 * 6 ^ 5 * (-5)) * hw

/-- For every prime $p \ge 5$, $B(p)$ is a unit in `ZMod (p ^ 5)` (since $B(p) \equiv 3 \pmod p$). -/
theorem isUnit_aperyB_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (aperyB p : ZMod (p ^ 5)) := by
  have hnd : ¬ p ∣ aperyB p := by
    intro hdvd
    set φ := ZMod.castHom (dvd_pow_self p (by omega : 5 ≠ 0)) (ZMod p)
    have h := congrArg φ (two_mul_aperyB_mod_p5 hp hp5)
    have hW0 : φ (Wparam p) = 0 := by
      unfold Wparam
      rw [map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega), zero_mul]
    have hB0 : (aperyB p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (aperyB p) p).mpr hdvd
    simp only [map_mul, map_sub, map_ofNat, map_natCast, hB0, hW0, mul_zero, sub_zero] at h
    have h6 : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h.symm)
    rcases prime_ge_five_cases hp hp5 with rfl | hp7
    · omega
    · have := Nat.le_of_dvd (by omega) h6; omega
  exact (ZMod.isUnit_iff_coprime (aperyB p) (p ^ 5)).mpr
    ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 5)

/-- For every prime $p \ge 5$, $B(p - 1)$ is a unit in `ZMod (p ^ 5)` (since $B(p - 1) \equiv 1 \pmod p$). -/
theorem isUnit_aperyB_pred_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsUnit (aperyB (p - 1) : ZMod (p ^ 5)) := by
  have hnd : ¬ p ∣ aperyB (p - 1) := by
    intro hdvd
    set φ := ZMod.castHom (dvd_pow_self p (by omega : 5 ≠ 0)) (ZMod p)
    have h := congrArg φ (two_mul_aperyB_pred_mod_p5 hp hp5)
    have hW0 : φ (Wparam p) = 0 := by
      unfold Wparam
      rw [map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega), zero_mul]
    have hB0 : (aperyB (p - 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (aperyB (p - 1)) p).mpr hdvd
    simp only [map_mul, map_add, map_ofNat, map_natCast, hB0, hW0, mul_zero, add_zero] at h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h.symm)
    have := Nat.le_of_dvd (by omega) h2
    omega
  exact (ZMod.isUnit_iff_coprime (aperyB (p - 1)) (p ^ 5)).mpr
    ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 5)

/-- **C1(a) quotient form** (OEIS A212334, $r = 1$; Blanco Gómez Oct 2026; `tanclary` PR #8325):
$(A(p) + 7 A(p - 1)) \cdot 12^{-1} = 1$ in `ZMod (p ^ 5)` for all primes $p \ge 5$. -/
theorem bala_C1a_A212334_quot {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((aperyA p + 7 * aperyA (p - 1) : ℕ) : ZMod (p ^ 5)) * (12 : ZMod (p ^ 5))⁻¹ = 1 := by
  rw [bala_C1a_A212334 hp (by omega)]
  have h12u : IsUnit (12 : ZMod (p ^ 5)) := by
    have h2 := isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
    have h3 := isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 3) (by omega : 3 < p)
    simpa [show (12 : ZMod (p ^ 5)) = 2 * 2 * 3 by norm_num] using (h2.mul h2).mul h3
  exact ZMod.mul_inv_of_unit (12 : ZMod (p ^ 5)) h12u

/-- **C3(b) quotient form** (OEIS A357567, Conjecture 3 in $\mathbb{Z}_{(p)}$ — first Lean 4 formalization):
$A(p)^{25} / B(p)^{42} = 5^{25} / 3^{42}$ in `ZMod (p ^ 5)` for all primes $p \ge 5$. -/
theorem bala_C3b_A357567_quot {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (aperyA p : ZMod (p ^ 5)) ^ 25 * ((aperyB p : ZMod (p ^ 5)) ^ 42)⁻¹ =
      (5 : ZMod (p ^ 5)) ^ 25 * ((3 : ZMod (p ^ 5)) ^ 42)⁻¹ := by
  have h3u : IsUnit ((3 : ZMod (p ^ 5)) ^ 42) :=
    (by simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 3) (by omega : 3 < p) :
      IsUnit (3 : ZMod (p ^ 5))).pow 42
  have hBu : IsUnit ((aperyB p : ZMod (p ^ 5)) ^ 42) := (isUnit_aperyB_zmod hp hp5).pow 42
  apply (h3u.mul hBu).mul_left_cancel
  have hBinv := ZMod.mul_inv_of_unit ((aperyB p : ZMod (p ^ 5)) ^ 42) hBu
  have h3inv := ZMod.mul_inv_of_unit ((3 : ZMod (p ^ 5)) ^ 42) h3u
  have hL : (3 : ZMod (p ^ 5)) ^ 42 * (aperyB p : ZMod (p ^ 5)) ^ 42 *
      ((aperyA p : ZMod (p ^ 5)) ^ 25 * ((aperyB p : ZMod (p ^ 5)) ^ 42)⁻¹) =
      (3 : ZMod (p ^ 5)) ^ 42 * (aperyA p : ZMod (p ^ 5)) ^ 25 := by
    calc _ = (3 : ZMod (p ^ 5)) ^ 42 * (aperyA p : ZMod (p ^ 5)) ^ 25 *
              ((aperyB p : ZMod (p ^ 5)) ^ 42 * ((aperyB p : ZMod (p ^ 5)) ^ 42)⁻¹) := by ring
      _ = (3 : ZMod (p ^ 5)) ^ 42 * (aperyA p : ZMod (p ^ 5)) ^ 25 := by rw [hBinv, mul_one]
  have hR : (3 : ZMod (p ^ 5)) ^ 42 * (aperyB p : ZMod (p ^ 5)) ^ 42 *
      ((5 : ZMod (p ^ 5)) ^ 25 * ((3 : ZMod (p ^ 5)) ^ 42)⁻¹) =
      (5 : ZMod (p ^ 5)) ^ 25 * (aperyB p : ZMod (p ^ 5)) ^ 42 := by
    calc _ = (5 : ZMod (p ^ 5)) ^ 25 * (aperyB p : ZMod (p ^ 5)) ^ 42 *
              ((3 : ZMod (p ^ 5)) ^ 42 * ((3 : ZMod (p ^ 5)) ^ 42)⁻¹) := by ring
      _ = (5 : ZMod (p ^ 5)) ^ 25 * (aperyB p : ZMod (p ^ 5)) ^ 42 := by rw [h3inv, mul_one]
  rw [hL, hR]
  have h0 := bala_C3b_A357567_conj3 hp (by omega : 3 ≤ p)
  unfold uA357567 at h0
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at h0
  exact sub_eq_zero.mp h0

/-- **C4(b) quotient form** (OEIS A357957, Conjecture 1 in $\mathbb{Z}_{(p)}$ — first Lean 4 formalization):
$A(p - 1)^5 / B(p - 1)^2 = 1$ in `ZMod (p ^ 5)` for all primes $p \ge 5$. -/
theorem bala_C4b_A357957_quot {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 * ((aperyB (p - 1) : ZMod (p ^ 5)) ^ 2)⁻¹ = 1 := by
  have hBu : IsUnit ((aperyB (p - 1) : ZMod (p ^ 5)) ^ 2) := (isUnit_aperyB_pred_zmod hp hp5).pow 2
  apply hBu.mul_left_cancel
  have hBinv := ZMod.mul_inv_of_unit ((aperyB (p - 1) : ZMod (p ^ 5)) ^ 2) hBu
  have hL : (aperyB (p - 1) : ZMod (p ^ 5)) ^ 2 *
      ((aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 * ((aperyB (p - 1) : ZMod (p ^ 5)) ^ 2)⁻¹) =
      (aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 := by
    calc _ = (aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 *
              ((aperyB (p - 1) : ZMod (p ^ 5)) ^ 2 * ((aperyB (p - 1) : ZMod (p ^ 5)) ^ 2)⁻¹) := by ring
      _ = (aperyA (p - 1) : ZMod (p ^ 5)) ^ 5 := by rw [hBinv, mul_one]
  rw [hL, mul_one]
  have h0 := bala_C4b_A357957 hp hp5
  simp only [Int.cast_natCast] at h0
  exact sub_eq_zero.mp h0

end Corollary2BalaTable

section Theorem3Disproof

/-- Lemma 5(3): If $1 \le k < 3^i$ and $3 \nmid k$, then $3^i \mid \binom{3^i}{k}$. -/
theorem three_pow_dvd_choose_of_not_dvd {i k : ℕ} (hk1 : 1 ≤ k) (hk_not : ¬ (3 ∣ k)) :
    3 ^ i ∣ (3 ^ i).choose k := by
  have habs : k * (3 ^ i).choose k = 3 ^ i * (3 ^ i - 1).choose (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h3pos : 0 < 3 ^ i := by positivity
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 ^ i ≠ 0)
    rw [hq]
    simpa [Nat.succ_sub_one] using (add_one_mul_choose_eq q m).symm
  have hcop : Nat.Coprime (3 ^ i) k :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hk_not)).pow_left i
  have hdvd : 3 ^ i ∣ k * (3 ^ i).choose k := ⟨(3 ^ i - 1).choose (k - 1), habs⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Exact integer product identity for $\binom{3N}{3m}$ vs $\binom{N}{m}$. -/
lemma prod_choose_three_mul (N m : ℕ) (hm : m ≤ N) :
    (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) * (3 * N).choose (3 * m) =
      (∏ a ∈ range m, (3 * N - 3 * a - 1) * (3 * N - 3 * a - 2)) * N.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ N := by omega
    have hstep1 : (3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N).choose (3 * (m + 1)) =
        (N - m) * (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) * (3 * N).choose (3 * m) := by
      have hc1 : (3 * m + 1) * (3 * N).choose (3 * m + 1) = (3 * N - 3 * m) * (3 * N).choose (3 * m) := by
        have := Nat.choose_succ_right_eq (3 * N) (3 * m); linarith
      have hc2 : (3 * m + 2) * (3 * N).choose (3 * m + 2) =
          (3 * N - 3 * m - 1) * (3 * N).choose (3 * m + 1) := by
        have := Nat.choose_succ_right_eq (3 * N) (3 * m + 1)
        have hsub : 3 * N - (3 * m + 1) = 3 * N - 3 * m - 1 := by omega
        rw [hsub] at this; linarith
      have hc3 : (3 * m + 3) * (3 * N).choose (3 * m + 3) =
          (3 * N - 3 * m - 2) * (3 * N).choose (3 * m + 2) := by
        have := Nat.choose_succ_right_eq (3 * N) (3 * m + 2)
        have hsub : 3 * N - (3 * m + 2) = 3 * N - 3 * m - 2 := by omega
        rw [hsub] at this; linarith
      have h3 : 3 * (m + 1) = 3 * m + 3 := by omega
      have h3N : 3 * N - 3 * m = 3 * (N - m) := by omega
      rw [h3]
      have hcomb :
          3 * ((3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N).choose (3 * m + 3)) =
          3 * ((N - m) * (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) * (3 * N).choose (3 * m)) := by
        calc 3 * ((3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N).choose (3 * m + 3))
            = (3 * m + 1) * (3 * m + 2) * ((3 * m + 3) * (3 * N).choose (3 * m + 3)) := by ring
          _ = (3 * m + 1) * (3 * N - 3 * m - 2) * ((3 * m + 2) * (3 * N).choose (3 * m + 2)) := by
              rw [hc3]; ring
          _ = (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) * ((3 * m + 1) * (3 * N).choose (3 * m + 1)) := by
              rw [hc2]; ring
          _ = (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) * ((3 * N - 3 * m) * (3 * N).choose (3 * m)) := by
              rw [hc1]
          _ = 3 * ((N - m) * (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) * (3 * N).choose (3 * m)) := by
              rw [h3N]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) hcomb
    have hstep2 : (m + 1) * N.choose (m + 1) = (N - m) * N.choose m := by
      have := Nat.choose_succ_right_eq N m; linarith
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (m + 1) * ((∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) *
            ((3 * m + 1) * (3 * m + 2)) * (3 * N).choose (3 * (m + 1)))
        = (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) *
            ((3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N).choose (3 * (m + 1))) := by ring
      _ = (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) *
            ((N - m) * (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) * (3 * N).choose (3 * m)) := by
            rw [hstep1]
      _ = (N - m) * (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) *
            ((∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) * (3 * N).choose (3 * m)) := by ring
      _ = (N - m) * (3 * N - 3 * m - 1) * (3 * N - 3 * m - 2) *
            ((∏ a ∈ range m, (3 * N - 3 * a - 1) * (3 * N - 3 * a - 2)) * N.choose m) := by
            rw [ih hm']
      _ = (∏ a ∈ range m, (3 * N - 3 * a - 1) * (3 * N - 3 * a - 2)) *
            ((3 * N - 3 * m - 1) * (3 * N - 3 * m - 2)) * ((N - m) * N.choose m) := by ring
      _ = (m + 1) * ((∏ a ∈ range m, (3 * N - 3 * a - 1) * (3 * N - 3 * a - 2)) *
            ((3 * N - 3 * m - 1) * (3 * N - 3 * m - 2)) * N.choose (m + 1)) := by
            rw [← hstep2]; ring

/-- Exact integer product identity for $\binom{3N + 3m}{3m}$ vs $\binom{N + m}{m}$. -/
lemma prod_choose_three_add_mul (N m : ℕ) :
    (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) * (3 * N + 3 * m).choose (3 * m) =
      (∏ a ∈ range m, (3 * N + 3 * a + 1) * (3 * N + 3 * a + 2)) * (N + m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep1 : (3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N + 3 * (m + 1)).choose (3 * (m + 1)) =
        (N + m + 1) * (3 * N + 3 * m + 1) * (3 * N + 3 * m + 2) * (3 * N + 3 * m).choose (3 * m) := by
      have hc1 : (3 * m + 1) * (3 * N + 3 * m + 1).choose (3 * m + 1) =
          (3 * N + 3 * m + 1) * (3 * N + 3 * m).choose (3 * m) := by
        have := add_one_mul_choose_eq (3 * N + 3 * m) (3 * m); linarith
      have hc2 : (3 * m + 2) * (3 * N + 3 * m + 2).choose (3 * m + 2) =
          (3 * N + 3 * m + 2) * (3 * N + 3 * m + 1).choose (3 * m + 1) := by
        have := add_one_mul_choose_eq (3 * N + 3 * m + 1) (3 * m + 1); linarith
      have hc3 : (3 * m + 3) * (3 * N + 3 * m + 3).choose (3 * m + 3) =
          (3 * N + 3 * m + 3) * (3 * N + 3 * m + 2).choose (3 * m + 2) := by
        have := add_one_mul_choose_eq (3 * N + 3 * m + 2) (3 * m + 2); linarith
      have h3a : 3 * N + 3 * (m + 1) = 3 * N + 3 * m + 3 := by omega
      have h3b : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [h3a, h3b]
      have hcomb :
          3 * ((3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N + 3 * m + 3).choose (3 * m + 3)) =
          3 * ((N + m + 1) * (3 * N + 3 * m + 1) * (3 * N + 3 * m + 2) *
            (3 * N + 3 * m).choose (3 * m)) := by
        calc 3 * ((3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N + 3 * m + 3).choose (3 * m + 3))
            = (3 * m + 1) * (3 * m + 2) * ((3 * m + 3) * (3 * N + 3 * m + 3).choose (3 * m + 3)) := by ring
          _ = (3 * m + 1) * (3 * N + 3 * m + 3) *
              ((3 * m + 2) * (3 * N + 3 * m + 2).choose (3 * m + 2)) := by rw [hc3]; ring
          _ = (3 * N + 3 * m + 2) * (3 * N + 3 * m + 3) *
              ((3 * m + 1) * (3 * N + 3 * m + 1).choose (3 * m + 1)) := by rw [hc2]; ring
          _ = (3 * N + 3 * m + 2) * (3 * N + 3 * m + 3) *
              ((3 * N + 3 * m + 1) * (3 * N + 3 * m).choose (3 * m)) := by rw [hc1]
          _ = 3 * ((N + m + 1) * (3 * N + 3 * m + 1) * (3 * N + 3 * m + 2) *
              (3 * N + 3 * m).choose (3 * m)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) hcomb
    have hstep2 : (m + 1) * (N + (m + 1)).choose (m + 1) = (N + m + 1) * (N + m).choose m := by
      have := add_one_mul_choose_eq (N + m) m
      rw [show N + (m + 1) = N + m + 1 by omega]; linarith
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (m + 1) * ((∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) *
            ((3 * m + 1) * (3 * m + 2)) * (3 * N + 3 * (m + 1)).choose (3 * (m + 1)))
        = (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) *
            ((3 * m + 1) * (3 * m + 2) * (m + 1) * (3 * N + 3 * (m + 1)).choose (3 * (m + 1))) := by ring
      _ = (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) *
            ((N + m + 1) * (3 * N + 3 * m + 1) * (3 * N + 3 * m + 2) *
              (3 * N + 3 * m).choose (3 * m)) := by rw [hstep1]
      _ = (N + m + 1) * (3 * N + 3 * m + 1) * (3 * N + 3 * m + 2) *
            ((∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) * (3 * N + 3 * m).choose (3 * m)) := by ring
      _ = (N + m + 1) * (3 * N + 3 * m + 1) * (3 * N + 3 * m + 2) *
            ((∏ a ∈ range m, (3 * N + 3 * a + 1) * (3 * N + 3 * a + 2)) * (N + m).choose m) := by
            rw [ih]
      _ = (∏ a ∈ range m, (3 * N + 3 * a + 1) * (3 * N + 3 * a + 2)) *
            ((3 * N + 3 * m + 1) * (3 * N + 3 * m + 2)) * ((N + m + 1) * (N + m).choose m) := by ring
      _ = (m + 1) * ((∏ a ∈ range m, (3 * N + 3 * a + 1) * (3 * N + 3 * a + 2)) *
            ((3 * N + 3 * m + 1) * (3 * N + 3 * m + 2)) * (N + (m + 1)).choose (m + 1)) := by
            rw [← hstep2]; ring

/-- Lemma 5(1): For $i \ge 1$ and $m \le 3^{i-1}$,
$\binom{3^i}{3m} \equiv \binom{3^{i-1}}{m} \pmod{3^{i+1}}$. -/
theorem choose_three_pow_mul_three_mod {i m : ℕ} (hi : 1 ≤ i) (hm : m ≤ 3 ^ (i - 1)) :
    (((3 ^ i).choose (3 * m) : ℕ) : ZMod (3 ^ (i + 1))) =
      (((3 ^ (i - 1)).choose m : ℕ) : ZMod (3 ^ (i + 1))) := by
  set N := 3 ^ (i - 1)
  have h3N : 3 * N = 3 ^ i := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    ring
  rw [← h3N]
  have hprod := congrArg (Nat.cast (R := ZMod (3 ^ (i + 1)))) (prod_choose_three_mul N m hm)
  simp only [Nat.cast_mul, Nat.cast_prod] at hprod
  have hfac_eq :
      (∏ a ∈ range m, (((3 * N - 3 * a - 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * N - 3 * a - 2 : ℕ) : ZMod (3 ^ (i + 1))))) =
      ∏ a ∈ range m, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1)))) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have ham : a < m := Finset.mem_range.mp ha
    have hle1 : 3 * a + 1 ≤ 3 * N := by omega
    have hle2 : 3 * a + 2 ≤ 3 * N := by omega
    have h1 : ((3 * N - 3 * a - 1 : ℕ) : ZMod (3 ^ (i + 1))) =
        (3 * N : ZMod (3 ^ (i + 1))) - ((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) := by
      have : 3 * N - 3 * a - 1 = 3 * N - (3 * a + 1) := by omega
      rw [this, Nat.cast_sub hle1]; push_cast; rfl
    have h2 : ((3 * N - 3 * a - 2 : ℕ) : ZMod (3 ^ (i + 1))) =
        (3 * N : ZMod (3 ^ (i + 1))) - ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))) := by
      have : 3 * N - 3 * a - 2 = 3 * N - (3 * a + 2) := by omega
      rw [this, Nat.cast_sub hle2]; push_cast; rfl
    rw [h1, h2]
    have h9N : (9 : ZMod (3 ^ (i + 1))) * (N : ZMod (3 ^ (i + 1))) = 0 := by
      have : 9 * N = 3 ^ (i + 1) := by
        simp only [N]
        rw [show i + 1 = (i - 1) + 2 by omega, pow_add]; ring
      exact_mod_cast (by rw [this]; exact ZMod.natCast_self (3 ^ (i + 1)))
    push_cast
    linear_combination (-(2 * (a : ZMod (3 ^ (i + 1))) + 1) + (N : ZMod (3 ^ (i + 1)))) * h9N
  rw [hfac_eq] at hprod
  have hu : IsUnit (∏ a ∈ range m, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
      ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))))) := by
    have hcop : Nat.Coprime (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) (3 ^ (i + 1)) := by
      refine Nat.Coprime.prod_left (fun a _ => ?_)
      have h1 : Nat.Coprime (3 * a + 1) 3 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      have h2 : Nat.Coprime (3 * a + 2) 3 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      exact (h1.mul_left h2).pow_right (i + 1)
    have h := (ZMod.isUnit_iff_coprime _ (3 ^ (i + 1))).mpr hcop
    simpa [Nat.cast_prod] using h
  exact hu.mul_left_cancel hprod

/-- Lemma 5(2): For $i \ge 1$ and all $m \ge 0$,
$\binom{3^i + 3m}{3m} \equiv \binom{3^{i-1} + m}{m} \pmod{3^{i+1}}$. -/
theorem choose_three_pow_add_mul_three_mod {i m : ℕ} (hi : 1 ≤ i) :
    (((3 ^ i + 3 * m).choose (3 * m) : ℕ) : ZMod (3 ^ (i + 1))) =
      (((3 ^ (i - 1) + m).choose m : ℕ) : ZMod (3 ^ (i + 1))) := by
  set N := 3 ^ (i - 1)
  have h3N : 3 * N = 3 ^ i := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    ring
  rw [← h3N]
  have hprod := congrArg (Nat.cast (R := ZMod (3 ^ (i + 1)))) (prod_choose_three_add_mul N m)
  simp only [Nat.cast_mul, Nat.cast_prod] at hprod
  have hfac_eq :
      (∏ a ∈ range m, (((3 * N + 3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * N + 3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))))) =
      ∏ a ∈ range m, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1)))) := by
    refine Finset.prod_congr rfl (fun a _ => ?_)
    have h9N : (9 : ZMod (3 ^ (i + 1))) * (N : ZMod (3 ^ (i + 1))) = 0 := by
      have : 9 * N = 3 ^ (i + 1) := by
        simp only [N]
        rw [show i + 1 = (i - 1) + 2 by omega, pow_add]; ring
      exact_mod_cast (by rw [this]; exact ZMod.natCast_self (3 ^ (i + 1)))
    push_cast
    linear_combination (2 * (a : ZMod (3 ^ (i + 1))) + 1 + (N : ZMod (3 ^ (i + 1)))) * h9N
  rw [hfac_eq] at hprod
  have hu : IsUnit (∏ a ∈ range m, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
      ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))))) := by
    have hcop : Nat.Coprime (∏ a ∈ range m, (3 * a + 1) * (3 * a + 2)) (3 ^ (i + 1)) := by
      refine Nat.Coprime.prod_left (fun a _ => ?_)
      have h1 : Nat.Coprime (3 * a + 1) 3 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      have h2 : Nat.Coprime (3 * a + 2) 3 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      exact (h1.mul_left h2).pow_right (i + 1)
    have h := (ZMod.isUnit_iff_coprime _ (3 ^ (i + 1))).mpr hcop
    simpa [Nat.cast_prod] using h
  exact hu.mul_left_cancel hprod

lemma sum_mod_81_step {i : ℕ} (hi : 3 ≤ i) (e : ℕ) :
    (∑ k ∈ range (3 ^ i + 1), (((3 ^ i).choose k : ℕ) : ZMod 81) ^ 2 *
      (((3 ^ i + k).choose k : ℕ) : ZMod 81) ^ e) =
    ∑ m ∈ range (3 ^ (i - 1) + 1), (((3 ^ (i - 1)).choose m : ℕ) : ZMod 81) ^ 2 *
      (((3 ^ (i - 1) + m).choose m : ℕ) : ZMod 81) ^ e := by
  -- Split `range (3^i + 1)` into multiples of 3 and non-multiples of 3.
  have hpart := (Finset.sum_filter_add_sum_filter_not (range (3 ^ i + 1)) (fun k => 3 ∣ k)
    (fun k => (((3 ^ i).choose k : ℕ) : ZMod 81) ^ 2 * (((3 ^ i + k).choose k : ℕ) : ZMod 81) ^ e)).symm
  rw [hpart]
  have hnot_zero :
      ∑ k ∈ (range (3 ^ i + 1)).filter (fun k => ¬ 3 ∣ k),
        (((3 ^ i).choose k : ℕ) : ZMod 81) ^ 2 * (((3 ^ i + k).choose k : ℕ) : ZMod 81) ^ e = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_nd : ¬ 3 ∣ k := (Finset.mem_filter.mp hk).2
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      exact hk_nd (hk0 ▸ dvd_zero 3)
    have hdvd : 3 ^ i ∣ (3 ^ i).choose k := three_pow_dvd_choose_of_not_dvd hk1 hk_nd
    have h81_dvd : 81 ∣ ((3 ^ i).choose k) ^ 2 := by
      have hsq : (3 ^ i) ^ 2 ∣ ((3 ^ i).choose k) ^ 2 := pow_dvd_pow_of_dvd hdvd 2
      have h81 : 81 ∣ (3 ^ i) ^ 2 := by
        have : 81 = 3 ^ 4 := by norm_num
        rw [this, ← pow_mul]
        exact pow_dvd_pow 3 (by omega : 4 ≤ i * 2)
      exact dvd_trans h81 hsq
    have hz : ((((3 ^ i).choose k) ^ 2 : ℕ) : ZMod 81) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 81).mpr h81_dvd
    push_cast at hz
    rw [hz, zero_mul]
  rw [hnot_zero, add_zero]
  -- Biject multiples of 3 in `range (3^i + 1)` with `m ∈ range (3^(i-1) + 1)`.
  have h81_dvd_pow : 81 ∣ 3 ^ (i + 1) := by
    have : 81 = 3 ^ 4 := by norm_num
    rw [this]
    exact pow_dvd_pow 3 (by omega : 4 ≤ i + 1)
  have h3i : 3 ^ i = 3 * 3 ^ (i - 1) := by
    calc 3 ^ i = 3 ^ ((i - 1) + 1) := congrArg (3 ^ ·) (by omega)
      _ = 3 * 3 ^ (i - 1) := by rw [pow_succ, mul_comm]
  refine Finset.sum_nbij' (fun k => k / 3) (fun m => 3 * m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hle : k ≤ 3 ^ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    rw [Finset.mem_range]
    omega
  · intro m hm
    have hle : m ≤ 3 ^ (i - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right 3 m⟩
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro m _
    exact Nat.mul_div_right m (by omega)
  · intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hle : k ≤ 3 ^ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hk3 : k = 3 * (k / 3) := (Nat.mul_div_cancel' hmem.2).symm
    have hm_le : k / 3 ≤ 3 ^ (i - 1) := by omega
    conv_lhs => rw [hk3]
    have hc1 := congrArg (ZMod.castHom h81_dvd_pow (ZMod 81))
      (choose_three_pow_mul_three_mod (i := i) (m := k / 3) (by omega) hm_le)
    have hc2 := congrArg (ZMod.castHom h81_dvd_pow (ZMod 81))
      (choose_three_pow_add_mul_three_mod (i := i) (m := k / 3) (by omega))
    simp only [map_natCast] at hc1 hc2
    rw [hc1, hc2]

/-- Stabilization of $A(3^i) \pmod{81}$ for all $i \ge 1$. -/
theorem aperyA_three_pow_mod_81 (i : ℕ) (hi : 1 ≤ i) :
    (aperyA (3 ^ i) : ZMod 81) = 68 := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ k =>
        have hstep := sum_mod_81_step (i := k + 3) (by omega) 2
        have hA_eq : (aperyA (3 ^ (k + 3)) : ZMod 81) = (aperyA (3 ^ (k + 2)) : ZMod 81) := by
          unfold aperyA
          push_cast
          simpa using hstep
        rw [hA_eq]
        exact ih (by omega)

/-- Stabilization of $B(3^i) \pmod{81}$ for all $i \ge 1$. -/
theorem aperyB_three_pow_mod_81 (i : ℕ) (hi : 1 ≤ i) :
    (aperyB (3 ^ i) : ZMod 81) = 66 := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ k =>
        have hstep := sum_mod_81_step (i := k + 3) (by omega) 1
        have hB_eq : (aperyB (3 ^ (k + 3)) : ZMod 81) = (aperyB (3 ^ (k + 2)) : ZMod 81) := by
          unfold aperyB
          push_cast
          simpa [pow_one] using hstep
        rw [hB_eq]
        exact ih (by omega)

/-- Theorem 3a: For every integer $i \ge 1$, $3^{45} \mid u(3^i)$ and $3^{46} \nmid u(3^i)$. -/
theorem uA357567_three_pow_valuation (i : ℕ) (hi : 1 ≤ i) :
    ((3 : ℤ) ^ 45 ∣ uA357567 (3 ^ i)) ∧ ¬ ((3 : ℤ) ^ 46 ∣ uA357567 (3 ^ i)) := by
  have hA81 : (aperyA (3 ^ i) : ZMod 81) = 68 := aperyA_three_pow_mod_81 i hi
  have hB81 : (aperyB (3 ^ i) : ZMod 81) = 66 := aperyB_three_pow_mod_81 i hi
  -- Deduce `3 ∣ aperyB (3 ^ i)` and `aperyB (3 ^ i) / 3 ≡ 22 (mod 27)`.
  have hB_mod : aperyB (3 ^ i) % 81 = 66 := by
    have h1 := congrArg ZMod.val hB81
    have h66 : (66 : ZMod 81).val = 66 := by decide
    simpa [ZMod.val_natCast, h66] using h1
  have h3_dvd_B : 3 ∣ aperyB (3 ^ i) := by omega
  set b : ℕ := aperyB (3 ^ i) / 3
  have hb_eq : aperyB (3 ^ i) = 3 * b := (Nat.mul_div_cancel' h3_dvd_B).symm
  have hb_mod27 : b % 27 = 22 := by omega
  have hb_cube_mod81 : ((b : ℤ) ^ 3 : ZMod 81) = (22 : ZMod 81) ^ 3 := by
    have hq : ∃ t : ℕ, b = 22 + 27 * t := ⟨b / 27, by omega⟩
    rcases hq with ⟨t, ht⟩
    rw [ht]
    push_cast
    have h81_zero : (81 : ZMod 81) = 0 := ZMod.natCast_self 81
    linear_combination (22 ^ 2 * (t : ZMod 81) + 22 * 27 * (t : ZMod 81) ^ 2 + 243 * (t : ZMod 81) ^ 3) * h81_zero
  -- Factor `uA357567 (3 ^ i) = 3 ^ 42 * w` with `w ≡ 27 (mod 81)`.
  set w : ℤ := (aperyA (3 ^ i) : ℤ) ^ 25 - (5 : ℤ) ^ 25 * (b : ℤ) ^ 42
  have hu_factor : uA357567 (3 ^ i) = (3 : ℤ) ^ 42 * w := by
    unfold uA357567
    rw [hb_eq]
    push_cast
    simp only [w]
    ring
  have hw_mod81 : (w : ZMod 81) = 27 := by
    simp only [w]
    push_cast
    rw [hA81, show (b : ZMod 81) ^ 42 = ((b : ZMod 81) ^ 3) ^ 14 by ring]
    have hb_cube' : ((b : ZMod 81) ^ 3) = (22 : ZMod 81) ^ 3 := by
      simpa using hb_cube_mod81
    rw [hb_cube']
    decide
  have h27_dvd_w : (27 : ℤ) ∣ w := by
    have hcast : ZMod.castHom (by norm_num : 27 ∣ 81) (ZMod 27) (w : ZMod 81) = 0 := by
      rw [hw_mod81]; decide
    have hw27 : (w : ZMod 27) = 0 := by simpa [map_intCast] using hcast
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd w 27).mp hw27
  have h81_ndvd_w : ¬ ((81 : ℤ) ∣ w) := by
    intro h
    have hw0 : (w : ZMod 81) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 81).mpr h
    rw [hw_mod81] at hw0
    exact absurd hw0 (by decide)
  constructor
  · rcases h27_dvd_w with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hu_factor, hq]; ring
  · intro h46
    apply h81_ndvd_w
    rcases h46 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h42_ne : (3 : ℤ) ^ 42 ≠ 0 := by positivity
    apply mul_left_cancel₀ h42_ne
    calc (3 : ℤ) ^ 42 * w = uA357567 (3 ^ i) := hu_factor.symm
      _ = (3 : ℤ) ^ 46 * q := hq
      _ = (3 : ℤ) ^ 42 * (81 * q) := by ring

/-- Theorem 3b (Unconditional Disproof of OEIS A357567 Conjecture 4):
The claim that $n^5 \mid u(n)$ for all $n = 3^i 5^j$ (OEIS A003593) is false;
it fails for every $n = 3^i$ with $i \ge 10$ (smallest 3-power counterexample $n = 3^{10} = 59049$). -/
theorem disproof_A357567_conj4 :
    ¬ (∀ i j : ℕ, ((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  intro h
  have h10 := h 10 0
  simp only [pow_zero, mul_one] at h10
  have h46_dvd_50 : (3 : ℤ) ^ 46 ∣ ((3 : ℤ) ^ 10) ^ 5 := by
    rw [← pow_mul]
    exact pow_dvd_pow (3 : ℤ) (by omega : 46 ≤ 10 * 5)
  exact (uA357567_three_pow_valuation 10 (by omega)).2 (dvd_trans h46_dvd_50 h10)

end Theorem3Disproof

end BalaAperyModP5
