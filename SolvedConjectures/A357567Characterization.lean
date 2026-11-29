import SolvedConjectures.BalaAperyModP5

/-!
# Characterization of OEIS A357567 Conjecture 4 ($n = 3^i 5^j$)

This module extends `SolvedConjectures.BalaAperyModP5` with:
1. **Lemma 6 (`aperyA_mul_three_pow_mod_81`, `aperyB_mul_three_pow_mod_81`,
   `aperyA_mul_three_pow_mod_9`, `aperyB_mul_three_pow_mod_9`)**:
   General 3-adic binomial block congruences for $m \cdot 3^i$ ($m \ge 0$).
2. **Lucas mod 3 for $A(n)$ (`aperyA_mod_3`, `not_three_dvd_aperyA`)**:
   $A(n) \equiv (-1)^n \pmod 3$ for all $n \in \mathbb{N}$, hence $3 \nmid A(n)$ for all $n$.
3. **Lemma 7 (`aperyA_mul_five_pow_mod_step`, `aperyB_mul_five_pow_mod_step`)**:
   General 5-adic binomial block congruences for $m \cdot 5^j$ ($m \ge 0, j \ge 1$), giving
   stabilization modulo $5^{\min(2j, j+2)}$ (in particular $\bmod 5^4$ for $j \ge 1$,
   $\bmod 5^5$ for $j \ge 2$, and $\bmod 5^9$ for $j \ge 6$).
4. **Theorem 4 & Minimal Counterexample Corollary**:
   - Unconditional characterization on $S_{58}$ and all $(i, j)$ with $i \le 9$ or $j \le 6$
     relative to the explicit finite base-case certificate `FiniteBaseCertificate`
     (checked deterministically in `scripts/bala_apery_mod_p5/verify.py`),
   - Unconditional minimal counterexample corollary at $n = 46875 = 3^1 \cdot 5^6$,
   - Unconditional exclusion of $(i \ge 10, j \ge 7)$ whenever $v_3(B(5^j)) \ne 1$, and
     the conditional full characterization over all $(i, j) \in \mathbb{N}^2$.
-/

namespace BalaAperyModP5

open Finset BigOperators

section Lemma6GeneralThreeAdic

/-- Generalization of `three_pow_dvd_choose_of_not_dvd` to `m * 3 ^ i`:
if `1 ≤ k` and `¬ (3 ∣ k)`, then `3 ^ i ∣ (m * 3 ^ i).choose k`. -/
theorem three_pow_dvd_mul_choose_of_not_dvd {m i k : ℕ} (hk1 : 1 ≤ k) (hk_not : ¬ (3 ∣ k)) :
    3 ^ i ∣ (m * 3 ^ i).choose k := by
  by_cases hm : m = 0
  · subst hm
    have h0 : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  · have hpos : 0 < m * 3 ^ i := Nat.mul_pos (Nat.pos_of_ne_zero hm) (by positivity)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m * 3 ^ i ≠ 0)
    have habs : (m' + 1) * (m * 3 ^ i).choose (m' + 1) =
        (m * 3 ^ i) * q.choose m' := by
      rw [hq]
      simpa [Nat.succ_sub_one] using (add_one_mul_choose_eq q m').symm
    have hcop : Nat.Coprime (3 ^ i) (m' + 1) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hk_not)).pow_left i
    have hdvd : 3 ^ i ∣ (m' + 1) * (m * 3 ^ i).choose (m' + 1) := by
      rw [habs]
      exact dvd_mul_of_dvd_left (dvd_mul_left (3 ^ i) m) (q.choose m')
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- Helper: in `ZMod (3 ^ (i + 1))`, `9 * (m * 3 ^ (i - 1)) = 0` for `i ≥ 1`. -/
lemma nine_mul_mul_three_pow_eq_zero (m i : ℕ) (hi : 1 ≤ i) :
    (9 : ZMod (3 ^ (i + 1))) * ((m * 3 ^ (i - 1) : ℕ) : ZMod (3 ^ (i + 1))) = 0 := by
  have hdvd : 3 ^ (i + 1) ∣ 9 * (m * 3 ^ (i - 1)) := by
    have hpow : 3 ^ (i + 1) = 9 * 3 ^ (i - 1) := by
      rw [show i + 1 = (i - 1) + 2 by omega, pow_add]; ring
    rw [hpow]
    exact ⟨m, by ring⟩
  exact_mod_cast (ZMod.natCast_eq_zero_iff (9 * (m * 3 ^ (i - 1))) (3 ^ (i + 1))).mpr hdvd

/-- Lemma 6(1): For `m ≥ 0`, `i ≥ 1`, and `r ≤ m * 3 ^ (i - 1)`,
$\binom{m \cdot 3^i}{3r} \equiv \binom{m \cdot 3^{i-1}}{r} \pmod{3^{i+1}}$. -/
theorem choose_mul_three_pow_mul_three_mod {m i r : ℕ} (hi : 1 ≤ i) (hr : r ≤ m * 3 ^ (i - 1)) :
    (((m * 3 ^ i).choose (3 * r) : ℕ) : ZMod (3 ^ (i + 1))) =
      (((m * 3 ^ (i - 1)).choose r : ℕ) : ZMod (3 ^ (i + 1))) := by
  set N := m * 3 ^ (i - 1)
  have h3N : 3 * N = m * 3 ^ i := by
    calc 3 * N = m * (3 ^ (i - 1) * 3) := by simp only [N]; ring
      _ = m * 3 ^ ((i - 1) + 1) := by rw [← pow_succ]
      _ = m * 3 ^ i := by rw [show (i - 1) + 1 = i by omega]
  rw [← h3N]
  have hprod := congrArg (Nat.cast (R := ZMod (3 ^ (i + 1)))) (prod_choose_three_mul N r hr)
  simp only [Nat.cast_mul, Nat.cast_prod] at hprod
  have hfac_eq :
      (∏ a ∈ range r, (((3 * N - 3 * a - 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * N - 3 * a - 2 : ℕ) : ZMod (3 ^ (i + 1))))) =
      ∏ a ∈ range r, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1)))) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have har : a < r := Finset.mem_range.mp ha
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
    have h9N : (9 : ZMod (3 ^ (i + 1))) * (N : ZMod (3 ^ (i + 1))) = 0 :=
      nine_mul_mul_three_pow_eq_zero m i hi
    push_cast
    linear_combination (-(2 * (a : ZMod (3 ^ (i + 1))) + 1) + (N : ZMod (3 ^ (i + 1)))) * h9N
  rw [hfac_eq] at hprod
  have hu : IsUnit (∏ a ∈ range r, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
      ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))))) := by
    have hcop : Nat.Coprime (∏ a ∈ range r, (3 * a + 1) * (3 * a + 2)) (3 ^ (i + 1)) := by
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

/-- Lemma 6(2): For `m ≥ 0`, `i ≥ 1`, and all `r ≥ 0`,
$\binom{m \cdot 3^i + 3r}{3r} \equiv \binom{m \cdot 3^{i-1} + r}{r} \pmod{3^{i+1}}$. -/
theorem choose_mul_three_pow_add_mul_three_mod {m i r : ℕ} (hi : 1 ≤ i) :
    (((m * 3 ^ i + 3 * r).choose (3 * r) : ℕ) : ZMod (3 ^ (i + 1))) =
      (((m * 3 ^ (i - 1) + r).choose r : ℕ) : ZMod (3 ^ (i + 1))) := by
  set N := m * 3 ^ (i - 1)
  have h3N : 3 * N = m * 3 ^ i := by
    calc 3 * N = m * (3 ^ (i - 1) * 3) := by simp only [N]; ring
      _ = m * 3 ^ ((i - 1) + 1) := by rw [← pow_succ]
      _ = m * 3 ^ i := by rw [show (i - 1) + 1 = i by omega]
  rw [← h3N]
  have hprod := congrArg (Nat.cast (R := ZMod (3 ^ (i + 1)))) (prod_choose_three_add_mul N r)
  simp only [Nat.cast_mul, Nat.cast_prod] at hprod
  have hfac_eq :
      (∏ a ∈ range r, (((3 * N + 3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * N + 3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))))) =
      ∏ a ∈ range r, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
        ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1)))) := by
    refine Finset.prod_congr rfl (fun a _ => ?_)
    have h9N : (9 : ZMod (3 ^ (i + 1))) * (N : ZMod (3 ^ (i + 1))) = 0 :=
      nine_mul_mul_three_pow_eq_zero m i hi
    push_cast
    linear_combination (2 * (a : ZMod (3 ^ (i + 1))) + 1 + (N : ZMod (3 ^ (i + 1)))) * h9N
  rw [hfac_eq] at hprod
  have hu : IsUnit (∏ a ∈ range r, (((3 * a + 1 : ℕ) : ZMod (3 ^ (i + 1))) *
      ((3 * a + 2 : ℕ) : ZMod (3 ^ (i + 1))))) := by
    have hcop : Nat.Coprime (∏ a ∈ range r, (3 * a + 1) * (3 * a + 2)) (3 ^ (i + 1)) := by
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

/-- Generalization of `sum_mod_81_step` to `m * 3 ^ i` modulo `3 ^ K` whenever
`K ≤ 2 * i` and `K ≤ i + 1`. -/
lemma mul_three_pow_sum_mod_step {m i K : ℕ} (hi : 1 ≤ i) (hK1 : K ≤ 2 * i) (hK2 : K ≤ i + 1)
    (e : ℕ) :
    (∑ k ∈ range (m * 3 ^ i + 1), (((m * 3 ^ i).choose k : ℕ) : ZMod (3 ^ K)) ^ 2 *
      (((m * 3 ^ i + k).choose k : ℕ) : ZMod (3 ^ K)) ^ e) =
    ∑ r ∈ range (m * 3 ^ (i - 1) + 1), (((m * 3 ^ (i - 1)).choose r : ℕ) : ZMod (3 ^ K)) ^ 2 *
      (((m * 3 ^ (i - 1) + r).choose r : ℕ) : ZMod (3 ^ K)) ^ e := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (range (m * 3 ^ i + 1)) (fun k => 3 ∣ k)
    (fun k => (((m * 3 ^ i).choose k : ℕ) : ZMod (3 ^ K)) ^ 2 *
      (((m * 3 ^ i + k).choose k : ℕ) : ZMod (3 ^ K)) ^ e)).symm
  rw [hpart]
  have hnot_zero :
      ∑ k ∈ (range (m * 3 ^ i + 1)).filter (fun k => ¬ 3 ∣ k),
        (((m * 3 ^ i).choose k : ℕ) : ZMod (3 ^ K)) ^ 2 *
          (((m * 3 ^ i + k).choose k : ℕ) : ZMod (3 ^ K)) ^ e = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_nd : ¬ 3 ∣ k := (Finset.mem_filter.mp hk).2
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      exact hk_nd (hk0 ▸ dvd_zero 3)
    have hdvd : 3 ^ i ∣ (m * 3 ^ i).choose k := three_pow_dvd_mul_choose_of_not_dvd hk1 hk_nd
    have hK_dvd : 3 ^ K ∣ ((m * 3 ^ i).choose k) ^ 2 := by
      have hsq : (3 ^ i) ^ 2 ∣ ((m * 3 ^ i).choose k) ^ 2 := pow_dvd_pow_of_dvd hdvd 2
      have hK_le : 3 ^ K ∣ (3 ^ i) ^ 2 := by
        rw [← pow_mul]
        exact pow_dvd_pow 3 (by omega : K ≤ i * 2)
      exact dvd_trans hK_le hsq
    have hz : ((((m * 3 ^ i).choose k) ^ 2 : ℕ) : ZMod (3 ^ K)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (3 ^ K)).mpr hK_dvd
    push_cast at hz
    rw [hz, zero_mul]
  rw [hnot_zero, add_zero]
  have hK_dvd_pow : 3 ^ K ∣ 3 ^ (i + 1) := pow_dvd_pow 3 hK2
  have h3i : m * 3 ^ i = 3 * (m * 3 ^ (i - 1)) := by
    calc m * 3 ^ i = m * 3 ^ ((i - 1) + 1) := congrArg (fun t => m * 3 ^ t) (by omega)
      _ = 3 * (m * 3 ^ (i - 1)) := by rw [pow_succ]; ring
  refine Finset.sum_nbij' (fun k => k / 3) (fun r => 3 * r) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hle : k ≤ m * 3 ^ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    rw [Finset.mem_range]
    omega
  · intro r hr
    have hle : r ≤ m * 3 ^ (i - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right 3 r⟩
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro r _
    exact Nat.mul_div_right r (by omega)
  · intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hle : k ≤ m * 3 ^ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hk3 : k = 3 * (k / 3) := (Nat.mul_div_cancel' hmem.2).symm
    have hr_le : k / 3 ≤ m * 3 ^ (i - 1) := by omega
    conv_lhs => rw [hk3]
    have hc1 := congrArg (ZMod.castHom hK_dvd_pow (ZMod (3 ^ K)))
      (choose_mul_three_pow_mul_three_mod (m := m) (i := i) (r := k / 3) hi hr_le)
    have hc2 := congrArg (ZMod.castHom hK_dvd_pow (ZMod (3 ^ K)))
      (choose_mul_three_pow_add_mul_three_mod (m := m) (i := i) (r := k / 3) hi)
    simp only [map_natCast] at hc1 hc2
    rw [hc1, hc2]

/-- Stabilization of $A(m \cdot 3^i) \pmod{81}$ for all $i \ge 3$ and $m \ge 0$. -/
theorem aperyA_mul_three_pow_mod_81 {m i : ℕ} (hi : 3 ≤ i) :
    (aperyA (m * 3 ^ i) : ZMod 81) = (aperyA (m * 3 ^ (i - 1)) : ZMod 81) := by
  have hstep := mul_three_pow_sum_mod_step (m := m) (i := i) (K := 4)
    (by omega) (by omega) (by omega) 2
  have h81 : 3 ^ 4 = 81 := by norm_num
  unfold aperyA
  push_cast
  simpa [h81] using hstep

/-- Stabilization of $B(m \cdot 3^i) \pmod{81}$ for all $i \ge 3$ and $m \ge 0$. -/
theorem aperyB_mul_three_pow_mod_81 {m i : ℕ} (hi : 3 ≤ i) :
    (aperyB (m * 3 ^ i) : ZMod 81) = (aperyB (m * 3 ^ (i - 1)) : ZMod 81) := by
  have hstep := mul_three_pow_sum_mod_step (m := m) (i := i) (K := 4)
    (by omega) (by omega) (by omega) 1
  have h81 : 3 ^ 4 = 81 := by norm_num
  unfold aperyB
  push_cast
  simpa [h81, pow_one] using hstep

/-- Stabilization of $A(m \cdot 3^i) \pmod{9}$ for all $i \ge 0$ and $m \ge 0$. -/
theorem aperyA_mul_three_pow_mod_9 (m i : ℕ) :
    (aperyA (m * 3 ^ i) : ZMod 9) = (aperyA m : ZMod 9) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := mul_three_pow_sum_mod_step (m := m) (i := i + 1) (K := 2)
      (by omega) (by omega) (by omega) 2
    have h9 : 3 ^ 2 = 9 := by norm_num
    have heq : (aperyA (m * 3 ^ (i + 1)) : ZMod 9) = (aperyA (m * 3 ^ i) : ZMod 9) := by
      unfold aperyA
      push_cast
      simpa [h9] using hstep
    rw [heq, ih]

/-- Stabilization of $B(m \cdot 3^i) \pmod{9}$ for all $i \ge 0$ and $m \ge 0$. -/
theorem aperyB_mul_three_pow_mod_9 (m i : ℕ) :
    (aperyB (m * 3 ^ i) : ZMod 9) = (aperyB m : ZMod 9) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := mul_three_pow_sum_mod_step (m := m) (i := i + 1) (K := 2)
      (by omega) (by omega) (by omega) 1
    have h9 : 3 ^ 2 = 9 := by norm_num
    have heq : (aperyB (m * 3 ^ (i + 1)) : ZMod 9) = (aperyB (m * 3 ^ i) : ZMod 9) := by
      unfold aperyB
      push_cast
      simpa [h9, pow_one] using hstep
    rw [heq, ih]

end Lemma6GeneralThreeAdic

section LucasModThreeA

lemma choose_three_mul_mod_3 (m k : ℕ) :
    ((3 * m).choose k : ZMod 3) =
      if 3 ∣ k then (m.choose (k / 3) : ZMod 3) else 0 := by
  by_cases h3 : 3 ∣ k
  · rw [if_pos h3]
    rcases h3 with ⟨r, rfl⟩
    rw [Nat.mul_div_right r (by omega)]
    by_cases hr : r ≤ m
    · have hc := choose_mul_three_pow_mul_three_mod (m := m) (i := 1) (r := r) (by omega) (by simpa using hr)
      have hc' := congrArg (ZMod.castHom (by norm_num : 3 ∣ 3 ^ (1 + 1)) (ZMod 3)) hc
      simpa [mul_comm, map_natCast] using hc'
    · have hr1 : m < r := by omega
      have hr2 : 3 * m < 3 * r := by omega
      rw [Nat.choose_eq_zero_of_lt hr1, Nat.choose_eq_zero_of_lt hr2]
  · rw [if_neg h3]
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      exact h3 (hk0 ▸ dvd_zero 3)
    have hdvd : 3 ∣ (3 * m).choose k := by
      simpa [mul_comm] using three_pow_dvd_mul_choose_of_not_dvd (m := m) (i := 1) hk1 h3
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd

lemma choose_three_mul_add_one_mod_3 (m j : ℕ) (s : Fin 3) :
    ((3 * m + 1).choose (3 * j + s.val) : ZMod 3) =
      if s.val = 2 then 0 else (m.choose j : ZMod 3) := by
  fin_cases s
  · -- s = 0
    simp only [add_zero]
    rw [if_neg (by decide)]
    cases j with
    | zero => simp
    | succ j =>
      rw [show 3 * (j + 1) = (3 * j + 2) + 1 by omega, Nat.choose_succ_succ]
      push_cast
      have h1 := choose_three_mul_mod_3 m (3 * (j + 1))
      have h2 := choose_three_mul_mod_3 m (3 * j + 2)
      rw [if_pos ⟨j + 1, by omega⟩, Nat.mul_div_right (j + 1) (by omega)] at h1
      rw [if_neg (by omega : ¬ 3 ∣ (3 * j + 2))] at h2
      rw [show (3 * j + 2).succ = 3 * (j + 1) by omega, h1, h2]
      ring
  · -- s = 1
    dsimp
    rw [Nat.choose_succ_succ]
    push_cast
    have h1 := choose_three_mul_mod_3 m (3 * j + 1)
    have h2 := choose_three_mul_mod_3 m (3 * j)
    rw [if_neg (by omega : ¬ 3 ∣ (3 * j + 1))] at h1
    rw [if_pos ⟨j, by omega⟩, Nat.mul_div_right j (by omega)] at h2
    rw [h1, h2]
    ring
  · -- s = 2
    simp only [↓reduceIte]
    rw [show 3 * j + 2 = (3 * j + 1) + 1 by omega, Nat.choose_succ_succ]
    push_cast
    have h1 := choose_three_mul_mod_3 m (3 * j + 1 + 1)
    have h2 := choose_three_mul_mod_3 m (3 * j + 1)
    rw [if_neg (by omega : ¬ 3 ∣ (3 * j + 1 + 1))] at h1
    rw [if_neg (by omega : ¬ 3 ∣ (3 * j + 1))] at h2
    rw [h1, h2]
    ring

lemma choose_three_mul_add_two_mod_3 (m j : ℕ) (s : Fin 3) :
    ((3 * m + 2).choose (3 * j + s.val) : ZMod 3) =
      ((2 : ℕ).choose s.val : ZMod 3) * (m.choose j : ZMod 3) := by
  fin_cases s
  · -- s = 0
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    cases j with
    | zero => simp
    | succ j =>
      rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega,
        show 3 * (j + 1) = (3 * j + 2) + 1 by omega, Nat.choose_succ_succ]
      push_cast
      have h1 := choose_three_mul_add_one_mod_3 m (j + 1) 0
      have h2 := choose_three_mul_add_one_mod_3 m j 2
      simp only [Fin.val_zero, add_zero, Fin.val_two, ↓reduceIte] at h1 h2
      rw [if_neg (by decide)] at h1
      rw [show (3 * j + 2).succ = 3 * (j + 1) by omega, h1, h2]
      ring
  · -- s = 1
    dsimp
    conv_lhs => rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    push_cast
    have h1 := choose_three_mul_add_one_mod_3 m j 1
    have h2 := choose_three_mul_add_one_mod_3 m j 0
    simp only [Fin.val_one, Fin.val_zero, add_zero] at h1 h2
    rw [if_neg (by decide)] at h1 h2
    rw [h1, h2]
    have h21 : ((2 : ℕ).choose 1 : ZMod 3) = 2 := by decide
    rw [h21]; ring
  · -- s = 2
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega,
      show 3 * j + 2 = (3 * j + 1) + 1 by omega, Nat.choose_succ_succ]
    push_cast
    have h1 := choose_three_mul_add_one_mod_3 m j 2
    have h2 := choose_three_mul_add_one_mod_3 m j 1
    simp only [Fin.val_two, Fin.val_one, ↓reduceIte] at h1 h2
    rw [if_neg (by decide)] at h2
    rw [show (3 * j + 1).succ = 3 * j + 2 by omega, h1, h2]
    ring

lemma aperyA_three_mul_mod_3 (m : ℕ) :
    (aperyA (3 * m) : ZMod 3) = (aperyA m : ZMod 3) := by
  have h := congrArg (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)) (aperyA_mul_three_pow_mod_9 m 1)
  simpa [mul_comm, map_natCast] using h

lemma aperyA_three_mul_add_one_mod_3 (m : ℕ) :
    (aperyA (3 * m + 1) : ZMod 3) = -(aperyA m : ZMod 3) := by
  have hsplit :
      (aperyA (3 * m + 1) : ZMod 3) =
        ∑ j ∈ range (m + 1), ∑ s ∈ range 3,
          (((3 * m + 1).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2 *
            (((3 * m + 1 + (3 * j + s)).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2 := by
    unfold aperyA
    push_cast
    have hsum :
        (∑ k ∈ range (3 * m + 1 + 1),
          (((3 * m + 1).choose k : ℕ) : ZMod 3) ^ 2 *
            (((3 * m + 1 + k).choose k : ℕ) : ZMod 3) ^ 2) =
        ∑ k ∈ range (3 * (m + 1)),
          (((3 * m + 1).choose k : ℕ) : ZMod 3) ^ 2 *
            (((3 * m + 1 + k).choose k : ℕ) : ZMod 3) ^ 2 := by
      have h3m : 3 * (m + 1) = (3 * m + 1 + 1) + 1 := by omega
      conv_rhs => rw [h3m, Finset.sum_range_succ]
      rw [Nat.choose_eq_zero_of_lt (by omega : 3 * m + 1 < 3 * m + 1 + 1)]
      simp
    rw [hsum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun k => (k / 3, k % 3)) (fun p => 3 * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt k (by omega))⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_range] at hp1 hp2 ⊢
      omega
    · intro k _
      dsimp; omega
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
      rw [Finset.mem_range] at hp2
      ext <;> dsimp <;> omega
    · intro k _
      dsimp
      rw [show 3 * (k / 3) + k % 3 = k by omega]
  rw [hsplit]
  have hinner : ∀ j ∈ range (m + 1),
      (∑ s ∈ range 3,
        (((3 * m + 1).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2 *
          (((3 * m + 1 + (3 * j + s)).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2) =
      -(m.choose j : ZMod 3) ^ 2 * ((m + j).choose j : ZMod 3) ^ 2 := by
    intro j _
    rw [show (range 3) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      add_zero]
    have ha0 := choose_three_mul_add_one_mod_3 m j 0
    have ha1 := choose_three_mul_add_one_mod_3 m j 1
    have ha2 := choose_three_mul_add_one_mod_3 m j 2
    have hb0 := choose_three_mul_add_one_mod_3 (m + j) j 0
    have hb1 := choose_three_mul_add_two_mod_3 (m + j) j 1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, ↓reduceIte] at ha0 ha1 ha2 hb0 hb1
    rw [if_neg (by decide)] at ha0 ha1 hb0
    rw [show 3 * m + 1 + 3 * j = 3 * (m + j) + 1 by omega]
    rw [show 3 * m + 1 + (3 * j + 1) = 3 * (m + j) + 2 by omega]
    rw [ha0, ha1, ha2, hb0, hb1]
    have h21 : ((2 : ℕ).choose 1 : ZMod 3) = 2 := by decide
    rw [h21]
    have h5 : (1 : ZMod 3) + 4 = -1 := by decide
    calc (m.choose j : ZMod 3) ^ 2 * ((m + j).choose j : ZMod 3) ^ 2 +
          ((m.choose j : ZMod 3) ^ 2 * (2 * ((m + j).choose j : ZMod 3)) ^ 2 +
            0 ^ 2 * (((3 * m + 1 + (3 * j + 2)).choose (3 * j + 2) : ℕ) : ZMod 3) ^ 2)
        = (1 + 4) * ((m.choose j : ZMod 3) ^ 2 * ((m + j).choose j : ZMod 3) ^ 2) := by ring
      _ = -(m.choose j : ZMod 3) ^ 2 * ((m + j).choose j : ZMod 3) ^ 2 := by rw [h5]; ring
  rw [Finset.sum_congr rfl hinner]
  unfold aperyA
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma aperyA_three_mul_add_two_mod_3 (m : ℕ) :
    (aperyA (3 * m + 2) : ZMod 3) = (aperyA m : ZMod 3) := by
  have hsplit :
      (aperyA (3 * m + 2) : ZMod 3) =
        ∑ j ∈ range (m + 1), ∑ s ∈ range 3,
          (((3 * m + 2).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2 *
            (((3 * m + 2 + (3 * j + s)).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2 := by
    unfold aperyA
    push_cast
    rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun k => (k / 3, k % 3)) (fun p => 3 * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt k (by omega))⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_range] at hp1 hp2 ⊢
      omega
    · intro k _
      dsimp; omega
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
      rw [Finset.mem_range] at hp2
      ext <;> dsimp <;> omega
    · intro k _
      dsimp
      rw [show 3 * (k / 3) + k % 3 = k by omega]
  rw [hsplit]
  have hinner : ∀ j ∈ range (m + 1),
      (∑ s ∈ range 3,
        (((3 * m + 2).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2 *
          (((3 * m + 2 + (3 * j + s)).choose (3 * j + s) : ℕ) : ZMod 3) ^ 2) =
      (m.choose j : ZMod 3) ^ 2 * ((m + j).choose j : ZMod 3) ^ 2 := by
    intro j _
    rw [show (range 3) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      add_zero]
    have ha0 := choose_three_mul_add_two_mod_3 m j 0
    have hb0 := choose_three_mul_add_two_mod_3 (m + j) j 0
    have hb1 := choose_three_mul_mod_3 (m + j + 1) (3 * j + 1)
    have hb2 := choose_three_mul_add_one_mod_3 (m + j + 1) j 2
    simp only [Fin.val_zero, Fin.val_two, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte] at ha0 hb0 hb2
    rw [if_neg (by omega : ¬ 3 ∣ (3 * j + 1))] at hb1
    rw [show 3 * m + 2 + 3 * j = 3 * (m + j) + 2 by omega]
    rw [show 3 * m + 2 + (3 * j + 1) = 3 * (m + j + 1) by omega]
    rw [show 3 * m + 2 + (3 * j + 2) = 3 * (m + j + 1) + 1 by omega]
    rw [ha0, hb0, hb1, hb2]
    ring
  rw [Finset.sum_congr rfl hinner]
  unfold aperyA
  push_cast
  rfl

/-- Lucas mod 3 for $A(n)$: $A(n) \equiv (-1)^n \pmod 3$ for all $n \in \mathbb{N}$. -/
theorem aperyA_mod_3 (n : ℕ) : (aperyA n : ZMod 3) = (-1 : ZMod 3) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_trichotomy n 3 with hn | rfl | hn
    · interval_cases n <;> simp [aperyA_0, aperyA_1, aperyA_2] <;> decide
    · rw [aperyA_3]; decide
    · set m := n / 3
      have hm : m < n := Nat.div_lt_self (by omega) (by omega)
      have hmod := Nat.div_add_mod n 3
      have hlt : n % 3 < 3 := Nat.mod_lt n (by omega)
      interval_cases hrem : n % 3
      · have hn_eq : n = 3 * m := by omega
        rw [hn_eq, aperyA_three_mul_mod_3 m, ih m hm]
        rw [show 3 * m = m + 2 * m by ring, pow_add, pow_mul]
        norm_num
      · have hn_eq : n = 3 * m + 1 := by omega
        rw [hn_eq, aperyA_three_mul_add_one_mod_3 m, ih m hm]
        rw [show 3 * m + 1 = m + 2 * m + 1 by ring, pow_succ, pow_add, pow_mul]
        norm_num
      · have hn_eq : n = 3 * m + 2 := by omega
        rw [hn_eq, aperyA_three_mul_add_two_mod_3 m, ih m hm]
        rw [show 3 * m + 2 = m + 2 * (m + 1) by ring, pow_add, pow_mul]
        norm_num

/-- For every $n \in \mathbb{N}$, $3 \nmid A(n)$. -/
theorem not_three_dvd_aperyA (n : ℕ) : ¬ (3 ∣ aperyA n) := by
  intro hdvd
  have hz : (aperyA n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff (aperyA n) 3).mpr hdvd
  rw [aperyA_mod_3 n] at hz
  have hpow : ((-1 : ZMod 3) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hz, zero_pow (by omega)] at hpow
  exact absurd hpow (by decide)

end LucasModThreeA

section Lemma7GeneralFiveAdic

/-- If `1 ≤ k` and `¬ (5 ∣ k)`, then `5 ^ j ∣ (m * 5 ^ j).choose k`. -/
theorem five_pow_dvd_mul_choose_of_not_dvd {m j k : ℕ} (hk1 : 1 ≤ k) (hk_not : ¬ (5 ∣ k)) :
    5 ^ j ∣ (m * 5 ^ j).choose k := by
  by_cases hm : m = 0
  · subst hm
    have h0 : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  · have hpos : 0 < m * 5 ^ j := Nat.mul_pos (Nat.pos_of_ne_zero hm) (by positivity)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m * 5 ^ j ≠ 0)
    have habs : (m' + 1) * (m * 5 ^ j).choose (m' + 1) =
        (m * 5 ^ j) * q.choose m' := by
      rw [hq]
      simpa [Nat.succ_sub_one] using (add_one_mul_choose_eq q m').symm
    have hcop : Nat.Coprime (5 ^ j) (m' + 1) :=
      ((Nat.prime_five.coprime_iff_not_dvd.mpr hk_not)).pow_left j
    have hdvd : 5 ^ j ∣ (m' + 1) * (m * 5 ^ j).choose (m' + 1) := by
      rw [habs]
      exact dvd_mul_of_dvd_left (dvd_mul_left (5 ^ j) m) (q.choose m')
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- Exact integer product identity for $\binom{5N}{5r}$ vs $\binom{N}{r}$. -/
lemma prod_choose_five_mul (N r : ℕ) (hr : r ≤ N) :
    (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) * (5 * N).choose (5 * r) =
      (∏ a ∈ range r, (5 * N - 5 * a - 1) * (5 * N - 5 * a - 2) *
        (5 * N - 5 * a - 3) * (5 * N - 5 * a - 4)) * N.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ N := by omega
    have hstep1 :
        (5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) * (5 * N).choose (5 * (r + 1)) =
        (N - r) * (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) *
          (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) * (5 * N).choose (5 * r) := by
      have hc1 : (5 * r + 1) * (5 * N).choose (5 * r + 1) = (5 * N - 5 * r) * (5 * N).choose (5 * r) := by
        have := Nat.choose_succ_right_eq (5 * N) (5 * r); linarith
      have hc2 : (5 * r + 2) * (5 * N).choose (5 * r + 2) =
          (5 * N - 5 * r - 1) * (5 * N).choose (5 * r + 1) := by
        have := Nat.choose_succ_right_eq (5 * N) (5 * r + 1)
        rw [show 5 * N - (5 * r + 1) = 5 * N - 5 * r - 1 by omega] at this; linarith
      have hc3 : (5 * r + 3) * (5 * N).choose (5 * r + 3) =
          (5 * N - 5 * r - 2) * (5 * N).choose (5 * r + 2) := by
        have := Nat.choose_succ_right_eq (5 * N) (5 * r + 2)
        rw [show 5 * N - (5 * r + 2) = 5 * N - 5 * r - 2 by omega] at this; linarith
      have hc4 : (5 * r + 4) * (5 * N).choose (5 * r + 4) =
          (5 * N - 5 * r - 3) * (5 * N).choose (5 * r + 3) := by
        have := Nat.choose_succ_right_eq (5 * N) (5 * r + 3)
        rw [show 5 * N - (5 * r + 3) = 5 * N - 5 * r - 3 by omega] at this; linarith
      have hc5 : (5 * r + 5) * (5 * N).choose (5 * r + 5) =
          (5 * N - 5 * r - 4) * (5 * N).choose (5 * r + 4) := by
        have := Nat.choose_succ_right_eq (5 * N) (5 * r + 4)
        rw [show 5 * N - (5 * r + 4) = 5 * N - 5 * r - 4 by omega] at this; linarith
      rw [show 5 * (r + 1) = 5 * r + 5 by omega]
      have h5N : 5 * N - 5 * r = 5 * (N - r) := by omega
      have hcomb :
          5 * ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) * (5 * N).choose (5 * r + 5)) =
          5 * ((N - r) * (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) *
            (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) * (5 * N).choose (5 * r)) := by
        calc 5 * ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) * (5 * N).choose (5 * r + 5))
            = (5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) *
                ((5 * r + 5) * (5 * N).choose (5 * r + 5)) := by ring
          _ = (5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * N - 5 * r - 4) *
                ((5 * r + 4) * (5 * N).choose (5 * r + 4)) := by rw [hc5]; ring
          _ = (5 * r + 1) * (5 * r + 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) *
                ((5 * r + 3) * (5 * N).choose (5 * r + 3)) := by rw [hc4]; ring
          _ = (5 * r + 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) *
                ((5 * r + 2) * (5 * N).choose (5 * r + 2)) := by rw [hc3]; ring
          _ = (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) *
                ((5 * r + 1) * (5 * N).choose (5 * r + 1)) := by rw [hc2]; ring
          _ = (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) *
                ((5 * N - 5 * r) * (5 * N).choose (5 * r)) := by rw [hc1]
          _ = 5 * ((N - r) * (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) *
                (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) * (5 * N).choose (5 * r)) := by
                rw [h5N]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5) hcomb
    have hstep2 : (r + 1) * N.choose (r + 1) = (N - r) * N.choose r := by
      have := Nat.choose_succ_right_eq N r; linarith
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (r + 1) * ((∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
            ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4)) * (5 * N).choose (5 * (r + 1)))
        = (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
            ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) * (5 * N).choose (5 * (r + 1))) := by ring
      _ = (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
            ((N - r) * (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) *
              (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) * (5 * N).choose (5 * r)) := by rw [hstep1]
      _ = (N - r) * (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) *
            ((∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) * (5 * N).choose (5 * r)) := by ring
      _ = (N - r) * (5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4) *
            ((∏ a ∈ range r, (5 * N - 5 * a - 1) * (5 * N - 5 * a - 2) *
              (5 * N - 5 * a - 3) * (5 * N - 5 * a - 4)) * N.choose r) := by rw [ih hr']
      _ = (∏ a ∈ range r, (5 * N - 5 * a - 1) * (5 * N - 5 * a - 2) *
              (5 * N - 5 * a - 3) * (5 * N - 5 * a - 4)) *
            ((5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4)) *
            ((N - r) * N.choose r) := by ring
      _ = (r + 1) * ((∏ a ∈ range r, (5 * N - 5 * a - 1) * (5 * N - 5 * a - 2) *
              (5 * N - 5 * a - 3) * (5 * N - 5 * a - 4)) *
            ((5 * N - 5 * r - 1) * (5 * N - 5 * r - 2) * (5 * N - 5 * r - 3) * (5 * N - 5 * r - 4)) *
            N.choose (r + 1)) := by rw [← hstep2]; ring

/-- Exact integer product identity for $\binom{5N + 5r}{5r}$ vs $\binom{N + r}{r}$. -/
lemma prod_choose_five_add_mul (N r : ℕ) :
    (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
        (5 * N + 5 * r).choose (5 * r) =
      (∏ a ∈ range r, (5 * N + 5 * a + 1) * (5 * N + 5 * a + 2) *
        (5 * N + 5 * a + 3) * (5 * N + 5 * a + 4)) * (N + r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep1 :
        (5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) *
          (5 * N + 5 * (r + 1)).choose (5 * (r + 1)) =
        (N + r + 1) * (5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) *
          (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r).choose (5 * r) := by
      have hc1 : (5 * r + 1) * (5 * N + 5 * r + 1).choose (5 * r + 1) =
          (5 * N + 5 * r + 1) * (5 * N + 5 * r).choose (5 * r) := by
        have := add_one_mul_choose_eq (5 * N + 5 * r) (5 * r); linarith
      have hc2 : (5 * r + 2) * (5 * N + 5 * r + 2).choose (5 * r + 2) =
          (5 * N + 5 * r + 2) * (5 * N + 5 * r + 1).choose (5 * r + 1) := by
        have := add_one_mul_choose_eq (5 * N + 5 * r + 1) (5 * r + 1); linarith
      have hc3 : (5 * r + 3) * (5 * N + 5 * r + 3).choose (5 * r + 3) =
          (5 * N + 5 * r + 3) * (5 * N + 5 * r + 2).choose (5 * r + 2) := by
        have := add_one_mul_choose_eq (5 * N + 5 * r + 2) (5 * r + 2); linarith
      have hc4 : (5 * r + 4) * (5 * N + 5 * r + 4).choose (5 * r + 4) =
          (5 * N + 5 * r + 4) * (5 * N + 5 * r + 3).choose (5 * r + 3) := by
        have := add_one_mul_choose_eq (5 * N + 5 * r + 3) (5 * r + 3); linarith
      have hc5 : (5 * r + 5) * (5 * N + 5 * r + 5).choose (5 * r + 5) =
          (5 * N + 5 * r + 5) * (5 * N + 5 * r + 4).choose (5 * r + 4) := by
        have := add_one_mul_choose_eq (5 * N + 5 * r + 4) (5 * r + 4); linarith
      rw [show 5 * N + 5 * (r + 1) = 5 * N + 5 * r + 5 by omega, show 5 * (r + 1) = 5 * r + 5 by omega]
      have hcomb :
          5 * ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) *
            (5 * N + 5 * r + 5).choose (5 * r + 5)) =
          5 * ((N + r + 1) * (5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) *
            (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r).choose (5 * r)) := by
        calc 5 * ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) *
              (5 * N + 5 * r + 5).choose (5 * r + 5))
            = (5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) *
                ((5 * r + 5) * (5 * N + 5 * r + 5).choose (5 * r + 5)) := by ring
          _ = (5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * N + 5 * r + 5) *
                ((5 * r + 4) * (5 * N + 5 * r + 4).choose (5 * r + 4)) := by rw [hc5]; ring
          _ = (5 * r + 1) * (5 * r + 2) * (5 * N + 5 * r + 4) * (5 * N + 5 * r + 5) *
                ((5 * r + 3) * (5 * N + 5 * r + 3).choose (5 * r + 3)) := by rw [hc4]; ring
          _ = (5 * r + 1) * (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r + 5) *
                ((5 * r + 2) * (5 * N + 5 * r + 2).choose (5 * r + 2)) := by rw [hc3]; ring
          _ = (5 * N + 5 * r + 2) * (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r + 5) *
                ((5 * r + 1) * (5 * N + 5 * r + 1).choose (5 * r + 1)) := by rw [hc2]; ring
          _ = (5 * N + 5 * r + 2) * (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r + 5) *
                ((5 * N + 5 * r + 1) * (5 * N + 5 * r).choose (5 * r)) := by rw [hc1]
          _ = 5 * ((N + r + 1) * (5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) *
                (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r).choose (5 * r)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5) hcomb
    have hstep2 : (r + 1) * (N + (r + 1)).choose (r + 1) = (N + r + 1) * (N + r).choose r := by
      have := add_one_mul_choose_eq (N + r) r
      rw [show N + (r + 1) = N + r + 1 by omega]; linarith
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (r + 1) * ((∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
            ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4)) *
            (5 * N + 5 * (r + 1)).choose (5 * (r + 1)))
        = (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
            ((5 * r + 1) * (5 * r + 2) * (5 * r + 3) * (5 * r + 4) * (r + 1) *
              (5 * N + 5 * (r + 1)).choose (5 * (r + 1))) := by ring
      _ = (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
            ((N + r + 1) * (5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) *
              (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) * (5 * N + 5 * r).choose (5 * r)) := by rw [hstep1]
      _ = (N + r + 1) * (5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) *
            (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) *
            ((∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) *
              (5 * N + 5 * r).choose (5 * r)) := by ring
      _ = (N + r + 1) * (5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) *
            (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4) *
            ((∏ a ∈ range r, (5 * N + 5 * a + 1) * (5 * N + 5 * a + 2) *
              (5 * N + 5 * a + 3) * (5 * N + 5 * a + 4)) * (N + r).choose r) := by rw [ih]
      _ = (∏ a ∈ range r, (5 * N + 5 * a + 1) * (5 * N + 5 * a + 2) *
              (5 * N + 5 * a + 3) * (5 * N + 5 * a + 4)) *
            ((5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) * (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4)) *
            ((N + r + 1) * (N + r).choose r) := by ring
      _ = (r + 1) * ((∏ a ∈ range r, (5 * N + 5 * a + 1) * (5 * N + 5 * a + 2) *
              (5 * N + 5 * a + 3) * (5 * N + 5 * a + 4)) *
            ((5 * N + 5 * r + 1) * (5 * N + 5 * r + 2) * (5 * N + 5 * r + 3) * (5 * N + 5 * r + 4)) *
            (N + (r + 1)).choose (r + 1)) := by rw [← hstep2]; ring

lemma one_two_five_mul_five_pow_eq_zero (m j : ℕ) (hj : 1 ≤ j) :
    (125 : ZMod (5 ^ (j + 2))) * ((m * 5 ^ (j - 1) : ℕ) : ZMod (5 ^ (j + 2))) = 0 := by
  have hdvd : 5 ^ (j + 2) ∣ 125 * (m * 5 ^ (j - 1)) := by
    have hpow : 5 ^ (j + 2) = 125 * 5 ^ (j - 1) := by
      rw [show j + 2 = (j - 1) + 3 by omega, pow_add]; ring
    rw [hpow]
    exact ⟨m, by ring⟩
  exact_mod_cast (ZMod.natCast_eq_zero_iff (125 * (m * 5 ^ (j - 1))) (5 ^ (j + 2))).mpr hdvd

lemma isUnit_prod_five_coprime (r e : ℕ) :
    IsUnit (∏ a ∈ range r,
      (((5 * a + 1 : ℕ) : ZMod (5 ^ e)) * ((5 * a + 2 : ℕ) : ZMod (5 ^ e)) *
       ((5 * a + 3 : ℕ) : ZMod (5 ^ e)) * ((5 * a + 4 : ℕ) : ZMod (5 ^ e)))) := by
  have hcop : Nat.Coprime
      (∏ a ∈ range r, (5 * a + 1) * (5 * a + 2) * (5 * a + 3) * (5 * a + 4)) (5 ^ e) := by
    refine Nat.Coprime.prod_left (fun a _ => ?_)
    have h1 : Nat.Coprime (5 * a + 1) 5 := by
      rw [Nat.coprime_comm]; exact Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)
    have h2 : Nat.Coprime (5 * a + 2) 5 := by
      rw [Nat.coprime_comm]; exact Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)
    have h3 : Nat.Coprime (5 * a + 3) 5 := by
      rw [Nat.coprime_comm]; exact Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)
    have h4 : Nat.Coprime (5 * a + 4) 5 := by
      rw [Nat.coprime_comm]; exact Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)
    exact (((h1.mul_left h2).mul_left h3).mul_left h4).pow_right e
  have h := (ZMod.isUnit_iff_coprime _ (5 ^ e)).mpr hcop
  simpa [Nat.cast_prod] using h

/-- Lemma 7(1): For `m ≥ 0`, `j ≥ 1`, and `r ≤ m * 5 ^ (j - 1)`,
$\binom{m \cdot 5^j}{5r} \equiv \binom{m \cdot 5^{j-1}}{r} \pmod{5^{j+2}}$. -/
theorem choose_mul_five_pow_mul_five_mod {m j r : ℕ} (hj : 1 ≤ j) (hr : r ≤ m * 5 ^ (j - 1)) :
    (((m * 5 ^ j).choose (5 * r) : ℕ) : ZMod (5 ^ (j + 2))) =
      (((m * 5 ^ (j - 1)).choose r : ℕ) : ZMod (5 ^ (j + 2))) := by
  set N := m * 5 ^ (j - 1)
  have h5N : 5 * N = m * 5 ^ j := by
    calc 5 * N = m * (5 ^ (j - 1) * 5) := by simp only [N]; ring
      _ = m * 5 ^ ((j - 1) + 1) := by rw [← pow_succ]
      _ = m * 5 ^ j := by rw [show (j - 1) + 1 = j by omega]
  rw [← h5N]
  have hprod := congrArg (Nat.cast (R := ZMod (5 ^ (j + 2)))) (prod_choose_five_mul N r hr)
  simp only [Nat.cast_mul, Nat.cast_prod] at hprod
  have hfac_eq :
      (∏ a ∈ range r,
        (((5 * N - 5 * a - 1 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * N - 5 * a - 2 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * N - 5 * a - 3 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * N - 5 * a - 4 : ℕ) : ZMod (5 ^ (j + 2))))) =
      ∏ a ∈ range r,
        (((5 * a + 1 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * a + 2 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * a + 3 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * a + 4 : ℕ) : ZMod (5 ^ (j + 2)))) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have har : a < r := Finset.mem_range.mp ha
    have hle1 : 5 * a + 1 ≤ 5 * N := by omega
    have hle2 : 5 * a + 2 ≤ 5 * N := by omega
    have hle3 : 5 * a + 3 ≤ 5 * N := by omega
    have hle4 : 5 * a + 4 ≤ 5 * N := by omega
    have h1 : ((5 * N - 5 * a - 1 : ℕ) : ZMod (5 ^ (j + 2))) =
        (5 * N : ZMod (5 ^ (j + 2))) - ((5 * a + 1 : ℕ) : ZMod (5 ^ (j + 2))) := by
      rw [show 5 * N - 5 * a - 1 = 5 * N - (5 * a + 1) by omega, Nat.cast_sub hle1]; push_cast; rfl
    have h2 : ((5 * N - 5 * a - 2 : ℕ) : ZMod (5 ^ (j + 2))) =
        (5 * N : ZMod (5 ^ (j + 2))) - ((5 * a + 2 : ℕ) : ZMod (5 ^ (j + 2))) := by
      rw [show 5 * N - 5 * a - 2 = 5 * N - (5 * a + 2) by omega, Nat.cast_sub hle2]; push_cast; rfl
    have h3 : ((5 * N - 5 * a - 3 : ℕ) : ZMod (5 ^ (j + 2))) =
        (5 * N : ZMod (5 ^ (j + 2))) - ((5 * a + 3 : ℕ) : ZMod (5 ^ (j + 2))) := by
      rw [show 5 * N - 5 * a - 3 = 5 * N - (5 * a + 3) by omega, Nat.cast_sub hle3]; push_cast; rfl
    have h4 : ((5 * N - 5 * a - 4 : ℕ) : ZMod (5 ^ (j + 2))) =
        (5 * N : ZMod (5 ^ (j + 2))) - ((5 * a + 4 : ℕ) : ZMod (5 ^ (j + 2))) := by
      rw [show 5 * N - 5 * a - 4 = 5 * N - (5 * a + 4) by omega, Nat.cast_sub hle4]; push_cast; rfl
    rw [h1, h2, h3, h4]
    have h125N : (125 : ZMod (5 ^ (j + 2))) * (N : ZMod (5 ^ (j + 2))) = 0 :=
      one_two_five_mul_five_pow_eq_zero m j hj
    push_cast
    set x := (a : ZMod (5 ^ (j + 2)))
    set t := (N : ZMod (5 ^ (j + 2)))
    linear_combination
      (-2 * (10 * x ^ 3 + 15 * x ^ 2 + 7 * x + 1) +
        t * (30 * x ^ 2 + 30 * x + 7) - 10 * t ^ 2 * (2 * x + 1) + 5 * t ^ 3) * h125N
  rw [hfac_eq] at hprod
  exact (isUnit_prod_five_coprime r (j + 2)).mul_left_cancel hprod

/-- Lemma 7(2): For `m ≥ 0`, `j ≥ 1`, and all `r ≥ 0`,
$\binom{m \cdot 5^j + 5r}{5r} \equiv \binom{m \cdot 5^{j-1} + r}{r} \pmod{5^{j+2}}$. -/
theorem choose_mul_five_pow_add_mul_five_mod {m j r : ℕ} (hj : 1 ≤ j) :
    (((m * 5 ^ j + 5 * r).choose (5 * r) : ℕ) : ZMod (5 ^ (j + 2))) =
      (((m * 5 ^ (j - 1) + r).choose r : ℕ) : ZMod (5 ^ (j + 2))) := by
  set N := m * 5 ^ (j - 1)
  have h5N : 5 * N = m * 5 ^ j := by
    calc 5 * N = m * (5 ^ (j - 1) * 5) := by simp only [N]; ring
      _ = m * 5 ^ ((j - 1) + 1) := by rw [← pow_succ]
      _ = m * 5 ^ j := by rw [show (j - 1) + 1 = j by omega]
  rw [← h5N]
  have hprod := congrArg (Nat.cast (R := ZMod (5 ^ (j + 2)))) (prod_choose_five_add_mul N r)
  simp only [Nat.cast_mul, Nat.cast_prod] at hprod
  have hfac_eq :
      (∏ a ∈ range r,
        (((5 * N + 5 * a + 1 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * N + 5 * a + 2 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * N + 5 * a + 3 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * N + 5 * a + 4 : ℕ) : ZMod (5 ^ (j + 2))))) =
      ∏ a ∈ range r,
        (((5 * a + 1 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * a + 2 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * a + 3 : ℕ) : ZMod (5 ^ (j + 2))) *
         ((5 * a + 4 : ℕ) : ZMod (5 ^ (j + 2)))) := by
    refine Finset.prod_congr rfl (fun a _ => ?_)
    have h125N : (125 : ZMod (5 ^ (j + 2))) * (N : ZMod (5 ^ (j + 2))) = 0 :=
      one_two_five_mul_five_pow_eq_zero m j hj
    push_cast
    set x := (a : ZMod (5 ^ (j + 2)))
    set t := (N : ZMod (5 ^ (j + 2)))
    linear_combination
      (2 * (10 * x ^ 3 + 15 * x ^ 2 + 7 * x + 1) +
        t * (30 * x ^ 2 + 30 * x + 7) + 10 * t ^ 2 * (2 * x + 1) + 5 * t ^ 3) * h125N
  rw [hfac_eq] at hprod
  exact (isUnit_prod_five_coprime r (j + 2)).mul_left_cancel hprod

lemma mul_five_pow_sum_mod_step {m j K : ℕ} (hj : 1 ≤ j) (hK1 : K ≤ 2 * j) (hK2 : K ≤ j + 2)
    (e : ℕ) :
    (∑ k ∈ range (m * 5 ^ j + 1), (((m * 5 ^ j).choose k : ℕ) : ZMod (5 ^ K)) ^ 2 *
      (((m * 5 ^ j + k).choose k : ℕ) : ZMod (5 ^ K)) ^ e) =
    ∑ r ∈ range (m * 5 ^ (j - 1) + 1), (((m * 5 ^ (j - 1)).choose r : ℕ) : ZMod (5 ^ K)) ^ 2 *
      (((m * 5 ^ (j - 1) + r).choose r : ℕ) : ZMod (5 ^ K)) ^ e := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (range (m * 5 ^ j + 1)) (fun k => 5 ∣ k)
    (fun k => (((m * 5 ^ j).choose k : ℕ) : ZMod (5 ^ K)) ^ 2 *
      (((m * 5 ^ j + k).choose k : ℕ) : ZMod (5 ^ K)) ^ e)).symm
  rw [hpart]
  have hnot_zero :
      ∑ k ∈ (range (m * 5 ^ j + 1)).filter (fun k => ¬ 5 ∣ k),
        (((m * 5 ^ j).choose k : ℕ) : ZMod (5 ^ K)) ^ 2 *
          (((m * 5 ^ j + k).choose k : ℕ) : ZMod (5 ^ K)) ^ e = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_nd : ¬ 5 ∣ k := (Finset.mem_filter.mp hk).2
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      exact hk_nd (hk0 ▸ dvd_zero 5)
    have hdvd : 5 ^ j ∣ (m * 5 ^ j).choose k := five_pow_dvd_mul_choose_of_not_dvd hk1 hk_nd
    have hK_dvd : 5 ^ K ∣ ((m * 5 ^ j).choose k) ^ 2 := by
      have hsq : (5 ^ j) ^ 2 ∣ ((m * 5 ^ j).choose k) ^ 2 := pow_dvd_pow_of_dvd hdvd 2
      have hK_le : 5 ^ K ∣ (5 ^ j) ^ 2 := by
        rw [← pow_mul]
        exact pow_dvd_pow 5 (by omega : K ≤ j * 2)
      exact dvd_trans hK_le hsq
    have hz : ((((m * 5 ^ j).choose k) ^ 2 : ℕ) : ZMod (5 ^ K)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (5 ^ K)).mpr hK_dvd
    push_cast at hz
    rw [hz, zero_mul]
  rw [hnot_zero, add_zero]
  have hK_dvd_pow : 5 ^ K ∣ 5 ^ (j + 2) := pow_dvd_pow 5 hK2
  have h5j : m * 5 ^ j = 5 * (m * 5 ^ (j - 1)) := by
    calc m * 5 ^ j = m * 5 ^ ((j - 1) + 1) := congrArg (fun t => m * 5 ^ t) (by omega)
      _ = 5 * (m * 5 ^ (j - 1)) := by rw [pow_succ]; ring
  refine Finset.sum_nbij' (fun k => k / 5) (fun r => 5 * r) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hle : k ≤ m * 5 ^ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    rw [Finset.mem_range]
    omega
  · intro r hr
    have hle : r ≤ m * 5 ^ (j - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right 5 r⟩
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro r _
    exact Nat.mul_div_right r (by omega)
  · intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hle : k ≤ m * 5 ^ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hk5 : k = 5 * (k / 5) := (Nat.mul_div_cancel' hmem.2).symm
    have hr_le : k / 5 ≤ m * 5 ^ (j - 1) := by omega
    conv_lhs => rw [hk5]
    have hc1 := congrArg (ZMod.castHom hK_dvd_pow (ZMod (5 ^ K)))
      (choose_mul_five_pow_mul_five_mod (m := m) (j := j) (r := k / 5) hj hr_le)
    have hc2 := congrArg (ZMod.castHom hK_dvd_pow (ZMod (5 ^ K)))
      (choose_mul_five_pow_add_mul_five_mod (m := m) (j := j) (r := k / 5) hj)
    simp only [map_natCast] at hc1 hc2
    rw [hc1, hc2]

/-- Stabilization step for $A(m \cdot 5^j) \pmod{5^{\min(2j, j+2)}}$ for all $j \ge 1$. -/
theorem aperyA_mul_five_pow_mod_step {m j : ℕ} (hj : 1 ≤ j) :
    (aperyA (m * 5 ^ j) : ZMod (5 ^ min (2 * j) (j + 2))) =
      (aperyA (m * 5 ^ (j - 1)) : ZMod (5 ^ min (2 * j) (j + 2))) := by
  have hstep := mul_five_pow_sum_mod_step (m := m) (j := j) (K := min (2 * j) (j + 2))
    hj (min_le_left _ _) (min_le_right _ _) 2
  unfold aperyA
  push_cast
  exact hstep

/-- Stabilization step for $B(m \cdot 5^j) \pmod{5^{\min(2j, j+2)}}$ for all $j \ge 1$. -/
theorem aperyB_mul_five_pow_mod_step {m j : ℕ} (hj : 1 ≤ j) :
    (aperyB (m * 5 ^ j) : ZMod (5 ^ min (2 * j) (j + 2))) =
      (aperyB (m * 5 ^ (j - 1)) : ZMod (5 ^ min (2 * j) (j + 2))) := by
  have hstep := mul_five_pow_sum_mod_step (m := m) (j := j) (K := min (2 * j) (j + 2))
    hj (min_le_left _ _) (min_le_right _ _) 1
  unfold aperyB
  push_cast
  simpa [pow_one] using hstep

/-- Fixed-modulus stabilization $\bmod 5^4$ for all $j \ge 1$: $A(m \cdot 5^j) \equiv A(m \cdot 5) \pmod{5^4}$. -/
theorem aperyA_mul_five_pow_mod_5p4 {m j : ℕ} (hj : 1 ≤ j) :
    (aperyA (m * 5 ^ j) : ZMod (5 ^ 4)) = (aperyA (m * 5) : ZMod (5 ^ 4)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp
    | succ k =>
      have hk : 4 ≤ min (2 * (k + 2)) ((k + 2) + 2) := by omega
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow 5 hk) (ZMod (5 ^ 4)))
        (aperyA_mul_five_pow_mod_step (m := m) (j := k + 2) (by omega))
      simp only [map_natCast] at hcast
      rw [hcast]
      exact ih (by omega)

/-- Fixed-modulus stabilization $\bmod 5^4$ for all $j \ge 1$: $B(m \cdot 5^j) \equiv B(m \cdot 5) \pmod{5^4}$. -/
theorem aperyB_mul_five_pow_mod_5p4 {m j : ℕ} (hj : 1 ≤ j) :
    (aperyB (m * 5 ^ j) : ZMod (5 ^ 4)) = (aperyB (m * 5) : ZMod (5 ^ 4)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp
    | succ k =>
      have hk : 4 ≤ min (2 * (k + 2)) ((k + 2) + 2) := by omega
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow 5 hk) (ZMod (5 ^ 4)))
        (aperyB_mul_five_pow_mod_step (m := m) (j := k + 2) (by omega))
      simp only [map_natCast] at hcast
      rw [hcast]
      exact ih (by omega)

/-- Fixed-modulus stabilization $\bmod 5^5$ for all $j \ge 2$: $A(m \cdot 5^j) \equiv A(m \cdot 5^2) \pmod{5^5}$. -/
theorem aperyA_mul_five_pow_mod_5p5 {m j : ℕ} (hj : 2 ≤ j) :
    (aperyA (m * 5 ^ j) : ZMod (5 ^ 5)) = (aperyA (m * 5 ^ 2) : ZMod (5 ^ 5)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hk : 5 ≤ min (2 * (k' + 3)) ((k' + 3) + 2) := by omega
        have hcast := congrArg (ZMod.castHom (pow_dvd_pow 5 hk) (ZMod (5 ^ 5)))
          (aperyA_mul_five_pow_mod_step (m := m) (j := k' + 3) (by omega))
        simp only [map_natCast] at hcast
        rw [hcast]
        exact ih (by omega)

/-- Fixed-modulus stabilization $\bmod 5^5$ for all $j \ge 2$: $B(m \cdot 5^j) \equiv B(m \cdot 5^2) \pmod{5^5}$. -/
theorem aperyB_mul_five_pow_mod_5p5 {m j : ℕ} (hj : 2 ≤ j) :
    (aperyB (m * 5 ^ j) : ZMod (5 ^ 5)) = (aperyB (m * 5 ^ 2) : ZMod (5 ^ 5)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hk : 5 ≤ min (2 * (k' + 3)) ((k' + 3) + 2) := by omega
        have hcast := congrArg (ZMod.castHom (pow_dvd_pow 5 hk) (ZMod (5 ^ 5)))
          (aperyB_mul_five_pow_mod_step (m := m) (j := k' + 3) (by omega))
        simp only [map_natCast] at hcast
        rw [hcast]
        exact ih (by omega)

/-- Fixed-modulus stabilization $\bmod 5^9$ for all $j \ge 6$: $A(m \cdot 5^j) \equiv A(m \cdot 5^6) \pmod{5^9}$. -/
theorem aperyA_mul_five_pow_mod_5p9 {m j : ℕ} (hj : 6 ≤ j) :
    (aperyA (m * 5 ^ j) : ZMod (5 ^ 9)) = (aperyA (m * 5 ^ 6) : ZMod (5 ^ 9)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj6 : j = 5
    · subst hj6; rfl
    · have hk : 9 ≤ min (2 * (j + 1)) ((j + 1) + 2) := by omega
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow 5 hk) (ZMod (5 ^ 9)))
        (aperyA_mul_five_pow_mod_step (m := m) (j := j + 1) (by omega))
      simp only [map_natCast] at hcast
      rw [hcast]
      exact ih (by omega)

/-- Fixed-modulus stabilization $\bmod 5^9$ for all $j \ge 6$: $B(m \cdot 5^j) \equiv B(m \cdot 5^6) \pmod{5^9}$. -/
theorem aperyB_mul_five_pow_mod_5p9 {m j : ℕ} (hj : 6 ≤ j) :
    (aperyB (m * 5 ^ j) : ZMod (5 ^ 9)) = (aperyB (m * 5 ^ 6) : ZMod (5 ^ 9)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj6 : j = 5
    · subst hj6; rfl
    · have hk : 9 ≤ min (2 * (j + 1)) ((j + 1) + 2) := by omega
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow 5 hk) (ZMod (5 ^ 9)))
        (aperyB_mul_five_pow_mod_step (m := m) (j := j + 1) (by omega))
      simp only [map_natCast] at hcast
      rw [hcast]
      exact ih (by omega)

end Lemma7GeneralFiveAdic

section Theorem4Characterization

/-- The 58-element surviving set $S_{58} \subset \mathbb{N}^2$ for OEIS A357567 Conjecture 4:
`S58 i j ↔ (3^i * 5^j)^5 ∣ u(3^i * 5^j)` (proved unconditionally on `i ≤ 9 ∨ j ≤ 6`). -/
def S58 (i j : ℕ) : Prop :=
  (i = 0 ∧ j ≤ 6) ∨ (1 ≤ i ∧ i ≤ 8 ∧ j ≤ 5) ∨ (i = 9 ∧ j ≤ 2)

/-- Exact finite modular base-case certificate verified deterministically in `verify.py`
(maximum index `n = 98415 = 3^9 * 5`). -/
structure FiniteBaseCertificate : Prop where
  aperyA_15_mod_81 : (aperyA 15 : ZMod 81) = 23
  aperyB_15_mod_81 : (aperyB 15 : ZMod 81) = 48
  aperyA_45_mod_81 : (aperyA 45 : ZMod 81) = 23
  aperyB_45_mod_81 : (aperyB 45 : ZMod 81) = 48
  aperyA_75_mod_81 : (aperyA 75 : ZMod 81) = 50
  aperyB_75_mod_81 : (aperyB 75 : ZMod 81) = 6
  aperyA_225_mod_81 : (aperyA 225 : ZMod 81) = 50
  aperyB_225_mod_81 : (aperyB 225 : ZMod 81) = 6
  three_dvd_aperyB_5p : ∀ j ≤ 2, 3 ∣ aperyB (5 ^ j)
  nine_dvd_aperyB_5p : ∀ j ∈ ({3, 4, 5, 6} : Finset ℕ), 9 ∣ aperyB (5 ^ j)
  five_pow_val33_base : ∀ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
    ((5 : ℤ) ^ 33 ∣ uA357567 (5 ^ j)) ∧ ¬ ((5 : ℤ) ^ 34 ∣ uA357567 (5 ^ j))
  five_pow_6_mod_5p9 : (aperyA (5 ^ 6) : ZMod (5 ^ 9)) = 303380 ∧
    (aperyB (5 ^ 6) : ZMod (5 ^ 9)) = 245628
  col_unit_five_dvd_A : ∀ i ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ),
    5 ∣ aperyA (3 ^ i * 5)
  col_unit_u_not_5p26 : ∀ i ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ),
    5 ∣ aperyA (3 ^ i * 5) ∧
    (∀ a : ℕ, aperyA (3 ^ i * 5) = 5 * a →
      ¬ ((5 : ℤ) ∣ ((3 : ℤ) ^ 42 * (a : ℤ) ^ 25 - (aperyB (3 ^ i * 5) : ℤ) ^ 42)))
  col_2_6_j1_val29 : ∀ i ∈ ({2, 6} : Finset ℕ),
    ((5 : ℤ) ^ 25 ∣ uA357567 (3 ^ i * 5)) ∧ ¬ ((5 : ℤ) ^ 30 ∣ uA357567 (3 ^ i * 5))
  col_2_6_j2_mod_5p5 : ∀ i ∈ ({2, 6} : Finset ℕ),
    5 ∣ aperyA (3 ^ i * 25) ∧
    (∀ a : ℕ, aperyA (3 ^ i * 25) = 5 * a →
      ¬ ((5 : ℤ) ^ 5 ∣ ((3 : ℤ) ^ 42 * (a : ℤ) ^ 25 - (aperyB (3 ^ i * 25) : ℤ) ^ 42)))

/-- Helper: if $A(n) \equiv a_0 \pmod{81}$ and $B(n) \equiv b_0 \pmod{81}$ with
$3 \mid b_0$ and $a_0^{25} - 5^{25} (b_0 / 3)^{42} \equiv 27 \text{ or } 54 \pmod{81}$,
then $3^{45} \mid u(n)$ and $3^{46} \nmid u(n)$. -/
lemma uA357567_val45_of_mod_81 {n a0 b0 : ℕ}
    (hA81 : (aperyA n : ZMod 81) = (a0 : ZMod 81))
    (hB81 : (aperyB n : ZMod 81) = (b0 : ZMod 81))
    (hb0_dvd : 3 ∣ b0)
    (hw_nz : ((a0 : ZMod 81) ^ 25 - (5 : ZMod 81) ^ 25 * ((b0 / 3 : ℕ) : ZMod 81) ^ 42) = 27 ∨
             ((a0 : ZMod 81) ^ 25 - (5 : ZMod 81) ^ 25 * ((b0 / 3 : ℕ) : ZMod 81) ^ 42) = 54) :
    ((3 : ℤ) ^ 45 ∣ uA357567 n) ∧ ¬ ((3 : ℤ) ^ 46 ∣ uA357567 n) := by
  have hB_mod : aperyB n % 81 = b0 % 81 := by
    have h1 := congrArg ZMod.val hB81
    simpa [ZMod.val_natCast] using h1
  have h3_dvd_B : 3 ∣ aperyB n := by omega
  set b : ℕ := aperyB n / 3
  have hb_eq : aperyB n = 3 * b := (Nat.mul_div_cancel' h3_dvd_B).symm
  have hb_mod27 : b % 27 = (b0 / 3) % 27 := by omega
  have hb_cube_mod81 : ((b : ZMod 81) ^ 3) = ((b0 / 3 : ℕ) : ZMod 81) ^ 3 := by
    have hq : ∃ t : ℤ, (b : ℤ) = ((b0 / 3 : ℕ) : ℤ) + 27 * t := ⟨((b : ℤ) - ((b0 / 3 : ℕ) : ℤ)) / 27, by omega⟩
    rcases hq with ⟨t, ht⟩
    set y : ZMod 81 := ((b0 / 3 : ℕ) : ZMod 81)
    have hcast : (b : ZMod 81) = y + 27 * (t : ZMod 81) := by
      have h := congrArg (Int.cast (R := ZMod 81)) ht
      rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
      exact h
    rw [hcast]
    have h81_zero : (81 : ZMod 81) = 0 := ZMod.natCast_self 81
    set tz := (t : ZMod 81)
    linear_combination (y ^ 2 * tz + 27 * y * tz ^ 2 + 243 * tz ^ 3) * h81_zero
  set w : ℤ := (aperyA n : ℤ) ^ 25 - (5 : ℤ) ^ 25 * (b : ℤ) ^ 42
  have hu_factor : uA357567 n = (3 : ℤ) ^ 42 * w := by
    unfold uA357567
    rw [hb_eq]
    push_cast
    simp only [w]
    ring
  have hw_mod81 : (w : ZMod 81) = 27 ∨ (w : ZMod 81) = 54 := by
    have heq : (w : ZMod 81) =
        (a0 : ZMod 81) ^ 25 - (5 : ZMod 81) ^ 25 * ((b0 / 3 : ℕ) : ZMod 81) ^ 42 := by
      simp only [w]
      push_cast
      rw [hA81, show (b : ZMod 81) ^ 42 = ((b : ZMod 81) ^ 3) ^ 14 by ring, hb_cube_mod81]
      ring
    rw [heq]
    exact hw_nz
  have h27_dvd_w : (27 : ℤ) ∣ w := by
    have hcast : ZMod.castHom (by norm_num : 27 ∣ 81) (ZMod 27) (w : ZMod 81) = 0 := by
      rcases hw_mod81 with h | h <;> rw [h] <;> decide
    have hw27 : (w : ZMod 27) = 0 := by simpa [map_intCast] using hcast
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd w 27).mp hw27
  have h81_ndvd_w : ¬ ((81 : ℤ) ∣ w) := by
    intro h
    have hw0 : (w : ZMod 81) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 81).mpr h
    rcases hw_mod81 with h27 | h54
    · rw [h27] at hw0; exact absurd hw0 (by decide)
    · rw [h54] at hw0; exact absurd hw0 (by decide)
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
    calc (3 : ℤ) ^ 42 * w = uA357567 n := hu_factor.symm
      _ = (3 : ℤ) ^ 46 * q := hq
      _ = (3 : ℤ) ^ 42 * (81 * q) := by ring

/-- Exact 3-adic valuation $v_3(u(3^i \cdot 5^j)) = 45$ for all $i \ge 1$ and $j \in \{0, 1, 2\}$. -/
theorem uA357567_three_pow_mul_five_val45 (hcert : FiniteBaseCertificate)
    {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ 2) :
    ((3 : ℤ) ^ 45 ∣ uA357567 (3 ^ i * 5 ^ j)) ∧ ¬ ((3 : ℤ) ^ 46 ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  interval_cases j
  · simpa using uA357567_three_pow_valuation i hi
  · -- j = 1
    have hA_stab : ∀ k ≥ 1, (aperyA (5 * 3 ^ k) : ZMod 81) = 23 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          rw [show 5 * 3 ^ 1 = 15 by norm_num]
          exact hcert.aperyA_15_mod_81
        · rw [show 5 * 3 ^ 2 = 45 by norm_num]
          exact hcert.aperyA_45_mod_81
        · rw [aperyA_mul_three_pow_mod_81 (m := 5) (i := k) (by omega)]
          exact ih (k - 1) (by omega) (by omega)
    have hB_stab : ∀ k ≥ 1, (aperyB (5 * 3 ^ k) : ZMod 81) = 48 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          rw [show 5 * 3 ^ 1 = 15 by norm_num]
          exact hcert.aperyB_15_mod_81
        · rw [show 5 * 3 ^ 2 = 45 by norm_num]
          exact hcert.aperyB_45_mod_81
        · rw [aperyB_mul_three_pow_mod_81 (m := 5) (i := k) (by omega)]
          exact ih (k - 1) (by omega) (by omega)
    have hA81 : (aperyA (3 ^ i * 5 ^ 1) : ZMod 81) = (23 : ZMod 81) := by
      rw [pow_one, mul_comm]; exact hA_stab i hi
    have hB81 : (aperyB (3 ^ i * 5 ^ 1) : ZMod 81) = (48 : ZMod 81) := by
      rw [pow_one, mul_comm]; exact hB_stab i hi
    have hw54 : ((23 : ZMod 81) ^ 25 - (5 : ZMod 81) ^ 25 * ((48 / 3 : ℕ) : ZMod 81) ^ 42) = 54 := by
      have h1 : (23 : ZMod 81) ^ 25 = 32 := by norm_cast
      have h2 : (5 : ZMod 81) ^ 25 = 68 := by norm_cast
      have h3 : ((48 / 3 : ℕ) : ZMod 81) ^ 42 = 64 := by
        rw [show (48 / 3 : ℕ) = 16 by norm_num]
        norm_cast
      rw [h1, h2, h3]
      have h81 : (81 : ZMod 81) = 0 := ZMod.natCast_self 81
      linear_combination -54 * h81
    exact uA357567_val45_of_mod_81 hA81 hB81 (by norm_num) (Or.inr hw54)
  · -- j = 2
    have hA_stab : ∀ k ≥ 1, (aperyA (25 * 3 ^ k) : ZMod 81) = 50 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          rw [show 25 * 3 ^ 1 = 75 by norm_num]
          exact hcert.aperyA_75_mod_81
        · rw [show 25 * 3 ^ 2 = 225 by norm_num]
          exact hcert.aperyA_225_mod_81
        · rw [aperyA_mul_three_pow_mod_81 (m := 25) (i := k) (by omega)]
          exact ih (k - 1) (by omega) (by omega)
    have hB_stab : ∀ k ≥ 1, (aperyB (25 * 3 ^ k) : ZMod 81) = 6 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          rw [show 25 * 3 ^ 1 = 75 by norm_num]
          exact hcert.aperyB_75_mod_81
        · rw [show 25 * 3 ^ 2 = 225 by norm_num]
          exact hcert.aperyB_225_mod_81
        · rw [aperyB_mul_three_pow_mod_81 (m := 25) (i := k) (by omega)]
          exact ih (k - 1) (by omega) (by omega)
    have hA81 : (aperyA (3 ^ i * 5 ^ 2) : ZMod 81) = (50 : ZMod 81) := by
      rw [show 5 ^ 2 = 25 by norm_num, mul_comm]; exact hA_stab i hi
    have hB81 : (aperyB (3 ^ i * 5 ^ 2) : ZMod 81) = (6 : ZMod 81) := by
      rw [show 5 ^ 2 = 25 by norm_num, mul_comm]; exact hB_stab i hi
    have hw54 : ((50 : ZMod 81) ^ 25 - (5 : ZMod 81) ^ 25 * ((6 / 3 : ℕ) : ZMod 81) ^ 42) = 54 := by
      have h1 : (50 : ZMod 81) ^ 25 = 59 := by norm_cast
      have h2 : (5 : ZMod 81) ^ 25 = 68 := by norm_cast
      have h3 : ((6 / 3 : ℕ) : ZMod 81) ^ 42 = 37 := by
        rw [show (6 / 3 : ℕ) = 2 by norm_num]
        norm_cast
      rw [h1, h2, h3]
      have h81 : (81 : ZMod 81) = 0 := ZMod.natCast_self 81
      linear_combination -31 * h81
    exact uA357567_val45_of_mod_81 hA81 hB81 (by norm_num) (Or.inr hw54)

/-- Unconditional 3-adic valuation $v_3(u(3^i 5^j)) = 42$ whenever $9 \mid B(5^j)$
(in particular for $j \in \{3, 4, 5, 6\}$ and all $i \ge 0$). -/
theorem uA357567_three_pow_mul_five_val42_of_nine_dvd {j : ℕ} (hb9 : 9 ∣ aperyB (5 ^ j)) (i : ℕ) :
    ((3 : ℤ) ^ 42 ∣ uA357567 (3 ^ i * 5 ^ j)) ∧ ¬ ((3 : ℤ) ^ 43 ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  have hB9 : (aperyB (5 ^ j * 3 ^ i) : ZMod 9) = 0 := by
    rw [aperyB_mul_three_pow_mod_9 (5 ^ j) i]
    exact (ZMod.natCast_eq_zero_iff (aperyB (5 ^ j)) 9).mpr hb9
  have h9_dvd : 9 ∣ aperyB (3 ^ i * 5 ^ j) := by
    rw [mul_comm]
    exact (ZMod.natCast_eq_zero_iff (aperyB (5 ^ j * 3 ^ i)) 9).mp hB9
  have h3_ndvd_A : ¬ (3 ∣ aperyA (3 ^ i * 5 ^ j)) := not_three_dvd_aperyA (3 ^ i * 5 ^ j)
  have h43_B : (3 : ℤ) ^ 43 ∣ (5 : ℤ) ^ 25 * (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42 := by
    rcases h9_dvd with ⟨b, hb⟩
    refine ⟨(5 : ℤ) ^ 25 * (3 : ℤ) ^ 41 * (b : ℤ) ^ 42, ?_⟩
    rw [hb]; push_cast; ring
  have h42_B : (3 : ℤ) ^ 42 ∣ (5 : ℤ) ^ 25 * (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42 := by
    rcases h43_B with ⟨q, hq⟩
    refine ⟨3 * q, ?_⟩
    rw [hq]; ring
  constructor
  · unfold uA357567
    exact dvd_sub (dvd_mul_right ((3 : ℤ) ^ 42) _) h42_B
  · intro h43
    have h43_A : (3 : ℤ) ^ 43 ∣ (3 : ℤ) ^ 42 * (aperyA (3 ^ i * 5 ^ j) : ℤ) ^ 25 := by
      have hu : (3 : ℤ) ^ 42 * (aperyA (3 ^ i * 5 ^ j) : ℤ) ^ 25 =
          uA357567 (3 ^ i * 5 ^ j) + (5 : ℤ) ^ 25 * (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42 := by
        unfold uA357567; ring
      rw [hu]
      exact dvd_add h43 h43_B
    have h3_dvd_Apow : 3 ∣ (aperyA (3 ^ i * 5 ^ j)) ^ 25 := by
      rcases h43_A with ⟨q, hq⟩
      have h3_dvd_Apow_z : (3 : ℤ) ∣ (aperyA (3 ^ i * 5 ^ j) : ℤ) ^ 25 := by
        refine ⟨q, ?_⟩
        have h42_ne : (3 : ℤ) ^ 42 ≠ 0 := by positivity
        apply mul_left_cancel₀ h42_ne
        calc (3 : ℤ) ^ 42 * (aperyA (3 ^ i * 5 ^ j) : ℤ) ^ 25 = (3 : ℤ) ^ 43 * q := hq
          _ = (3 : ℤ) ^ 42 * (3 * q) := by ring
      exact_mod_cast h3_dvd_Apow_z
    exact h3_ndvd_A (Nat.prime_three.dvd_of_dvd_pow h3_dvd_Apow)

/-- Unconditional 3-adic valuation $v_3(u(3^i 5^j)) = 0$ whenever $3 \nmid B(5^j)$
(all $i \ge 0$). -/
theorem uA357567_three_pow_mul_five_val0_of_not_three_dvd {j : ℕ} (hb3 : ¬ (3 ∣ aperyB (5 ^ j)))
    (i : ℕ) : ¬ ((3 : ℤ) ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  have hB9 : (aperyB (5 ^ j * 3 ^ i) : ZMod 9) = (aperyB (5 ^ j) : ZMod 9) :=
    aperyB_mul_three_pow_mod_9 (5 ^ j) i
  have hB3 : (aperyB (3 ^ i * 5 ^ j) : ZMod 3) = (aperyB (5 ^ j) : ZMod 3) := by
    have hc := congrArg (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)) hB9
    simpa [mul_comm, map_natCast] using hc
  have hnd : ¬ (3 ∣ aperyB (3 ^ i * 5 ^ j)) := by
    intro hd
    apply hb3
    have hz : (aperyB (3 ^ i * 5 ^ j) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr hd
    rw [hB3] at hz
    exact (ZMod.natCast_eq_zero_iff _ 3).mp hz
  intro h3u
  have h3_dvd_prod : (3 : ℤ) ∣ (5 : ℤ) ^ 25 * (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42 := by
    have hprod_eq : (5 : ℤ) ^ 25 * (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42 =
        (3 : ℤ) ^ 42 * (aperyA (3 ^ i * 5 ^ j) : ℤ) ^ 25 - uA357567 (3 ^ i * 5 ^ j) := by
      unfold uA357567; ring
    rw [hprod_eq]
    exact dvd_sub (dvd_mul_of_dvd_left ⟨(3 : ℤ) ^ 41, by ring⟩ _) h3u
  have h3_dvd_prod_nat : 3 ∣ 5 ^ 25 * (aperyB (3 ^ i * 5 ^ j)) ^ 42 := by
    exact_mod_cast h3_dvd_prod
  have hcop : Nat.Coprime 3 (5 ^ 25) := (by decide : Nat.Coprime 3 5).pow_right 25
  have h3_dvd_Bpow : 3 ∣ (aperyB (3 ^ i * 5 ^ j)) ^ 42 := hcop.dvd_of_dvd_mul_left h3_dvd_prod_nat
  exact hnd (Nat.prime_three.dvd_of_dvd_pow h3_dvd_Bpow)

/-- Exact 5-adic valuation $v_5(u(5^j)) = 33$ for all $j \ge 1$. -/
theorem uA357567_five_pow_val33 (hcert : FiniteBaseCertificate) {j : ℕ} (hj : 1 ≤ j) :
    ((5 : ℤ) ^ 33 ∣ uA357567 (5 ^ j)) ∧ ¬ ((5 : ℤ) ^ 34 ∣ uA357567 (5 ^ j)) := by
  by_cases hj5 : j ≤ 5
  · exact hcert.five_pow_val33_base j (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  · have hj6 : 6 ≤ j := by omega
    have hA : (aperyA (5 ^ j) : ZMod (5 ^ 9)) = 303380 := by
      have h1 := aperyA_mul_five_pow_mod_5p9 (m := 1) hj6
      rw [one_mul] at h1
      exact h1.trans hcert.five_pow_6_mod_5p9.1
    have hB : (aperyB (5 ^ j) : ZMod (5 ^ 9)) = 245628 := by
      have h1 := aperyB_mul_five_pow_mod_5p9 (m := 1) hj6
      rw [one_mul] at h1
      exact h1.trans hcert.five_pow_6_mod_5p9.2
    have hA_mod : aperyA (5 ^ j) % (5 ^ 9) = 303380 := by
      have h1 : ((aperyA (5 ^ j) : ℕ) : ZMod (5 ^ 9)).val = ((303380 : ℕ) : ZMod (5 ^ 9)).val :=
        congrArg ZMod.val hA
      have hval : ((303380 : ℕ) : ZMod (5 ^ 9)).val = 303380 := by
        rw [ZMod.val_natCast]; norm_num
      rw [ZMod.val_natCast, hval] at h1
      exact h1
    have h5_dvd_A : 5 ∣ aperyA (5 ^ j) := by omega
    set a : ℕ := aperyA (5 ^ j) / 5
    have ha_eq : aperyA (5 ^ j) = 5 * a := (Nat.mul_div_cancel' h5_dvd_A).symm
    have ha_mod : a % (5 ^ 8) = 60676 := by omega
    have ha_pow5 : ((a : ZMod (5 ^ 9)) ^ 5) = (60676 : ZMod (5 ^ 9)) ^ 5 := by
      have hq : ∃ t : ℕ, a = 60676 + 5 ^ 8 * t := ⟨a / 5 ^ 8, by omega⟩
      rcases hq with ⟨t, ht⟩
      have hcast : (a : ZMod (5 ^ 9)) = 60676 + (5 : ZMod (5 ^ 9)) ^ 8 * (t : ZMod (5 ^ 9)) := by
        have h := congrArg (Nat.cast (R := ZMod (5 ^ 9))) ht
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
        exact h
      rw [hcast]
      have h59 : (5 : ZMod (5 ^ 9)) ^ 9 = 0 := by
        exact_mod_cast ZMod.natCast_self (5 ^ 9)
      set y := (60676 : ZMod (5 ^ 9))
      set tz := (t : ZMod (5 ^ 9))
      linear_combination
        (y ^ 4 * tz + 2 * 5 ^ 8 * y ^ 3 * tz ^ 2 + 2 * 5 ^ 16 * y ^ 2 * tz ^ 3 +
          5 ^ 24 * y * tz ^ 4 + 5 ^ 31 * tz ^ 5) * h59
    set w : ℤ := (3 : ℤ) ^ 42 * (a : ℤ) ^ 25 - (aperyB (5 ^ j) : ℤ) ^ 42
    have hu_factor : uA357567 (5 ^ j) = (5 : ℤ) ^ 25 * w := by
      unfold uA357567
      rw [ha_eq]
      push_cast
      simp only [w]
      ring
    have hw_mod : (w : ZMod (5 ^ 9)) = (3 : ZMod (5 ^ 9)) ^ 42 * (60676 : ZMod (5 ^ 9)) ^ 25 -
        (245628 : ZMod (5 ^ 9)) ^ 42 := by
      simp only [w]
      push_cast
      rw [hB, show (a : ZMod (5 ^ 9)) ^ 25 = ((a : ZMod (5 ^ 9)) ^ 5) ^ 5 by ring, ha_pow5]
      ring
    have hmod_nat : ∀ x y : ℕ, x % 5 ^ 9 = y → (x : ZMod (5 ^ 9)) = (y : ZMod (5 ^ 9)) := by
      intro x y hxy
      rw [← ZMod.natCast_mod x (5 ^ 9), hxy]
    have h3_42 : (3 : ZMod (5 ^ 9)) ^ 42 = 640459 := by
      have h8 : (3 : ZMod (5 ^ 9)) ^ 8 = 6561 := by
        exact_mod_cast hmod_nat (3 ^ 8) 6561 (by norm_num)
      have h16 : (3 : ZMod (5 ^ 9)) ^ 16 = 77971 := by
        rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, h8]
        exact_mod_cast hmod_nat (6561 * 6561) 77971 (by norm_num)
      have h32 : (3 : ZMod (5 ^ 9)) ^ 32 = 1351841 := by
        rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, h16]
        exact_mod_cast hmod_nat (77971 * 77971) 1351841 (by norm_num)
      rw [show (42 : ℕ) = 32 + 8 + 2 by norm_num, pow_add, pow_add, h32, h8]
      have h40 : (1351841 : ZMod (5 ^ 9)) * 6561 = 288176 := by
        exact_mod_cast hmod_nat (1351841 * 6561) 288176 (by norm_num)
      rw [h40]
      exact_mod_cast hmod_nat (288176 * 3 ^ 2) 640459 (by norm_num)
    have ha_25 : (60676 : ZMod (5 ^ 9)) ^ 25 = 1095001 := by
      have h2 : (60676 : ZMod (5 ^ 9)) ^ 2 = 1889476 := by
        exact_mod_cast hmod_nat (60676 * 60676) 1889476 (by norm_num)
      have h4 : (60676 : ZMod (5 ^ 9)) ^ 4 = 413951 := by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, h2]
        exact_mod_cast hmod_nat (1889476 * 1889476) 413951 (by norm_num)
      have h8 : (60676 : ZMod (5 ^ 9)) ^ 8 = 1914776 := by
        rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, h4]
        exact_mod_cast hmod_nat (413951 * 413951) 1914776 (by norm_num)
      have h16 : (60676 : ZMod (5 ^ 9)) ^ 16 = 1895801 := by
        rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, h8]
        exact_mod_cast hmod_nat (1914776 * 1914776) 1895801 (by norm_num)
      rw [show (25 : ℕ) = 16 + 8 + 1 by norm_num, pow_add, pow_add, pow_one, h16, h8]
      have h24 : (1895801 : ZMod (5 ^ 9)) * 1914776 = 1052451 := by
        exact_mod_cast hmod_nat (1895801 * 1914776) 1052451 (by norm_num)
      rw [h24]
      exact_mod_cast hmod_nat (1052451 * 60676) 1095001 (by norm_num)
    have hB_42 : (245628 : ZMod (5 ^ 9)) ^ 42 = 1682959 := by
      have h2 : (245628 : ZMod (5 ^ 9)) ^ 2 = 1083134 := by
        exact_mod_cast hmod_nat (245628 * 245628) 1083134 (by norm_num)
      have h4 : (245628 : ZMod (5 ^ 9)) ^ 4 = 1527581 := by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, h2]
        exact_mod_cast hmod_nat (1083134 * 1083134) 1527581 (by norm_num)
      have h8 : (245628 : ZMod (5 ^ 9)) ^ 8 = 1758436 := by
        rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, h4]
        exact_mod_cast hmod_nat (1527581 * 1527581) 1758436 (by norm_num)
      have h16 : (245628 : ZMod (5 ^ 9)) ^ 16 = 1462971 := by
        rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add, h8]
        exact_mod_cast hmod_nat (1758436 * 1758436) 1462971 (by norm_num)
      have h32 : (245628 : ZMod (5 ^ 9)) ^ 32 = 943716 := by
        rw [show (32 : ℕ) = 16 + 16 by norm_num, pow_add, h16]
        exact_mod_cast hmod_nat (1462971 * 1462971) 943716 (by norm_num)
      rw [show (42 : ℕ) = 32 + 8 + 2 by norm_num, pow_add, pow_add, h32, h8, h2]
      have h40 : (943716 : ZMod (5 ^ 9)) * 1758436 = 1297551 := by
        exact_mod_cast hmod_nat (943716 * 1758436) 1297551 (by norm_num)
      rw [h40]
      exact_mod_cast hmod_nat (1297551 * 1083134) 1682959 (by norm_num)
    have hw_val : (w : ZMod (5 ^ 9)) = 781250 := by
      rw [hw_mod, h3_42, ha_25, hB_42]
      have hmul : (640459 : ZMod (5 ^ 9)) * 1095001 = 511084 := by
        exact_mod_cast hmod_nat (640459 * 1095001) 511084 (by norm_num)
      rw [hmul]
      have h59 : (5 ^ 9 : ZMod (5 ^ 9)) = 0 := by exact_mod_cast ZMod.natCast_self (5 ^ 9)
      linear_combination -h59
    have h5p8_dvd_w : (5 : ℤ) ^ 8 ∣ w := by
      have hcast : ZMod.castHom (by norm_num : 5 ^ 8 ∣ 5 ^ 9) (ZMod (5 ^ 8)) (w : ZMod (5 ^ 9)) = 0 := by
        rw [hw_val]
        simp only [map_ofNat]
        exact (ZMod.natCast_eq_zero_iff 781250 (5 ^ 8)).mpr (by norm_num)
      have hw8 : (w : ZMod (5 ^ 8)) = 0 := by simpa [map_intCast] using hcast
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd w (5 ^ 8)).mp hw8
    have h5p9_ndvd_w : ¬ ((5 : ℤ) ^ 9 ∣ w) := by
      intro h
      have hw0 : (w : ZMod (5 ^ 9)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w (5 ^ 9)).mpr h
      rw [hw_val] at hw0
      have hd : 5 ^ 9 ∣ 781250 := (ZMod.natCast_eq_zero_iff 781250 (5 ^ 9)).mp (by exact_mod_cast hw0)
      norm_num at hd
    constructor
    · rcases h5p8_dvd_w with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hu_factor, hq]; ring
    · intro h34
      apply h5p9_ndvd_w
      rcases h34 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h25_ne : (5 : ℤ) ^ 25 ≠ 0 := by positivity
      apply mul_left_cancel₀ h25_ne
      calc (5 : ℤ) ^ 25 * w = uA357567 (5 ^ j) := hu_factor.symm
        _ = (5 : ℤ) ^ 34 * q := hq
        _ = (5 : ℤ) ^ 25 * (5 ^ 9 * q) := by ring

/-- For columns $i \in \{1, 3, 4, 5, 7, 8, 9\}$ and ALL $j \ge 1$,
$5^{25} \mid u(3^i 5^j)$ and $5^{26} \nmid u(3^i 5^j)$. -/
theorem uA357567_col_unit_val25 (hcert : FiniteBaseCertificate)
    {i : ℕ} (hi : i ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ)) {j : ℕ} (hj : 1 ≤ j) :
    ((5 : ℤ) ^ 25 ∣ uA357567 (3 ^ i * 5 ^ j)) ∧ ¬ ((5 : ℤ) ^ 26 ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  have hA4 : (aperyA (3 ^ i * 5 ^ j) : ZMod (5 ^ 4)) = (aperyA (3 ^ i * 5) : ZMod (5 ^ 4)) :=
    aperyA_mul_five_pow_mod_5p4 (m := 3 ^ i) hj
  have hB4 : (aperyB (3 ^ i * 5 ^ j) : ZMod (5 ^ 4)) = (aperyB (3 ^ i * 5) : ZMod (5 ^ 4)) :=
    aperyB_mul_five_pow_mod_5p4 (m := 3 ^ i) hj
  have h5_A1 : 5 ∣ aperyA (3 ^ i * 5) := hcert.col_unit_five_dvd_A i hi
  have h5_Aj : 5 ∣ aperyA (3 ^ i * 5 ^ j) := by
    have hc := congrArg (ZMod.castHom (by norm_num : 5 ∣ 5 ^ 4) (ZMod 5)) hA4
    have h0 : (aperyA (3 ^ i * 5) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ 5).mpr h5_A1
    simp only [map_natCast] at hc
    rw [h0] at hc
    exact (ZMod.natCast_eq_zero_iff _ 5).mp hc
  set a1 := aperyA (3 ^ i * 5) / 5
  set aj := aperyA (3 ^ i * 5 ^ j) / 5
  have ha1_eq : aperyA (3 ^ i * 5) = 5 * a1 := (Nat.mul_div_cancel' h5_A1).symm
  have haj_eq : aperyA (3 ^ i * 5 ^ j) = 5 * aj := (Nat.mul_div_cancel' h5_Aj).symm
  have haj_mod : (aj : ZMod 5) = (a1 : ZMod 5) := by
    have hmod : aperyA (3 ^ i * 5 ^ j) % 25 = aperyA (3 ^ i * 5) % 25 := by
      have hc := congrArg (ZMod.castHom (by norm_num : 25 ∣ 5 ^ 4) (ZMod 25)) hA4
      have hc' := congrArg ZMod.val hc
      simpa [map_natCast, ZMod.val_natCast] using hc'
    have h5mod : aj % 5 = a1 % 5 := by omega
    have h1 := congrArg (Nat.cast (R := ZMod 5)) h5mod
    simpa [ZMod.natCast_mod] using h1
  have hBj_mod : (aperyB (3 ^ i * 5 ^ j) : ZMod 5) = (aperyB (3 ^ i * 5) : ZMod 5) := by
    have hc := congrArg (ZMod.castHom (by norm_num : 5 ∣ 5 ^ 4) (ZMod 5)) hB4
    simpa [map_natCast] using hc
  set wj : ℤ := (3 : ℤ) ^ 42 * (aj : ℤ) ^ 25 - (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42
  set w1 : ℤ := (3 : ℤ) ^ 42 * (a1 : ℤ) ^ 25 - (aperyB (3 ^ i * 5) : ℤ) ^ 42
  have huj : uA357567 (3 ^ i * 5 ^ j) = (5 : ℤ) ^ 25 * wj := by
    unfold uA357567; rw [haj_eq]; push_cast; simp only [wj]; ring
  have hw_eq : (wj : ZMod 5) = (w1 : ZMod 5) := by
    simp only [wj, w1]; push_cast; rw [haj_mod, hBj_mod]
  have hw1_nd : ¬ ((5 : ℤ) ∣ w1) := (hcert.col_unit_u_not_5p26 i hi).2 a1 ha1_eq
  have hwj_nd : ¬ ((5 : ℤ) ∣ wj) := by
    intro hd
    apply hw1_nd
    have hz : (wj : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd wj 5).mpr hd
    rw [hw_eq] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd w1 5).mp hz
  constructor
  · exact ⟨wj, huj⟩
  · intro h26
    apply hwj_nd
    rcases h26 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h25_ne : (5 : ℤ) ^ 25 ≠ 0 := by positivity
    apply mul_left_cancel₀ h25_ne
    calc (5 : ℤ) ^ 25 * wj = uA357567 (3 ^ i * 5 ^ j) := huj.symm
      _ = (5 : ℤ) ^ 26 * q := hq
      _ = (5 : ℤ) ^ 25 * (5 * q) := by ring

/-- For columns $i \in \{2, 6\}$ and ALL $j \ge 1$,
$5^{25} \mid u(3^i 5^j)$ and $5^{30} \nmid u(3^i 5^j)$. -/
theorem uA357567_col_2_6_val29 (hcert : FiniteBaseCertificate)
    {i : ℕ} (hi : i ∈ ({2, 6} : Finset ℕ)) {j : ℕ} (hj : 1 ≤ j) :
    ((5 : ℤ) ^ 25 ∣ uA357567 (3 ^ i * 5 ^ j)) ∧ ¬ ((5 : ℤ) ^ 30 ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  by_cases hj1 : j = 1
  · subst hj1; rw [pow_one]; exact hcert.col_2_6_j1_val29 i hi
  · have hj2 : 2 ≤ j := by omega
    have hA5 : (aperyA (3 ^ i * 5 ^ j) : ZMod (5 ^ 5)) = (aperyA (3 ^ i * 25) : ZMod (5 ^ 5)) := by
      have h1 := aperyA_mul_five_pow_mod_5p5 (m := 3 ^ i) hj2
      rw [show (5 ^ 2 : ℕ) = 25 by norm_num] at h1
      exact h1
    have hB5 : (aperyB (3 ^ i * 5 ^ j) : ZMod (5 ^ 5)) = (aperyB (3 ^ i * 25) : ZMod (5 ^ 5)) := by
      have h1 := aperyB_mul_five_pow_mod_5p5 (m := 3 ^ i) hj2
      rw [show (5 ^ 2 : ℕ) = 25 by norm_num] at h1
      exact h1
    have h5_A2 : 5 ∣ aperyA (3 ^ i * 25) := (hcert.col_2_6_j2_mod_5p5 i hi).1
    have h5_Aj : 5 ∣ aperyA (3 ^ i * 5 ^ j) := by
      have hc := congrArg (ZMod.castHom (by norm_num : 5 ∣ 5 ^ 5) (ZMod 5)) hA5
      have h0 : (aperyA (3 ^ i * 25) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ 5).mpr h5_A2
      simp only [map_natCast] at hc
      rw [h0] at hc
      exact (ZMod.natCast_eq_zero_iff _ 5).mp hc
    set a2 := aperyA (3 ^ i * 25) / 5
    set aj := aperyA (3 ^ i * 5 ^ j) / 5
    have ha2_eq : aperyA (3 ^ i * 25) = 5 * a2 := (Nat.mul_div_cancel' h5_A2).symm
    have haj_eq : aperyA (3 ^ i * 5 ^ j) = 5 * aj := (Nat.mul_div_cancel' h5_Aj).symm
    have haj_pow5 : ((aj : ZMod (5 ^ 5)) ^ 5) = ((a2 : ZMod (5 ^ 5)) ^ 5) := by
      have hmod : aperyA (3 ^ i * 5 ^ j) % (5 ^ 5) = aperyA (3 ^ i * 25) % (5 ^ 5) := by
        have hc := congrArg ZMod.val hA5
        simpa [ZMod.val_natCast] using hc
      have h4mod : aj % (5 ^ 4) = a2 % (5 ^ 4) := by omega
      have hq : ∃ t : ℤ, (aj : ℤ) = (a2 : ℤ) + (5 ^ 4 : ℤ) * t := ⟨((aj : ℤ) - (a2 : ℤ)) / 5 ^ 4, by omega⟩
      rcases hq with ⟨t, ht⟩
      have hcast : (aj : ZMod (5 ^ 5)) =
          (a2 : ZMod (5 ^ 5)) + (5 : ZMod (5 ^ 5)) ^ 4 * (t : ZMod (5 ^ 5)) := by
        have h := congrArg (Int.cast (R := ZMod (5 ^ 5))) ht
        rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat] at h
        exact h
      rw [hcast]
      have h55 : (5 : ZMod (5 ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (5 ^ 5)
      set y := (a2 : ZMod (5 ^ 5))
      set tz := (t : ZMod (5 ^ 5))
      linear_combination
        (y ^ 4 * tz + 2 * 5 ^ 4 * y ^ 3 * tz ^ 2 + 2 * 5 ^ 8 * y ^ 2 * tz ^ 3 +
          5 ^ 12 * y * tz ^ 4 + 5 ^ 15 * tz ^ 5) * h55
    set wj : ℤ := (3 : ℤ) ^ 42 * (aj : ℤ) ^ 25 - (aperyB (3 ^ i * 5 ^ j) : ℤ) ^ 42
    set w2 : ℤ := (3 : ℤ) ^ 42 * (a2 : ℤ) ^ 25 - (aperyB (3 ^ i * 25) : ℤ) ^ 42
    have huj : uA357567 (3 ^ i * 5 ^ j) = (5 : ℤ) ^ 25 * wj := by
      unfold uA357567; rw [haj_eq]; push_cast; simp only [wj]; ring
    have hw_eq : (wj : ZMod (5 ^ 5)) = (w2 : ZMod (5 ^ 5)) := by
      simp only [wj, w2]; push_cast
      rw [hB5, show (aj : ZMod (5 ^ 5)) ^ 25 = ((aj : ZMod (5 ^ 5)) ^ 5) ^ 5 by ring,
        show (a2 : ZMod (5 ^ 5)) ^ 25 = ((a2 : ZMod (5 ^ 5)) ^ 5) ^ 5 by ring, haj_pow5]
    have hw2_nd : ¬ ((5 : ℤ) ^ 5 ∣ w2) := (hcert.col_2_6_j2_mod_5p5 i hi).2 a2 ha2_eq
    have hwj_nd : ¬ ((5 : ℤ) ^ 5 ∣ wj) := by
      intro hd
      apply hw2_nd
      have hz : (wj : ZMod (5 ^ 5)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd wj (5 ^ 5)).mpr hd
      rw [hw_eq] at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd w2 (5 ^ 5)).mp hz
    constructor
    · exact ⟨wj, huj⟩
    · intro h30
      apply hwj_nd
      rcases h30 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h25_ne : (5 : ℤ) ^ 25 ≠ 0 := by positivity
      apply mul_left_cancel₀ h25_ne
      calc (5 : ℤ) ^ 25 * wj = uA357567 (3 ^ i * 5 ^ j) := huj.symm
        _ = (5 : ℤ) ^ 30 * q := hq
        _ = (5 : ℤ) ^ 25 * (5 ^ 5 * q) := by ring

/-- Helper: combine coprime `3 ^ a ∣ u` and `5 ^ b ∣ u` into `(3 ^ i * 5 ^ j) ^ 5 ∣ u`. -/
lemma dvd_pow_five_of_three_and_five {i j : ℕ} {u : ℤ}
    (h3 : (3 : ℤ) ^ (5 * i) ∣ u) (h5 : (5 : ℤ) ^ (5 * j) ∣ u) :
    ((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ u := by
  have hcop : IsCoprime ((3 : ℤ) ^ (5 * i)) ((5 : ℤ) ^ (5 * j)) := by
    have hc : Nat.Coprime (3 ^ (5 * i)) (5 ^ (5 * j)) :=
      (by decide : Nat.Coprime 3 5).pow (5 * i) (5 * j)
    exact_mod_cast hc.isCoprime
  have hmul := hcop.mul_dvd h3 h5
  have heq : ((3 ^ i * 5 ^ j : ℤ) ^ 5) = (3 : ℤ) ^ (5 * i) * (5 : ℤ) ^ (5 * j) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 5, mul_comm j 5]
  rw [heq]
  exact hmul

/-- Helper: `3 ∣ B(5 ^ j)` for all `0 ≤ j ≤ 6` (from `FiniteBaseCertificate`). -/
lemma three_dvd_aperyB_5p_le6 (hcert : FiniteBaseCertificate) {j : ℕ} (hj : j ≤ 6) :
    3 ∣ aperyB (5 ^ j) := by
  by_cases hj2 : j ≤ 2
  · exact hcert.three_dvd_aperyB_5p j hj2
  · have hj36 : j ∈ ({3, 4, 5, 6} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact dvd_trans (by norm_num) (hcert.nine_dvd_aperyB_5p j hj36)

/-- Helper: if `3 ∣ B(n)`, then `3 ^ 42 ∣ uA357567 n`. -/
lemma three_pow_42_dvd_u_of_three_dvd_B {n : ℕ} (hb : 3 ∣ aperyB n) :
    (3 : ℤ) ^ 42 ∣ uA357567 n := by
  have hb_z : (3 : ℤ) ∣ (aperyB n : ℤ) := by exact_mod_cast hb
  have hb42 : (3 : ℤ) ^ 42 ∣ (aperyB n : ℤ) ^ 42 := pow_dvd_pow_of_dvd hb_z 42
  unfold uA357567
  exact dvd_sub (dvd_mul_right ((3 : ℤ) ^ 42) _) (dvd_mul_of_dvd_right hb42 _)

lemma mem_col_unit {i : ℕ} (hi1 : 1 ≤ i) (hi9 : i ≤ 9) (hne2 : i ≠ 2) (hne6 : i ≠ 6) :
    i ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ) := by
  interval_cases i <;> first | exact False.elim (hne2 rfl) | exact False.elim (hne6 rfl) | decide

/-- All 58 pairs `(i, j) ∈ S58` satisfy `(3 ^ i * 5 ^ j) ^ 5 ∣ u(3 ^ i * 5 ^ j)`. -/
theorem uA357567_S58_dvd (hcert : FiniteBaseCertificate) {i j : ℕ} (hs : S58 i j) :
    ((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j) := by
  rcases hs with ⟨rfl, hj6⟩ | ⟨hi1, hi8, hj5⟩ | ⟨rfl, hj2⟩
  · -- i = 0, j ≤ 6
    by_cases hj0 : j = 0
    · subst hj0
      have hu1 : uA357567 1 = 0 := by unfold uA357567; rw [aperyA_1, aperyB_1]; norm_num
      simp [hu1]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have h5 := (uA357567_five_pow_val33 hcert hj1).1
      have hle : 5 * j ≤ 33 := by linarith
      have h5_le : (5 : ℤ) ^ (5 * j) ∣ uA357567 (5 ^ j) :=
        dvd_trans (pow_dvd_pow (5 : ℤ) hle) h5
      rw [pow_zero, one_mul, pow_zero, one_mul, ← pow_mul, mul_comm j 5]
      exact h5_le
  · -- 1 ≤ i ≤ 8, j ≤ 5
    have hj6 : j ≤ 6 := by linarith
    have h3_dvd_B5j : 3 ∣ aperyB (5 ^ j) := three_dvd_aperyB_5p_le6 hcert hj6
    have hB_mod3 : (aperyB (3 ^ i * 5 ^ j) : ZMod 3) = 0 := by
      have hB9 := aperyB_mul_three_pow_mod_9 (5 ^ j) i
      have hc := congrArg (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)) hB9
      have h0 : (aperyB (5 ^ j) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr h3_dvd_B5j
      simp only [map_natCast] at hc
      rw [mul_comm, h0] at hc
      exact hc
    have h3_dvd_B : 3 ∣ aperyB (3 ^ i * 5 ^ j) := (ZMod.natCast_eq_zero_iff _ 3).mp hB_mod3
    have h3_42 : (3 : ℤ) ^ 42 ∣ uA357567 (3 ^ i * 5 ^ j) := three_pow_42_dvd_u_of_three_dvd_B h3_dvd_B
    have h3_le : 5 * i ≤ 42 := by linarith
    have h3 : (3 : ℤ) ^ (5 * i) ∣ uA357567 (3 ^ i * 5 ^ j) :=
      dvd_trans (pow_dvd_pow (3 : ℤ) h3_le) h3_42
    have h5 : (5 : ℤ) ^ (5 * j) ∣ uA357567 (3 ^ i * 5 ^ j) := by
      by_cases hj0 : j = 0
      · subst hj0; rw [mul_zero, pow_zero]; exact one_dvd _
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have h25 : (5 : ℤ) ^ 25 ∣ uA357567 (3 ^ i * 5 ^ j) := by
          by_cases hi26 : i = 2 ∨ i = 6
          · have himem : i ∈ ({2, 6} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact hi26
            exact (uA357567_col_2_6_val29 hcert himem hj1).1
          · have hi9 : i ≤ 9 := by linarith
            have himem : i ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ) :=
              mem_col_unit hi1 hi9 (fun h => hi26 (Or.inl h)) (fun h => hi26 (Or.inr h))
            exact (uA357567_col_unit_val25 hcert himem hj1).1
        have h5_le : 5 * j ≤ 25 := by linarith
        exact dvd_trans (pow_dvd_pow (5 : ℤ) h5_le) h25
    exact dvd_pow_five_of_three_and_five h3 h5
  · -- i = 9, j ≤ 2
    have h3_45 := (uA357567_three_pow_mul_five_val45 hcert (i := 9) (j := j) (by norm_num) hj2).1
    have h5 : (5 : ℤ) ^ (5 * j) ∣ uA357567 (3 ^ 9 * 5 ^ j) := by
      by_cases hj0 : j = 0
      · subst hj0; rw [mul_zero, pow_zero]; exact one_dvd _
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have himem : (9 : ℕ) ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ) :=
          mem_col_unit (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h25 := (uA357567_col_unit_val25 hcert himem hj1).1
        have h5_le : 5 * j ≤ 25 := by linarith
        exact dvd_trans (pow_dvd_pow (5 : ℤ) h5_le) h25
    exact dvd_pow_five_of_three_and_five (by rw [show 5 * 9 = 45 by norm_num]; exact h3_45) h5

/-- Tail exclusion: for $i \ge 10$ and any $j \ge 0$, if $v_3(B(5^j)) \ne 1$
(i.e. $3 \nmid B(5^j)$ or $9 \mid B(5^j)$), then $(3^i 5^j)^5 \nmid u(3^i 5^j)$. -/
theorem theorem4_tail_corner_of_three_dvd_or_not_dvd {i j : ℕ} (hi : 10 ≤ i)
    (hj_case : ¬ (3 ∣ aperyB (5 ^ j)) ∨ 9 ∣ aperyB (5 ^ j)) :
    ¬ (((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j)) := by
  intro hdvd
  have h43_dvd_pow : (3 : ℤ) ^ 43 ∣ ((3 ^ i * 5 ^ j : ℤ) ^ 5) := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by linarith : 43 ≤ i * 5)) _
  have h43 : (3 : ℤ) ^ 43 ∣ uA357567 (3 ^ i * 5 ^ j) := dvd_trans h43_dvd_pow hdvd
  rcases hj_case with hnd | h9
  · exact uA357567_three_pow_mul_five_val0_of_not_three_dvd hnd i
      (dvd_trans (pow_dvd_pow (3 : ℤ) (by norm_num : 1 ≤ 43)) h43)
  · exact (uA357567_three_pow_mul_five_val42_of_nine_dvd h9 i).2 h43

/-- Complete unconditional characterization on all `(i, j)` with `i ≤ 9 ∨ j ≤ 6`
(given `FiniteBaseCertificate`). -/
theorem theorem4_outside_tail_corner (hcert : FiniteBaseCertificate)
    {i j : ℕ} (hdom : i ≤ 9 ∨ j ≤ 6) :
    ((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j) ↔ S58 i j := by
  constructor
  · intro hdvd
    by_contra hnot
    by_cases hi0 : i = 0
    · subst hi0
      have hj7 : 7 ≤ j := by simp [S58] at hnot; omega
      have h34_nd := (uA357567_five_pow_val33 hcert (by linarith : 1 ≤ j)).2
      have h34_dvd : (5 : ℤ) ^ 34 ∣ ((5 ^ j : ℤ) ^ 5) := by
        rw [← pow_mul]
        exact pow_dvd_pow (5 : ℤ) (by linarith : 34 ≤ j * 5)
      rw [pow_zero, one_mul, pow_zero, one_mul] at hdvd
      exact h34_nd (dvd_trans h34_dvd hdvd)
    · by_cases hi8 : i ≤ 8
      · have hj6 : 6 ≤ j := by simp [S58] at hnot; omega
        have h30_dvd : (5 : ℤ) ^ 30 ∣ ((3 ^ i * 5 ^ j : ℤ) ^ 5) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow (5 : ℤ) (by linarith : 30 ≤ j * 5)) _
        have h30 := dvd_trans h30_dvd hdvd
        by_cases hi26 : i = 2 ∨ i = 6
        · have himem : i ∈ ({2, 6} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact hi26
          exact (uA357567_col_2_6_val29 hcert himem (by linarith : 1 ≤ j)).2 h30
        · have himem : i ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ) :=
            mem_col_unit (Nat.pos_of_ne_zero hi0) (by linarith)
              (fun h => hi26 (Or.inl h)) (fun h => hi26 (Or.inr h))
          exact (uA357567_col_unit_val25 hcert himem (by linarith : 1 ≤ j)).2
            (dvd_trans (pow_dvd_pow (5 : ℤ) (by norm_num : 26 ≤ 30)) h30)
      · by_cases hi9 : i = 9
        · subst hi9
          have hj3 : 3 ≤ j := by simp [S58] at hnot; omega
          by_cases hj5 : j ≤ 5
          · have hj35 : j ∈ ({3, 4, 5, 6} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            have h43_nd := (uA357567_three_pow_mul_five_val42_of_nine_dvd
              (hcert.nine_dvd_aperyB_5p j hj35) 9).2
            have h43_dvd : (3 : ℤ) ^ 43 ∣ ((3 ^ 9 * 5 ^ j : ℤ) ^ 5) := by
              rw [mul_pow, ← pow_mul]
              exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by norm_num : 43 ≤ 9 * 5)) _
            exact h43_nd (dvd_trans h43_dvd hdvd)
          · have hj6 : 6 ≤ j := by linarith
            have himem : (9 : ℕ) ∈ ({1, 3, 4, 5, 7, 8, 9} : Finset ℕ) :=
              mem_col_unit (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h26_nd := (uA357567_col_unit_val25 hcert himem (by linarith : 1 ≤ j)).2
            have h26_dvd : (5 : ℤ) ^ 26 ∣ ((3 ^ 9 * 5 ^ j : ℤ) ^ 5) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              exact dvd_mul_of_dvd_right (pow_dvd_pow (5 : ℤ) (by linarith : 26 ≤ j * 5)) _
            exact h26_nd (dvd_trans h26_dvd hdvd)
        · have hi10 : 10 ≤ i := by omega
          have hj6 : j ≤ 6 := by omega
          by_cases hj2 : j ≤ 2
          · have h46_nd := (uA357567_three_pow_mul_five_val45 hcert (by linarith : 1 ≤ i) hj2).2
            have h46_dvd : (3 : ℤ) ^ 46 ∣ ((3 ^ i * 5 ^ j : ℤ) ^ 5) := by
              rw [mul_pow, ← pow_mul]
              exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by linarith : 46 ≤ i * 5)) _
            exact h46_nd (dvd_trans h46_dvd hdvd)
          · have hj36 : j ∈ ({3, 4, 5, 6} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            exact theorem4_tail_corner_of_three_dvd_or_not_dvd hi10
              (Or.inr (hcert.nine_dvd_aperyB_5p j hj36)) hdvd
  · exact uA357567_S58_dvd hcert

/-- Corollary (True Minimal Counterexample): Every $n = 3^i 5^j < 46875$ satisfies $n^5 \mid u(n)$,
and $n = 46875 = 3^1 \cdot 5^6$ is the unique smallest counterexample to OEIS A357567 Conjecture 4. -/
theorem minimal_counterexample_46875 (hcert : FiniteBaseCertificate) :
    (∀ i j : ℕ, 3 ^ i * 5 ^ j < 46875 → ((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j)) ∧
      ¬ (((46875 : ℤ) ^ 5) ∣ uA357567 46875) := by
  constructor
  · intro i j hlt
    apply uA357567_S58_dvd hcert
    have hi_le9 : i ≤ 9 := by
      by_contra hi10
      have h3 : 3 ^ 10 ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : 1 ≤ 5 ^ j := Nat.one_le_pow j 5 (by omega)
      have : 46875 < 3 ^ i * 5 ^ j := by
        calc 46875 < 3 ^ 10 := by norm_num
          _ ≤ 3 ^ i := h3
          _ = 3 ^ i * 1 := by ring
          _ ≤ 3 ^ i * 5 ^ j := Nat.mul_le_mul_left _ h5
      omega
    by_cases hi0 : i = 0
    · left
      refine ⟨hi0, ?_⟩
      by_contra hj7
      have h5 : 5 ^ 7 ≤ 5 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hi0, pow_zero, one_mul] at hlt
      have : 46875 < 5 ^ 7 := by norm_num
      omega
    · by_cases hi8 : i ≤ 8
      · right; left
        refine ⟨by omega, hi8, ?_⟩
        by_contra hj6
        have h3 : 3 ≤ 3 ^ i := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : 5 ^ 6 ≤ 5 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have : 46875 ≤ 3 ^ i * 5 ^ j := by
          calc 46875 = 3 * 5 ^ 6 := by norm_num
            _ ≤ 3 ^ i * 5 ^ 6 := Nat.mul_le_mul_right _ h3
            _ ≤ 3 ^ i * 5 ^ j := Nat.mul_le_mul_left _ h5
        omega
      · right; right
        have hi9 : i = 9 := by omega
        refine ⟨hi9, ?_⟩
        by_contra hj3
        have h5 : 5 ^ 3 ≤ 5 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have : 46875 ≤ 3 ^ i * 5 ^ j := by
          calc 46875 ≤ 3 ^ 9 * 5 ^ 3 := by norm_num
            _ ≤ 3 ^ i * 5 ^ j := by rw [hi9]; exact Nat.mul_le_mul_left _ h5
        omega
  · have h46875 : (46875 : ℕ) = 3 ^ 1 * 5 ^ 6 := by norm_num
    intro hdvd
    have heq := (theorem4_outside_tail_corner hcert (i := 1) (j := 6) (Or.inl (by omega))).mp
    have hdvd' : ((3 ^ 1 * 5 ^ 6 : ℤ) ^ 5) ∣ uA357567 (3 ^ 1 * 5 ^ 6) := by
      rw [← h46875]; exact hdvd
    have hs := heq hdvd'
    simp [S58] at hs

/-- Full characterization over all `(i, j) ∈ ℕ × ℕ` conditional on the finite base-case
certificate and the single remaining `(i ≥ 10, j ≥ 7)` corner hypothesis when `v_3(B(5^j)) = 1`. -/
theorem theorem4_full_characterization_conditional (hcert : FiniteBaseCertificate)
    (htail : ∀ j ≥ 7, ∀ i ≥ 10, 3 ∣ aperyB (5 ^ j) → ¬ (9 ∣ aperyB (5 ^ j)) →
      ¬ (((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j))) :
    ∀ i j : ℕ, ((3 ^ i * 5 ^ j : ℤ) ^ 5) ∣ uA357567 (3 ^ i * 5 ^ j) ↔ S58 i j := by
  intro i j
  by_cases hdom : i ≤ 9 ∨ j ≤ 6
  · exact theorem4_outside_tail_corner hcert hdom
  · have hi10 : 10 ≤ i := by omega
    have hj7 : 7 ≤ j := by omega
    constructor
    · intro hdvd
      by_cases h3 : 3 ∣ aperyB (5 ^ j)
      · by_cases h9 : 9 ∣ aperyB (5 ^ j)
        · exact False.elim (theorem4_tail_corner_of_three_dvd_or_not_dvd hi10 (Or.inr h9) hdvd)
        · exact False.elim (htail j hj7 i hi10 h3 h9 hdvd)
      · exact False.elim (theorem4_tail_corner_of_three_dvd_or_not_dvd hi10 (Or.inl h3) hdvd)
    · exact uA357567_S58_dvd hcert

end Theorem4Characterization

end BalaAperyModP5
