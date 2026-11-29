import Mathlib

/-!
# Peter Bala's Supercongruence Conjecture for OEIS A008793 (MacMahon Box Plane Partitions)

Complete, unconditional Lean 4 formalization of Peter Bala's conjecture (OEIS `A008793`, Apr 7, 2022):
For every prime `p` and all integers `n ≥ 1`, `r ≥ 1`,
  `macMahonA (n * p ^ r) ≡ macMahonA (n * p ^ (r - 1)) ^ p  [MOD p ^ (4 * r)]`,
where `macMahonA n = H(n)^3 * H(3*n) / H(2*n)^3` and `H(m) = ∏ k ∈ range m, k!`.
-/

namespace MacMahonA008793

open scoped BigOperators
open Finset

/-! ### 1. Definitions and hyperfactorial product representation -/

/-- Hyperfactorial (superfactorial) $H(m) = \prod_{k=0}^{m-1} k!$. -/
def hyperfactorial (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.range m, k.factorial

/-- MacMahon box plane partition number $a(n) = \frac{H(n)^3 H(3n)}{H(2n)^3}$ (OEIS `A008793`). -/
def macMahonA (n : ℕ) : ℕ :=
  (hyperfactorial n) ^ 3 * hyperfactorial (3 * n) / (hyperfactorial (2 * n)) ^ 3

lemma hyperfactorial_pos (m : ℕ) : 0 < hyperfactorial m :=
  Finset.prod_pos fun k _ => Nat.factorial_pos k

theorem macMahonA_0 : macMahonA 0 = 1 := by decide
theorem macMahonA_1 : macMahonA 1 = 2 := by decide
theorem macMahonA_2 : macMahonA 2 = 20 := by decide
theorem macMahonA_3 : macMahonA 3 = 980 := by decide

lemma hyperfactorial_succ (m : ℕ) : hyperfactorial (m + 1) = hyperfactorial m * m.factorial := by
  simp [hyperfactorial, Finset.prod_range_succ]

lemma prod_Ico_one_succ_eq_factorial (m : ℕ) :
    ∏ t ∈ Finset.Ico 1 (m + 1), t = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]

/-- Product-of-powers form: $H(m) = \prod_{t=1}^{m-1} t^{m - t}$. -/
lemma hyperfactorial_eq_prod_pow (m : ℕ) :
    hyperfactorial m = ∏ t ∈ Finset.Ico 1 m, t ^ (m - t) := by
  induction m with
  | zero => simp [hyperfactorial]
  | succ m ih =>
    rw [hyperfactorial_succ, ih, ← prod_Ico_one_succ_eq_factorial m]
    cases m with
    | zero => simp
    | succ m' =>
      have hsplit1 : ∏ t ∈ Finset.Ico 1 (m' + 2), t =
          (∏ t ∈ Finset.Ico 1 (m' + 1), t) * (m' + 1) :=
        Finset.prod_Ico_succ_top (by omega : 1 ≤ m' + 1) _
      have hsplit2 : ∏ t ∈ Finset.Ico 1 (m' + 2), t ^ (m' + 2 - t) =
          (∏ t ∈ Finset.Ico 1 (m' + 1), t ^ (m' + 2 - t)) * (m' + 1) ^ (m' + 2 - (m' + 1)) :=
        Finset.prod_Ico_succ_top (by omega : 1 ≤ m' + 1) (fun t => t ^ (m' + 2 - t))
      change (∏ t ∈ Finset.Ico 1 (m' + 1), t ^ (m' + 1 - t)) *
          (∏ t ∈ Finset.Ico 1 (m' + 2), t) =
        ∏ t ∈ Finset.Ico 1 (m' + 2), t ^ (m' + 2 - t)
      rw [hsplit1, hsplit2, show m' + 2 - (m' + 1) = 1 by omega, pow_one]
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [show m' + 2 - t = (m' + 1 - t) + 1 by simp only [Finset.mem_Ico] at ht; omega, pow_succ]

/-! ### 2. Integrality of `macMahonA n` and `2 ∣ macMahonA n` for odd `n` -/

/-- Weighted multiplicity sum $T(m, d) = \sum_{j=0}^{\lfloor m/d \rfloor - 1} (m - (j+1) d)$. -/
def Tsum (m d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m / d), (m - (j + 1) * d)

lemma two_mul_sum_range_sub (Q : ℕ) :
    2 * (∑ j ∈ Finset.range Q, (Q - 1 - j)) = Q * (Q - 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : ∑ j ∈ Finset.range (Q + 1), (Q + 1 - 1 - j) =
        ∑ j ∈ Finset.range (Q + 1), (Q - j) := by
      refine Finset.sum_congr rfl fun j _ => by omega
    rw [hsplit, Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hshift : ∑ k ∈ Finset.range Q, (Q - (k + 1)) = ∑ k ∈ Finset.range Q, (Q - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ => by omega
    rw [hshift, mul_add, ih]
    cases Q with
    | zero => simp
    | succ Q' =>
      simp only [Nat.add_sub_cancel]
      ring

lemma two_mul_Tsum_eq (m d : ℕ) (_hd : 0 < d) :
    2 * Tsum m d = (m / d) * (m + m % d - d) := by
  unfold Tsum
  set Q := m / d
  set R := m % d
  have hm : m = Q * d + R := (Nat.div_add_mod' m d).symm
  cases hQ : Q with
  | zero => simp
  | succ Q' =>
    have hm' : m = (Q' + 1) * d + R := by rw [hm, hQ]
    have hrewrite : ∀ j ∈ Finset.range (Q' + 1),
        m - (j + 1) * d = (Q' + 1 - 1 - j) * d + R := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hmul : (Q' + 1 - 1 - j) * d + (j + 1) * d = (Q' + 1) * d := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.sum_mul]
    have hsum := two_mul_sum_range_sub (Q' + 1)
    have h2 : 2 * ((∑ j ∈ Finset.range (Q' + 1), (Q' + 1 - 1 - j)) * d + (Q' + 1) * R) =
        (2 * ∑ j ∈ Finset.range (Q' + 1), (Q' + 1 - 1 - j)) * d + 2 * (Q' + 1) * R := by ring
    rw [h2, hsum]
    have hdle : d ≤ (Q' + 1) * d := Nat.le_mul_of_pos_left d (by omega)
    have hle : d ≤ m + R := by omega
    zify [hle]
    have hmZ : (m : ℤ) = ((Q' : ℤ) + 1) * (d : ℤ) + (R : ℤ) := by exact_mod_cast hm'
    rw [hmZ]
    have hsub1 : ((Q' + 1 - 1 : ℕ) : ℤ) = (Q' : ℤ) := by omega
    rw [hsub1]
    ring

/-- Integer-valued divisor kernel $S_d(n, d) = 3 T(n, d) + T(3n, d) - 3 T(2n, d)$. -/
def Sd (n d : ℕ) : ℤ :=
  3 * (Tsum n d : ℤ) + (Tsum (3 * n) d : ℤ) - 3 * (Tsum (2 * n) d : ℤ)

private lemma two_mul_Tsum_eq_int (m d : ℕ) (hd : 0 < d) :
    2 * (Tsum m d : ℤ) = ((m / d : ℕ) : ℤ) * ((m : ℤ) + ((m % d : ℕ) : ℤ) - (d : ℤ)) := by
  rcases Nat.eq_zero_or_pos (m / d) with h0 | hpos
  · have ht : Tsum m d = 0 := by simp [Tsum, h0]
    rw [ht, h0]
    simp
  · have h := two_mul_Tsum_eq m d hd
    have hmd : d ≤ m := by
      have h1 := Nat.div_mul_le_self m d
      have h2 : d ≤ (m / d) * d := Nat.le_mul_of_pos_left d hpos
      omega
    have hle : d ≤ m + m % d := by omega
    have hZ : (2 * Tsum m d : ℤ) = (((m / d) * (m + m % d - d) : ℕ) : ℤ) := congrArg Nat.cast h
    push_cast [hle] at hZ
    exact hZ

lemma two_mul_Sd_formula (n d : ℕ) (hd : 0 < d) :
    2 * Sd n d =
      let r := ((n % d : ℕ) : ℤ)
      let dZ := (d : ℤ)
      if 3 * r < dZ then 0
      else if 2 * r < dZ then 2 * (3 * r - dZ)
      else if 3 * r < 2 * dZ then 2 * (2 * dZ - 3 * r)
      else 0 := by
  unfold Sd
  have h1Z := two_mul_Tsum_eq_int n d hd
  have h2Z := two_mul_Tsum_eq_int (2 * n) d hd
  have h3Z := two_mul_Tsum_eq_int (3 * n) d hd
  have hlhs : 2 * (3 * (Tsum n d : ℤ) + (Tsum (3 * n) d : ℤ) - 3 * (Tsum (2 * n) d : ℤ)) =
      3 * (2 * (Tsum n d : ℤ)) + (2 * (Tsum (3 * n) d : ℤ)) - 3 * (2 * (Tsum (2 * n) d : ℤ)) := by
    ring
  rw [hlhs, h1Z, h2Z, h3Z]
  set q := n / d
  set r := n % d
  have hqr : n = q * d + r := (Nat.div_add_mod' n d).symm
  have hrlt : r < d := Nat.mod_lt n hd
  have h2q : 2 * n / d = if 2 * r < d then 2 * q else 2 * q + 1 := by
    split_ifs with h
    · have : 2 * n = d * (2 * q) + 2 * r := by rw [hqr]; ring
      rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt h, add_zero]
    · have : 2 * n = d * (2 * q + 1) + (2 * r - d) := by
        calc 2 * n = 2 * (q * d + r) := by rw [← hqr]
          _ = d * (2 * q) + 2 * r := by ring
          _ = d * (2 * q + 1) + (2 * r - d) := by rw [mul_add, mul_one]; omega
      rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
  have h2r : 2 * n % d = if 2 * r < d then 2 * r else 2 * r - d := by
    split_ifs with h
    · have : 2 * n = d * (2 * q) + 2 * r := by rw [hqr]; ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    · have : 2 * n = d * (2 * q + 1) + (2 * r - d) := by
        calc 2 * n = 2 * (q * d + r) := by rw [← hqr]
          _ = d * (2 * q) + 2 * r := by ring
          _ = d * (2 * q + 1) + (2 * r - d) := by rw [mul_add, mul_one]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h3q : 3 * n / d =
      if 3 * r < d then 3 * q else if 3 * r < 2 * d then 3 * q + 1 else 3 * q + 2 := by
    split_ifs with h1' h2'
    · have : 3 * n = d * (3 * q) + 3 * r := by rw [hqr]; ring
      rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt h1', add_zero]
    · have : 3 * n = d * (3 * q + 1) + (3 * r - d) := by
        calc 3 * n = 3 * (q * d + r) := by rw [← hqr]
          _ = d * (3 * q) + 3 * r := by ring
          _ = d * (3 * q + 1) + (3 * r - d) := by rw [mul_add, mul_one]; omega
      rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
    · have : 3 * n = d * (3 * q + 2) + (3 * r - 2 * d) := by
        calc 3 * n = 3 * (q * d + r) := by rw [← hqr]
          _ = d * (3 * q) + 3 * r := by ring
          _ = d * (3 * q + 2) + (3 * r - 2 * d) := by rw [mul_add]; omega
      rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
  have h3r : 3 * n % d =
      if 3 * r < d then 3 * r else if 3 * r < 2 * d then 3 * r - d else 3 * r - 2 * d := by
    split_ifs with h1' h2'
    · have : 3 * n = d * (3 * q) + 3 * r := by rw [hqr]; ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h1']
    · have : 3 * n = d * (3 * q + 1) + (3 * r - d) := by
        calc 3 * n = 3 * (q * d + r) := by rw [← hqr]
          _ = d * (3 * q) + 3 * r := by ring
          _ = d * (3 * q + 1) + (3 * r - d) := by rw [mul_add, mul_one]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · have : 3 * n = d * (3 * q + 2) + (3 * r - 2 * d) := by
        calc 3 * n = 3 * (q * d + r) := by rw [← hqr]
          _ = d * (3 * q) + 3 * r := by ring
          _ = d * (3 * q + 2) + (3 * r - 2 * d) := by rw [mul_add]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hnZ : (n : ℤ) = (q : ℤ) * (d : ℤ) + (r : ℤ) := by exact_mod_cast hqr
  have h1qZ : ((n / d : ℕ) : ℤ) = (q : ℤ) := rfl
  have h1rZ : ((n % d : ℕ) : ℤ) = (r : ℤ) := rfl
  by_cases c1 : 3 * r < d
  · have c2 : 2 * r < d := by omega
    have h2q' : ((2 * n / d : ℕ) : ℤ) = 2 * (q : ℤ) := by
      have : 2 * n / d = 2 * q := by simp [h2q, c2]
      exact_mod_cast this
    have h2r' : ((2 * n % d : ℕ) : ℤ) = 2 * (r : ℤ) := by
      have : 2 * n % d = 2 * r := by simp [h2r, c2]
      exact_mod_cast this
    have h3q' : ((3 * n / d : ℕ) : ℤ) = 3 * (q : ℤ) := by
      have : 3 * n / d = 3 * q := by simp [h3q, c1]
      exact_mod_cast this
    have h3r' : ((3 * n % d : ℕ) : ℤ) = 3 * (r : ℤ) := by
      have : 3 * n % d = 3 * r := by simp [h3r, c1]
      exact_mod_cast this
    have c1Z : 3 * (r : ℤ) < (d : ℤ) := by exact_mod_cast c1
    dsimp only
    rw [if_pos c1Z, h1qZ, h1rZ, h2q', h2r', h3q', h3r']
    push_cast
    rw [hnZ]
    ring
  · by_cases c2 : 2 * r < d
    · have c3 : 3 * r < 2 * d := by omega
      have h2q' : ((2 * n / d : ℕ) : ℤ) = 2 * (q : ℤ) := by
        have : 2 * n / d = 2 * q := by simp [h2q, c2]
        exact_mod_cast this
      have h2r' : ((2 * n % d : ℕ) : ℤ) = 2 * (r : ℤ) := by
        have : 2 * n % d = 2 * r := by simp [h2r, c2]
        exact_mod_cast this
      have h3q' : ((3 * n / d : ℕ) : ℤ) = 3 * (q : ℤ) + 1 := by
        have : 3 * n / d = 3 * q + 1 := by simp [h3q, c1, c3]
        exact_mod_cast this
      have h3r' : ((3 * n % d : ℕ) : ℤ) = 3 * (r : ℤ) - (d : ℤ) := by
        have : 3 * n % d = 3 * r - d := by simp [h3r, c1, c3]
        omega
      have c1Z : ¬ (3 * (r : ℤ) < (d : ℤ)) := by omega
      have c2Z : 2 * (r : ℤ) < (d : ℤ) := by omega
      dsimp only
      rw [if_neg c1Z, if_pos c2Z, h1qZ, h1rZ, h2q', h2r', h3q', h3r']
      push_cast
      rw [hnZ]
      ring
    · by_cases c3 : 3 * r < 2 * d
      · have h2q' : ((2 * n / d : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by
          have : 2 * n / d = 2 * q + 1 := by simp [h2q, c2]
          exact_mod_cast this
        have h2r' : ((2 * n % d : ℕ) : ℤ) = 2 * (r : ℤ) - (d : ℤ) := by
          have : 2 * n % d = 2 * r - d := by simp [h2r, c2]
          omega
        have h3q' : ((3 * n / d : ℕ) : ℤ) = 3 * (q : ℤ) + 1 := by
          have : 3 * n / d = 3 * q + 1 := by simp [h3q, c1, c3]
          exact_mod_cast this
        have h3r' : ((3 * n % d : ℕ) : ℤ) = 3 * (r : ℤ) - (d : ℤ) := by
          have : 3 * n % d = 3 * r - d := by simp [h3r, c1, c3]
          omega
        have c1Z : ¬ (3 * (r : ℤ) < (d : ℤ)) := by omega
        have c2Z : ¬ (2 * (r : ℤ) < (d : ℤ)) := by omega
        have c3Z : 3 * (r : ℤ) < 2 * (d : ℤ) := by omega
        dsimp only
        rw [if_neg c1Z, if_neg c2Z, if_pos c3Z, h1qZ, h1rZ, h2q', h2r', h3q', h3r']
        push_cast
        rw [hnZ]
        ring
      · have h2q' : ((2 * n / d : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by
          have : 2 * n / d = 2 * q + 1 := by simp [h2q, c2]
          exact_mod_cast this
        have h2r' : ((2 * n % d : ℕ) : ℤ) = 2 * (r : ℤ) - (d : ℤ) := by
          have : 2 * n % d = 2 * r - d := by simp [h2r, c2]
          omega
        have h3q' : ((3 * n / d : ℕ) : ℤ) = 3 * (q : ℤ) + 2 := by
          have : 3 * n / d = 3 * q + 2 := by simp [h3q, c1, c3]
          exact_mod_cast this
        have h3r' : ((3 * n % d : ℕ) : ℤ) = 3 * (r : ℤ) - 2 * (d : ℤ) := by
          have : 3 * n % d = 3 * r - 2 * d := by simp [h3r, c1, c3]
          omega
        have c1Z : ¬ (3 * (r : ℤ) < (d : ℤ)) := by omega
        have c2Z : ¬ (2 * (r : ℤ) < (d : ℤ)) := by omega
        have c3Z : ¬ (3 * (r : ℤ) < 2 * (d : ℤ)) := by omega
        dsimp only
        rw [if_neg c1Z, if_neg c2Z, if_neg c3Z, h1qZ, h1rZ, h2q', h2r', h3q', h3r']
        push_cast
        rw [hnZ]
        ring

lemma Sd_nonneg (n d : ℕ) (hd : 0 < d) : 0 ≤ Sd n d := by
  have h := two_mul_Sd_formula n d hd
  dsimp only at h
  split_ifs at h with c1 c2 c3 <;> omega

lemma Sd_two_of_odd {n : ℕ} (hn : Odd n) : Sd n 2 = 1 := by
  have h := two_mul_Sd_formula n 2 (by omega)
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hmodZ : ((n % 2 : ℕ) : ℤ) = 1 := by exact_mod_cast hmod
  simp only [hmodZ, Nat.cast_ofNat] at h
  norm_num at h
  omega

/-- Number of powers `k ∈ Ico 1 m` such that `p ^ k ∣ t` equals `t.factorization p` when `1 ≤ t < m`. -/
lemma sum_pow_dvd_eq_factorization {p t m : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (htm : t < m) :
    (∑ k ∈ Finset.Ico 1 m, if p ^ k ∣ t then 1 else 0) = t.factorization p := by
  have hp2 : 2 ≤ p := hp.two_le
  have ht0 : t ≠ 0 := by omega
  have hbound : t.factorization p < m := by
    have hle : 2 ^ (t.factorization p) ≤ p ^ (t.factorization p) :=
      Nat.pow_le_pow_left hp2 _
    have hdvd : p ^ (t.factorization p) ∣ t := Nat.ordProj_dvd t p
    have hle2 : p ^ (t.factorization p) ≤ t := Nat.le_of_dvd (by omega) hdvd
    have hlt : t.factorization p < 2 ^ (t.factorization p) := Nat.lt_two_pow_self
    omega
  have hiff : ∀ k, p ^ k ∣ t ↔ k ≤ t.factorization p := fun k =>
    (hp.pow_dvd_iff_le_factorization ht0)
  have hfilter : (Finset.Ico 1 m).filter (fun k => p ^ k ∣ t) =
      Finset.Ico 1 (t.factorization p + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, hiff]
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

lemma sum_Ico_dvd_eq_Tsum (m d : ℕ) (hd : 0 < d) :
    (∑ t ∈ Finset.Ico 1 m with d ∣ t, (m - t)) = Tsum m d := by
  have htop : (∑ t ∈ Finset.Ico 1 m with d ∣ t, (m - t)) =
      ∑ t ∈ Finset.Ico 1 (m + 1) with d ∣ t, (m - t) := by
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega))) ?_
    intro t ht htn
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht htn
    have htm : t = m := by
      by_contra hne
      exact htn ⟨⟨ht.1.1, by omega⟩, ht.2⟩
    rw [htm, Nat.sub_self]
  rw [htop]
  unfold Tsum
  refine Finset.sum_bij (fun t _ => t / d - 1) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    rcases ht with ⟨⟨ht1, htm⟩, hdvd⟩
    have h1 : 1 ≤ t / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
    have h2 : t / d ≤ m / d := Nat.div_le_div_right (by omega)
    exact Finset.mem_range.mpr (by omega)
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
    have h1 : 1 ≤ t₁ / d := Nat.div_pos (Nat.le_of_dvd (by omega) ht₁.2) hd
    have h2 : 1 ≤ t₂ / d := Nat.div_pos (Nat.le_of_dvd (by omega) ht₂.2) hd
    have hq : t₁ / d = t₂ / d := by omega
    calc t₁ = t₁ / d * d := (Nat.div_mul_cancel ht₁.2).symm
      _ = t₂ / d * d := by rw [hq]
      _ = t₂ := Nat.div_mul_cancel ht₂.2
  · intro j hj
    simp only [Finset.mem_range] at hj
    have h1 : (j + 1) * d ≤ (m / d) * d := Nat.mul_le_mul_right d hj
    have h2 : (m / d) * d ≤ m := Nat.div_mul_le_self m d
    have h1pos : 1 ≤ (j + 1) * d := Nat.mul_pos (by omega) hd
    refine ⟨(j + 1) * d, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨h1pos, by omega⟩, dvd_mul_left d (j + 1)⟩
    · rw [Nat.mul_div_cancel _ hd]; omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    have h1 : 1 ≤ t / d := Nat.div_pos (Nat.le_of_dvd (by omega) ht.2) hd
    have heq : (t / d - 1 + 1) * d = t := by
      have : t / d - 1 + 1 = t / d := by omega
      rw [this, Nat.div_mul_cancel ht.2]
    rw [heq]

lemma factorization_hyperfactorial (m p : ℕ) (hp : p.Prime) :
    (hyperfactorial m).factorization p = ∑ k ∈ Finset.Ico 1 m, Tsum m (p ^ k) := by
  rw [hyperfactorial_eq_prod_pow]
  rw [Nat.factorization_prod (fun t ht => by
    simp only [Finset.mem_Ico] at ht
    exact pow_ne_zero _ (by omega))]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ t ∈ Finset.Ico 1 m, (m - t) * t.factorization p =
      ∑ t ∈ Finset.Ico 1 m, ∑ k ∈ Finset.Ico 1 m, (if p ^ k ∣ t then m - t else 0) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    rw [← sum_pow_dvd_eq_factorization hp ht.1 ht.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, sum_Ico_dvd_eq_Tsum m (p ^ k) (pow_pos hp.pos k)]

lemma Tsum_eq_zero_of_lt {m d : ℕ} (hm : m < d) : Tsum m d = 0 := by
  simp [Tsum, Nat.div_eq_of_lt hm]

/-- Exact divisibility: $H(2n)^3 \mid H(n)^3 H(3n)$ for all $n \ge 0$. -/
theorem hyperfactorial_cube_dvd (n : ℕ) :
    (hyperfactorial (2 * n)) ^ 3 ∣ (hyperfactorial n) ^ 3 * hyperfactorial (3 * n) := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 3 (hyperfactorial_pos _).ne')
    (mul_ne_zero (pow_ne_zero 3 (hyperfactorial_pos _).ne') (hyperfactorial_pos _).ne')]
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul (pow_ne_zero 3 (hyperfactorial_pos _).ne')
      (hyperfactorial_pos _).ne', Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [factorization_hyperfactorial n p hp, factorization_hyperfactorial (2 * n) p hp,
      factorization_hyperfactorial (3 * n) p hp]
    have hsplit1 : ∑ k ∈ Finset.Ico 1 n, Tsum n (p ^ k) =
        ∑ k ∈ Finset.Ico 1 (3 * n), Tsum n (p ^ k) := by
      refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hkn => ?_
      simp only [Finset.mem_Ico] at hk hkn
      have hnk : n ≤ k := by omega
      have hlt : n < p ^ k := lt_of_le_of_lt hnk (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left hp.two_le k))
      exact Tsum_eq_zero_of_lt hlt
    have hsplit2 : ∑ k ∈ Finset.Ico 1 (2 * n), Tsum (2 * n) (p ^ k) =
        ∑ k ∈ Finset.Ico 1 (3 * n), Tsum (2 * n) (p ^ k) := by
      refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hkn => ?_
      simp only [Finset.mem_Ico] at hk hkn
      have hnk : 2 * n ≤ k := by omega
      have hlt : 2 * n < p ^ k := lt_of_le_of_lt hnk (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left hp.two_le k))
      exact Tsum_eq_zero_of_lt hlt
    rw [hsplit1, hsplit2]
    zify
    have hdiff : 3 * (∑ k ∈ Finset.Ico 1 (3 * n), (Tsum n (p ^ k) : ℤ)) +
          (∑ k ∈ Finset.Ico 1 (3 * n), (Tsum (3 * n) (p ^ k) : ℤ)) -
          3 * (∑ k ∈ Finset.Ico 1 (3 * n), (Tsum (2 * n) (p ^ k) : ℤ)) =
        ∑ k ∈ Finset.Ico 1 (3 * n), Sd n (p ^ k) := by
      simp only [Sd, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 (3 * n), Sd n (p ^ k) :=
      Finset.sum_nonneg fun k _ => Sd_nonneg n (p ^ k) (pow_pos hp.pos k)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma macMahonA_pos (n : ℕ) : 0 < macMahonA n := by
  unfold macMahonA
  exact Nat.div_pos (Nat.le_of_dvd (mul_pos (pow_pos (hyperfactorial_pos _) 3)
    (hyperfactorial_pos _)) (hyperfactorial_cube_dvd n)) (pow_pos (hyperfactorial_pos _) 3)

lemma macMahonA_mul_hyperfactorial (n : ℕ) :
    macMahonA n * (hyperfactorial (2 * n)) ^ 3 =
      (hyperfactorial n) ^ 3 * hyperfactorial (3 * n) :=
  Nat.div_mul_cancel (hyperfactorial_cube_dvd n)

lemma two_dvd_macMahonA_odd {n : ℕ} (hn : Odd n) : 2 ∣ macMahonA n := by
  have hn1 : 1 ≤ n := by
    rcases hn with ⟨m, rfl⟩; omega
  have hmul := macMahonA_mul_hyperfactorial n
  have hfac := congrArg (fun x => x.factorization 2) hmul
  simp only [Nat.factorization_mul (macMahonA_pos n).ne'
      (pow_ne_zero 3 (hyperfactorial_pos (2 * n)).ne'),
    Nat.factorization_mul (pow_ne_zero 3 (hyperfactorial_pos n).ne')
      (hyperfactorial_pos (3 * n)).ne',
    Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hfac
  rw [factorization_hyperfactorial n 2 Nat.prime_two,
    factorization_hyperfactorial (2 * n) 2 Nat.prime_two,
    factorization_hyperfactorial (3 * n) 2 Nat.prime_two] at hfac
  have hsplit1 : ∑ k ∈ Finset.Ico 1 n, Tsum n (2 ^ k) =
      ∑ k ∈ Finset.Ico 1 (3 * n), Tsum n (2 ^ k) := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hkn => ?_
    simp only [Finset.mem_Ico] at hk hkn
    exact Tsum_eq_zero_of_lt (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have hsplit2 : ∑ k ∈ Finset.Ico 1 (2 * n), Tsum (2 * n) (2 ^ k) =
      ∑ k ∈ Finset.Ico 1 (3 * n), Tsum (2 * n) (2 ^ k) := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hkn => ?_
    simp only [Finset.mem_Ico] at hk hkn
    exact Tsum_eq_zero_of_lt (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  rw [hsplit1, hsplit2] at hfac
  have hval : 1 ≤ (macMahonA n).factorization 2 := by
    have h1Z : ((macMahonA n).factorization 2 : ℤ) =
        ∑ k ∈ Finset.Ico 1 (3 * n), Sd n (2 ^ k) := by
      have hfacZ : ((macMahonA n).factorization 2 : ℤ) +
            3 * (∑ k ∈ Finset.Ico 1 (3 * n), (Tsum (2 * n) (2 ^ k) : ℤ)) =
          3 * (∑ k ∈ Finset.Ico 1 (3 * n), (Tsum n (2 ^ k) : ℤ)) +
            (∑ k ∈ Finset.Ico 1 (3 * n), (Tsum (3 * n) (2 ^ k) : ℤ)) := by
        exact_mod_cast hfac
      simp only [Sd, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      omega
    have hmem : 1 ∈ Finset.Ico 1 (3 * n) := by simp only [Finset.mem_Ico]; omega
    have hsum : ∑ k ∈ Finset.Ico 1 (3 * n), Sd n (2 ^ k) =
        Sd n 2 + ∑ k ∈ (Finset.Ico 1 (3 * n)).erase 1, Sd n (2 ^ k) := by
      rw [← Finset.add_sum_erase _ _ hmem]; simp
    have hrest : 0 ≤ ∑ k ∈ (Finset.Ico 1 (3 * n)).erase 1, Sd n (2 ^ k) :=
      Finset.sum_nonneg fun k _ => Sd_nonneg n (2 ^ k) (pow_pos (by omega) k)
    have hsd2 : Sd n 2 = 1 := Sd_two_of_odd hn
    omega
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (macMahonA_pos n).ne').mpr hval

/-! ### 3. Coprime hyperfactorial splitting and exact integer ratio identity -/

/-- Coprime part $H_p^*(m) = \prod_{1 \le t < m,\, p \nmid t} t^{m - t}$. -/
def hyperfactorialCoprime (m p : ℕ) : ℕ :=
  ∏ t ∈ (Finset.Ico 1 m).filter (fun t => ¬ p ∣ t), t ^ (m - t)

lemma coprime_hyperfactorialCoprime {m p : ℕ} (hp : p.Prime) :
    Nat.Coprime (hyperfactorialCoprime m p) p := by
  unfold hyperfactorialCoprime
  refine Nat.Coprime.prod_left fun t ht => ?_
  simp only [Finset.mem_filter] at ht
  exact ((hp.coprime_iff_not_dvd.mpr ht.2).symm).pow_left _

lemma sum_Ico_sub_eq_choose_two (N : ℕ) :
    ∑ s ∈ Finset.Ico 1 N, (N - s) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N' =>
      have hsub : ∀ s ∈ Finset.Ico 1 (N' + 1), N' + 2 - s = (N' + 1 - s) + 1 := by
        intro s hs
        simp only [Finset.mem_Ico] at hs
        omega
      change ∑ s ∈ Finset.Ico 1 (N' + 2), (N' + 2 - s) = (N' + 2) * (N' + 2 - 1) / 2
      rw [show N' + 2 - 1 = N' + 1 by omega]
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N' + 1) (fun s => N' + 2 - s),
        show N' + 2 - (N' + 1) = 1 by omega,
        Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ih, Finset.sum_const,
        Nat.card_Ico, smul_eq_mul, mul_one]
      have hdiv : 2 ∣ (N' + 1) * N' := (Nat.even_mul_pred_self (N' + 1)).two_dvd
      have hdiv2 : 2 ∣ (N' + 2) * (N' + 1) := (Nat.even_mul_pred_self (N' + 2)).two_dvd
      simp only [Nat.add_sub_cancel] at ih hdiv hdiv2 ⊢
      have h2a : 2 * ((N' + 1) * N' / 2) = (N' + 1) * N' := Nat.mul_div_cancel' hdiv
      have h2b : 2 * ((N' + 2) * (N' + 1) / 2) = (N' + 2) * (N' + 1) := Nat.mul_div_cancel' hdiv2
      nlinarith

lemma hyperfactorial_mul_prime (p N : ℕ) (hp : 0 < p) :
    hyperfactorial (p * N) =
      p ^ (p * (N * (N - 1) / 2)) * (hyperfactorial N) ^ p * hyperfactorialCoprime (p * N) p := by
  rw [hyperfactorial_eq_prod_pow (p * N), hyperfactorial_eq_prod_pow N]
  unfold hyperfactorialCoprime
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (p * N)) (fun t => p ∣ t)]
  have hdiv : ∏ t ∈ (Finset.Ico 1 (p * N)).filter (fun t => p ∣ t), t ^ (p * N - t) =
      ∏ s ∈ Finset.Ico 1 N, (p * s) ^ (p * (N - s)) := by
    refine Finset.prod_bij (fun t _ => t / p) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      have h1 : 1 ≤ t / p := Nat.div_pos (Nat.le_of_dvd ht.1.1 ht.2) hp
      have h2 : t / p < N := by
        rw [Nat.div_lt_iff_lt_mul hp]
        nlinarith [ht.1.2]
      exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_filter] at ht₁ ht₂
      calc t₁ = t₁ / p * p := (Nat.div_mul_cancel ht₁.2).symm
        _ = t₂ / p * p := by rw [heq]
        _ = t₂ := Nat.div_mul_cancel ht₂.2
    · intro s hs
      simp only [Finset.mem_Ico] at hs
      refine ⟨p * s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨by nlinarith [hs.1], Nat.mul_lt_mul_of_pos_left hs.2 hp⟩, dvd_mul_right p s⟩, ?_⟩
      exact Nat.mul_div_cancel_left s hp
    · intro t ht
      simp only [Finset.mem_filter] at ht
      have htp : p * (t / p) = t := Nat.mul_div_cancel' ht.2
      conv_lhs => rw [← htp]
      have hsub : p * N - p * (t / p) = p * (N - t / p) := (Nat.mul_sub_left_distrib p N (t / p)).symm
      rw [hsub]
  rw [hdiv]
  have hprod : ∏ s ∈ Finset.Ico 1 N, (p * s) ^ (p * (N - s)) =
      (∏ s ∈ Finset.Ico 1 N, p ^ (p * (N - s))) *
        (∏ s ∈ Finset.Ico 1 N, s ^ (N - s)) ^ p := by
    have hp1 : ∀ s ∈ Finset.Ico 1 N, (p * s) ^ (p * (N - s)) =
        p ^ (p * (N - s)) * (s ^ (N - s)) ^ p := by
      intro s _
      rw [mul_pow, ← pow_mul, mul_comm (N - s) p]
    rw [Finset.prod_congr rfl hp1, Finset.prod_mul_distrib, ← Finset.prod_pow]
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  have hexp : ∑ s ∈ Finset.Ico 1 N, p * (N - s) = p * (N * (N - 1) / 2) := by
    rw [← Finset.mul_sum, sum_Ico_sub_eq_choose_two]
  rw [hexp]

/-- Exact cleared integer identity:
$a(pN) \cdot H_p^*(2pN)^3 = a(N)^p \cdot H_p^*(pN)^3 \cdot H_p^*(3pN)$. -/
theorem macMahonA_mul_prime_identity (p N : ℕ) (hp : 0 < p) :
    macMahonA (p * N) * (hyperfactorialCoprime (2 * (p * N)) p) ^ 3 =
      (macMahonA N) ^ p * (hyperfactorialCoprime (p * N) p) ^ 3 *
        hyperfactorialCoprime (3 * (p * N)) p := by
  have hH1 := hyperfactorial_mul_prime p N hp
  have hH2 := hyperfactorial_mul_prime p (2 * N) hp
  have hH3 := hyperfactorial_mul_prime p (3 * N) hp
  rw [show p * (2 * N) = 2 * (p * N) by ring] at hH2
  rw [show p * (3 * N) = 3 * (p * N) by ring] at hH3
  have hexp_bal :
      3 * (p * (N * (N - 1) / 2)) + p * (3 * N * (3 * N - 1) / 2) =
        3 * (p * (2 * N * (2 * N - 1) / 2)) := by
    have d1 : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
    have d2 : 2 ∣ (2 * N) * (2 * N - 1) := (Nat.even_mul_pred_self (2 * N)).two_dvd
    have d3 : 2 ∣ (3 * N) * (3 * N - 1) := (Nat.even_mul_pred_self (3 * N)).two_dvd
    rcases d1 with ⟨a1, ha1⟩
    rcases d2 with ⟨a2, ha2⟩
    rcases d3 with ⟨a3, ha3⟩
    have hbal2 : 3 * (N * (N - 1)) + (3 * N) * (3 * N - 1) = 3 * ((2 * N) * (2 * N - 1)) := by
      cases N with
      | zero => simp
      | succ n =>
        have h1 : n + 1 - 1 = n := by omega
        have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        have h3 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        rw [h1, h2, h3]
        ring
    have ha1' : N * (N - 1) / 2 = a1 := by rw [ha1, Nat.mul_div_cancel_left _ (by omega)]
    have ha2' : 2 * N * (2 * N - 1) / 2 = a2 := by rw [ha2, Nat.mul_div_cancel_left _ (by omega)]
    have ha3' : 3 * N * (3 * N - 1) / 2 = a3 := by rw [ha3, Nat.mul_div_cancel_left _ (by omega)]
    rw [ha1', ha2', ha3']
    have : 3 * a1 + a3 = 3 * a2 := by omega
    nlinarith
  have hpos_cancel : 0 < p ^ (3 * (p * (2 * N * (2 * N - 1) / 2))) *
      (hyperfactorial (2 * N)) ^ (3 * p) :=
    mul_pos (pow_pos hp _) (pow_pos (hyperfactorial_pos _) _)
  apply Nat.eq_of_mul_eq_mul_right hpos_cancel
  calc
    macMahonA (p * N) * (hyperfactorialCoprime (2 * (p * N)) p) ^ 3 *
        (p ^ (3 * (p * (2 * N * (2 * N - 1) / 2))) * (hyperfactorial (2 * N)) ^ (3 * p))
        = macMahonA (p * N) *
            (p ^ (p * (2 * N * (2 * N - 1) / 2)) * (hyperfactorial (2 * N)) ^ p *
              hyperfactorialCoprime (2 * (p * N)) p) ^ 3 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          ring
    _ = macMahonA (p * N) * (hyperfactorial (2 * (p * N))) ^ 3 := by rw [← hH2]
    _ = (hyperfactorial (p * N)) ^ 3 * hyperfactorial (3 * (p * N)) :=
          macMahonA_mul_hyperfactorial (p * N)
    _ = (p ^ (p * (N * (N - 1) / 2)) * (hyperfactorial N) ^ p *
          hyperfactorialCoprime (p * N) p) ^ 3 *
          (p ^ (p * (3 * N * (3 * N - 1) / 2)) * (hyperfactorial (3 * N)) ^ p *
            hyperfactorialCoprime (3 * (p * N)) p) := by rw [hH1, hH3]
    _ = p ^ (3 * (p * (N * (N - 1) / 2)) + p * (3 * N * (3 * N - 1) / 2)) *
          ((hyperfactorial N) ^ 3 * hyperfactorial (3 * N)) ^ p *
          (hyperfactorialCoprime (p * N) p) ^ 3 * hyperfactorialCoprime (3 * (p * N)) p := by
          simp only [mul_pow, ← pow_mul, pow_add]
          rw [show hyperfactorial N ^ (p * 3) = hyperfactorial N ^ (3 * p) by ring_nf]
          ring
    _ = p ^ (3 * (p * (2 * N * (2 * N - 1) / 2))) *
          (macMahonA N * (hyperfactorial (2 * N)) ^ 3) ^ p *
          (hyperfactorialCoprime (p * N) p) ^ 3 * hyperfactorialCoprime (3 * (p * N)) p := by
          rw [hexp_bal, macMahonA_mul_hyperfactorial N]
    _ = (macMahonA N) ^ p * (hyperfactorialCoprime (p * N) p) ^ 3 *
          hyperfactorialCoprime (3 * (p * N)) p *
          (p ^ (3 * (p * (2 * N * (2 * N - 1) / 2))) * (hyperfactorial (2 * N)) ^ (3 * p)) := by
          rw [mul_pow, ← pow_mul]
          ring

theorem two_dvd_macMahonA_of_pos {n : ℕ} (hn : 1 ≤ n) : 2 ∣ macMahonA n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · have hm_eq : n = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      have h2m := ih m hm_lt hm1
      have hid := macMahonA_mul_prime_identity 2 m (by omega)
      rw [← hm_eq] at hid
      have hdvd_rhs : 2 ∣ macMahonA m ^ 2 * (hyperfactorialCoprime n 2) ^ 3 *
          hyperfactorialCoprime (3 * n) 2 := by
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow h2m (by omega)) _) _
      rw [← hid] at hdvd_rhs
      have hcop : Nat.Coprime 2 ((hyperfactorialCoprime (2 * n) 2) ^ 3) :=
        ((coprime_hyperfactorialCoprime (m := 2 * n) Nat.prime_two).symm).pow_right 3
      exact hcop.dvd_of_dvd_mul_right hdvd_rhs
    · exact two_dvd_macMahonA_odd hodd

lemma four_dvd_macMahonA_sq {N : ℕ} (hN : 1 ≤ N) : 2 ^ 2 ∣ (macMahonA N) ^ 2 := by
  have h2 : 2 ∣ macMahonA N := two_dvd_macMahonA_of_pos hN
  simpa using pow_dvd_pow_of_dvd h2 2

/-! ### 4. Unit-group lifting of $H_p^*(m)$ and paired factorization $T(u) T(M - u) = A(x)^u B(x)^M$ -/

lemma isUnit_natCast_zmod_pow {p E t : ℕ} (hp : p.Prime) (ht : ¬ p ∣ t) :
    IsUnit (t : ZMod (p ^ E)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr ht).symm.pow_right E

private lemma geom_sum_mul_one_sub {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    (1 - y) * (∑ i ∈ Finset.range n, y ^ i) = 1 - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma isUnit_one_sub_of_pow_eq_zero {R : Type*} [CommRing R] {y : R} {E : ℕ} (hy : y ^ E = 0) :
    IsUnit (1 - y) := by
  have hgeom := geom_sum_mul_one_sub y E
  rw [hy, sub_zero] at hgeom
  exact ⟨⟨1 - y, ∑ i ∈ Finset.range E, y ^ i, hgeom, by rw [mul_comm, hgeom]⟩, rfl⟩

lemma zmod_pow_dvd_of_nat_pow_dvd {p E k M : ℕ} (hk : p ^ k ∣ M) :
    (p : ZMod (p ^ E)) ^ k ∣ (M : ZMod (p ^ E)) := by
  rcases hk with ⟨q, rfl⟩
  refine ⟨(q : ZMod (p ^ E)), ?_⟩
  push_cast
  ring

lemma zmod_pow_eq_zero_of_le {p E a : ℕ} (ha : E ≤ a) :
    (p : ZMod (p ^ E)) ^ a = 0 := by
  have hsplit : a = E + (a - E) := by omega
  rw [hsplit, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

lemma zmod_pow_mul_pow_eq_zero {p E a b : ℕ} (hab : E ≤ a + b) :
    (p : ZMod (p ^ E)) ^ a * (p : ZMod (p ^ E)) ^ b = 0 := by
  rw [← pow_add]
  exact zmod_pow_eq_zero_of_le hab

/-- Clean non-dependent unit power wrapper in `(ZMod (p ^ E))ˣ`. -/
noncomputable def unitPow (p E t : ℕ) (z : ℤ) (hp : p.Prime) : (ZMod (p ^ E))ˣ :=
  if h : ¬ p ∣ t then (isUnit_natCast_zmod_pow (E := E) hp h).unit ^ z else 1

lemma unitPow_eq_one_of_dvd {p E t : ℕ} (z : ℤ) (hp : p.Prime) (ht : p ∣ t) :
    unitPow p E t z hp = 1 := by
  simp [unitPow, ht]

lemma unitPow_eq_of_not_dvd {p E t : ℕ} (z : ℤ) (hp : p.Prime) (ht : ¬ p ∣ t) :
    unitPow p E t z hp = (isUnit_natCast_zmod_pow (E := E) hp ht).unit ^ z := by
  simp [unitPow, ht]

lemma unitPow_add {p E t : ℕ} (z₁ z₂ : ℤ) (hp : p.Prime) :
    unitPow p E t (z₁ + z₂) hp = unitPow p E t z₁ hp * unitPow p E t z₂ hp := by
  by_cases h : p ∣ t
  · simp [unitPow, h]
  · simp [unitPow, h, zpow_add]

lemma unitPow_inv {p E t : ℕ} (z : ℤ) (hp : p.Prime) :
    (unitPow p E t z hp)⁻¹ = unitPow p E t (-z) hp := by
  by_cases h : p ∣ t
  · simp [unitPow, h]
  · simp [unitPow, h, zpow_neg]

lemma unitPow_pow_nat {p E t k : ℕ} (z : ℤ) (hp : p.Prime) :
    (unitPow p E t z hp) ^ k = unitPow p E t (z * k) hp := by
  by_cases h : p ∣ t
  · simp [unitPow, h]
  · simp [unitPow, h, ← zpow_natCast, ← zpow_mul]

lemma unitPow_val_nat {p E t k : ℕ} (hp : p.Prime) :
    ((unitPow p E t (k : ℕ) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) =
      if ¬ p ∣ t then (t : ZMod (p ^ E)) ^ k else 1 := by
  by_cases h : p ∣ t
  · simp [unitPow, h]
  · simp [unitPow, h, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-- Unit-group lift of $H_p^*(m)$ in `(ZMod (p ^ E))ˣ`. -/
noncomputable def hCoprimeUnit (p E m : ℕ) (hp : p.Prime) : (ZMod (p ^ E))ˣ :=
  ∏ t ∈ Finset.Ico 0 m, unitPow p E t ((m - t : ℕ) : ℤ) hp

lemma val_hCoprimeUnit (p E m : ℕ) (hp : p.Prime) :
    ((hCoprimeUnit p E m hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) =
      (hyperfactorialCoprime m p : ZMod (p ^ E)) := by
  unfold hCoprimeUnit hyperfactorialCoprime
  rw [Units.coe_prod, Nat.cast_prod]
  have hzero : (∏ t ∈ Finset.Ico 0 m, ((unitPow p E t ((m - t : ℕ) : ℤ) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E))) =
      ∏ t ∈ Finset.Ico 1 m, ((unitPow p E t ((m - t : ℕ) : ℤ) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) := by
    cases m with
    | zero => simp
    | succ m' =>
      have hIco : Finset.Ico 0 (m' + 1) = insert 0 (Finset.Ico 1 (m' + 1)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp), unitPow_eq_one_of_dvd _ hp (dvd_zero p), Units.val_one, one_mul]
  rw [hzero]
  have hite : (∏ t ∈ Finset.Ico 1 m, ((unitPow p E t ((m - t : ℕ) : ℤ) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E))) =
      ∏ t ∈ Finset.Ico 1 m, (if ¬ p ∣ t then (t : ZMod (p ^ E)) ^ (m - t) else 1) := by
    refine Finset.prod_congr rfl fun t _ => unitPow_val_nat hp
  rw [hite, ← Finset.prod_filter]
  refine Finset.prod_congr rfl fun t _ => by push_cast; rfl

/-- Factor $T(u) = u^{-u} (M+u)^{2u-M} (2M+u)^{M-u}$ in `(ZMod (p ^ E))ˣ`. -/
noncomputable def Tunit (p E M u : ℕ) (hp : p.Prime) : (ZMod (p ^ E))ˣ :=
  unitPow p E u (-(u : ℤ)) hp *
    unitPow p E (M + u) (2 * (u : ℤ) - (M : ℤ)) hp *
    unitPow p E (2 * M + u) ((M : ℤ) - (u : ℤ)) hp

lemma Tunit_zero (p E M : ℕ) (hp : p.Prime) (hM : p ∣ M) :
    Tunit p E M 0 hp = 1 := by
  unfold Tunit
  rw [unitPow_eq_one_of_dvd _ hp (dvd_zero p), add_zero, add_zero,
    unitPow_eq_one_of_dvd _ hp hM,
    unitPow_eq_one_of_dvd _ hp (dvd_mul_of_dvd_right hM 2),
    one_mul, one_mul]

lemma ratio_unit_eq_prod_Tunit (p E M : ℕ) (hp : p.Prime) (hM : p ∣ M) :
    (hCoprimeUnit p E M hp) ^ 3 * hCoprimeUnit p E (3 * M) hp *
        ((hCoprimeUnit p E (2 * M) hp) ^ 3)⁻¹ =
      ∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp := by
  cases M with
  | zero => simp [hCoprimeUnit]
  | succ M' =>
    set M := M' + 1
    have hsplit1 : Finset.Ico 0 (2 * M) = Finset.Ico 0 M ∪ Finset.Ico M (2 * M) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hsplit2 : Finset.Ico 0 (3 * M) = Finset.Ico 0 (2 * M) ∪ Finset.Ico (2 * M) (3 * M) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj1 : Disjoint (Finset.Ico 0 M) (Finset.Ico M (2 * M)) :=
      Finset.Ico_disjoint_Ico_consecutive 0 M (2 * M)
    have hdisj2 : Disjoint (Finset.Ico 0 (2 * M)) (Finset.Ico (2 * M) (3 * M)) :=
      Finset.Ico_disjoint_Ico_consecutive 0 (2 * M) (3 * M)
    have hshift1 : ∀ m, (∏ t ∈ Finset.Ico M (2 * M), unitPow p E t ((m - t : ℕ) : ℤ) hp) =
        ∏ u ∈ Finset.Ico 0 M, unitPow p E (M + u) ((m - (M + u) : ℕ) : ℤ) hp := by
      intro m
      refine Finset.prod_bij (fun t _ => t - M) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu
        exact ⟨M + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        rw [show M + (t - M) = t by omega]
    have hshift2 : (∏ t ∈ Finset.Ico (2 * M) (3 * M), unitPow p E t ((3 * M - t : ℕ) : ℤ) hp) =
        ∏ u ∈ Finset.Ico 0 M, unitPow p E (2 * M + u) ((M - u : ℕ) : ℤ) hp := by
      refine Finset.prod_bij (fun t _ => t - 2 * M) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu
        exact ⟨2 * M + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        rw [show 2 * M + (t - 2 * M) = t by omega, show 3 * M - t = M - (t - 2 * M) by omega]
    have hIco01 : Finset.Ico 0 M = insert 0 (Finset.Ico 1 M) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hprod0 : ∏ u ∈ Finset.Ico 0 M, Tunit p E M u hp =
        ∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp := by
      rw [hIco01, Finset.prod_insert (by simp), Tunit_zero p E M hp hM, one_mul]
    rw [← hprod0]
    have hC1 : hCoprimeUnit p E M hp = ∏ u ∈ Finset.Ico 0 M, unitPow p E u ((M - u : ℕ) : ℤ) hp := rfl
    have hC2 : hCoprimeUnit p E (2 * M) hp =
        (∏ u ∈ Finset.Ico 0 M, unitPow p E u ((2 * M - u : ℕ) : ℤ) hp) *
        (∏ u ∈ Finset.Ico 0 M, unitPow p E (M + u) ((M - u : ℕ) : ℤ) hp) := by
      unfold hCoprimeUnit
      rw [hsplit1, Finset.prod_union hdisj1, hshift1 (2 * M)]
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      simp only [Finset.mem_Ico] at hu
      rw [show 2 * M - (M + u) = M - u by omega]
    have hC3 : hCoprimeUnit p E (3 * M) hp =
        (∏ u ∈ Finset.Ico 0 M, unitPow p E u ((3 * M - u : ℕ) : ℤ) hp) *
        (∏ u ∈ Finset.Ico 0 M, unitPow p E (M + u) ((2 * M - u : ℕ) : ℤ) hp) *
        (∏ u ∈ Finset.Ico 0 M, unitPow p E (2 * M + u) ((M - u : ℕ) : ℤ) hp) := by
      unfold hCoprimeUnit
      rw [hsplit2, Finset.prod_union hdisj2, hsplit1, Finset.prod_union hdisj1,
        hshift1 (3 * M), hshift2]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      simp only [Finset.mem_Ico] at hu
      rw [show 3 * M - (M + u) = 2 * M - u by omega]
    rw [hC1, hC2, hC3]
    simp only [mul_pow, mul_inv, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
      unitPow_pow_nat, unitPow_inv]
    simp only [mul_assoc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u hu => ?_
    simp only [Finset.mem_Ico] at hu
    unfold Tunit
    have hz0 : unitPow p E u (((M - u : ℕ) : ℤ) * ((3 : ℕ) : ℤ)) hp *
        (unitPow p E u ((3 * M - u : ℕ) : ℤ) hp *
          unitPow p E u (-(((2 * M - u : ℕ) : ℤ) * ((3 : ℕ) : ℤ))) hp) =
        unitPow p E u (-(u : ℤ)) hp := by
      rw [← unitPow_add, ← unitPow_add]
      congr 1
      push_cast
      omega
    have hz1 : unitPow p E (M + u) ((2 * M - u : ℕ) : ℤ) hp *
        unitPow p E (M + u) (-(((M - u : ℕ) : ℤ) * ((3 : ℕ) : ℤ))) hp =
        unitPow p E (M + u) (2 * (u : ℤ) - (M : ℤ)) hp := by
      rw [← unitPow_add]
      congr 1
      push_cast
      omega
    have hz2 : unitPow p E (2 * M + u) ((M - u : ℕ) : ℤ) hp =
        unitPow p E (2 * M + u) ((M : ℤ) - (u : ℤ)) hp := by
      congr 1
      omega
    rw [← hz0, ← hz1, ← hz2]
    ac_rfl

/-! ### 5. Algebraic pairing $T(u) T(M - u) = A(x)^u B(x)^M$ and nilpotent collapse -/

private lemma x_pow_E_eq_zero {p E M : ℕ} (hM : p ∣ M) (invU : ZMod (p ^ E)) :
    ((M : ZMod (p ^ E)) * invU) ^ E = 0 := by
  have hpM : (p : ZMod (p ^ E)) ∣ (M : ZMod (p ^ E)) := by
    simpa using zmod_pow_dvd_of_nat_pow_dvd (k := 1) (E := E) (by simpa using hM)
  rcases hpM with ⟨q, hq⟩
  rw [mul_pow, hq, mul_pow, zmod_pow_eq_zero_of_le (le_refl E), zero_mul, zero_mul]

lemma Tunit_mul_symm {p E M u : ℕ} (hp : p.Prime) (hM : p ∣ M) (_hE : 1 ≤ E)
    (huM : u < M) (hpu : ¬ p ∣ u) :
    let uZ : ZMod (p ^ E) := (u : ZMod (p ^ E))
    let invU : ZMod (p ^ E) := uZ⁻¹
    let x : ZMod (p ^ E) := (M : ZMod (p ^ E)) * invU
    let hx0 : x ^ E = 0 := x_pow_E_eq_zero hM invU
    let uDenA : (ZMod (p ^ E))ˣ :=
      (isUnit_one_sub_of_pow_eq_zero (y := -(2 * x)) (by rw [neg_pow, mul_pow, hx0, mul_zero, mul_zero])).unit *
        ((isUnit_one_sub_of_pow_eq_zero (y := 2 * x) (by rw [mul_pow, hx0, mul_zero])).unit) ^ 2
    let uDenB : (ZMod (p ^ E))ˣ :=
      (isUnit_one_sub_of_pow_eq_zero (y := x ^ 2)
        (by rw [← pow_mul, mul_comm 2 E, pow_mul, hx0, zero_pow (by omega)])).unit
    let deltaA : ZMod (p ^ E) := 3 * x ^ 3 * (x - 2) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ)
    let deltaB : ZMod (p ^ E) := (-3) * x ^ 2 * (uDenB⁻¹ : (ZMod (p ^ E))ˣ)
    ((Tunit p E M u hp * Tunit p E M (M - u) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) =
      (1 + deltaA) ^ u * (1 + deltaB) ^ M := by
  intro uZ invU x hx0 uDenA uDenB deltaA deltaB
  have hpu' : ¬ p ∣ (M - u) := by
    intro h
    have : M = (M - u) + u := (Nat.sub_add_cancel huM.le).symm
    exact hpu ((Nat.dvd_add_right h).mp (this ▸ hM))
  have hMu : ¬ p ∣ (M + u) := fun h => hpu ((Nat.dvd_add_right hM).mp h)
  have h2Mu : ¬ p ∣ (2 * M + u) := fun h => hpu ((Nat.dvd_add_right (dvd_mul_of_dvd_right hM 2)).mp h)
  have hMu' : ¬ p ∣ (M + (M - u)) := fun h => hpu' ((Nat.dvd_add_right hM).mp h)
  have h2Mu' : ¬ p ∣ (2 * M + (M - u)) := fun h => hpu' ((Nat.dvd_add_right (dvd_mul_of_dvd_right hM 2)).mp h)
  let U := (isUnit_natCast_zmod_pow (E := E) hp hpu).unit
  let negU := -U
  have hU_val : (U : ZMod (p ^ E)) = uZ := IsUnit.unit_spec _
  have hnegU_val : (negU : ZMod (p ^ E)) = -uZ := by simp [negU, hU_val]
  have hx_mul : uZ * x = (M : ZMod (p ^ E)) := by
    calc uZ * ((M : ZMod (p ^ E)) * invU) = (M : ZMod (p ^ E)) * (uZ * invU) := by ring
      _ = (M : ZMod (p ^ E)) * 1 := by rw [ZMod.mul_inv_of_unit uZ (isUnit_natCast_zmod_pow hp hpu)]
      _ = (M : ZMod (p ^ E)) := mul_one _
  have hx_c : ∀ c : ZMod (p ^ E), (c * x) ^ E = 0 := fun c => by rw [mul_pow, hx0, mul_zero]
  let U1p := (isUnit_one_sub_of_pow_eq_zero (y := -x) (by rw [neg_pow, hx0, mul_zero])).unit
  let U2p := (isUnit_one_sub_of_pow_eq_zero (y := -(2 * x)) (by rw [neg_pow, hx_c 2, mul_zero])).unit
  let U1m := (isUnit_one_sub_of_pow_eq_zero (y := x) hx0).unit
  let U2m := (isUnit_one_sub_of_pow_eq_zero (y := 2 * x) (hx_c 2)).unit
  let U3m := (isUnit_one_sub_of_pow_eq_zero (y := 3 * x) (hx_c 3)).unit
  have hU1p_v : (U1p : ZMod (p ^ E)) = 1 + x := by simp [U1p, sub_neg_eq_add]
  have hU2p_v : (U2p : ZMod (p ^ E)) = 1 + 2 * x := by simp [U2p, sub_neg_eq_add]
  have hU1m_v : (U1m : ZMod (p ^ E)) = 1 - x := IsUnit.unit_spec _
  have hU2m_v : (U2m : ZMod (p ^ E)) = 1 - 2 * x := IsUnit.unit_spec _
  have hU3m_v : (U3m : ZMod (p ^ E)) = 1 - 3 * x := IsUnit.unit_spec _
  have hUU1p : (isUnit_natCast_zmod_pow (E := E) hp hMu).unit = U * U1p := by
    ext
    simp only [Units.val_mul, IsUnit.unit_spec, hU_val, hU1p_v, Nat.cast_add]
    calc (M : ZMod (p ^ E)) + uZ = uZ + uZ * x := by rw [hx_mul]; ring
      _ = uZ * (1 + x) := by ring
  have hUU2p : (isUnit_natCast_zmod_pow (E := E) hp h2Mu).unit = U * U2p := by
    ext
    simp only [Units.val_mul, IsUnit.unit_spec, hU_val, hU2p_v, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    calc (2 : ZMod (p ^ E)) * (M : ZMod (p ^ E)) + uZ = uZ + 2 * (uZ * x) := by rw [hx_mul]; ring
      _ = uZ * (1 + 2 * x) := by ring
  have hUU1m : (isUnit_natCast_zmod_pow (E := E) hp hpu').unit = negU * U1m := by
    ext
    simp only [Units.val_mul, IsUnit.unit_spec, hnegU_val, hU1m_v, Nat.cast_sub huM.le]
    have h1 : (-uZ) * (1 - x) = -uZ + uZ * x := by ring
    rw [h1, hx_mul]; ring
  have hUU2m : (isUnit_natCast_zmod_pow (E := E) hp hMu').unit = negU * U2m := by
    ext
    simp only [Units.val_mul, IsUnit.unit_spec, hnegU_val, hU2m_v, Nat.cast_add, Nat.cast_sub huM.le]
    have h1 : (-uZ) * (1 - 2 * x) = -uZ + 2 * (uZ * x) := by ring
    rw [h1, hx_mul]; ring
  have hUU3m : (isUnit_natCast_zmod_pow (E := E) hp h2Mu').unit = negU * U3m := by
    ext
    simp only [Units.val_mul, IsUnit.unit_spec, hnegU_val, hU3m_v, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub huM.le]
    have h1 : (-uZ) * (1 - 3 * x) = -uZ + 3 * (uZ * x) := by ring
    rw [h1, hx_mul]; ring
  have hTu : Tunit p E M u hp = U1p ^ (2 * (u : ℤ) - (M : ℤ)) * U2p ^ ((M : ℤ) - (u : ℤ)) := by
    unfold Tunit
    rw [unitPow_eq_of_not_dvd _ hp hpu, unitPow_eq_of_not_dvd _ hp hMu,
      unitPow_eq_of_not_dvd _ hp h2Mu, hUU1p, hUU2p, mul_zpow, mul_zpow]
    have hU0 : U ^ (-(u : ℤ)) * U ^ (2 * (u : ℤ) - (M : ℤ)) * U ^ ((M : ℤ) - (u : ℤ)) = 1 := by
      rw [← zpow_add, ← zpow_add,
        show -(u : ℤ) + (2 * (u : ℤ) - (M : ℤ)) + ((M : ℤ) - (u : ℤ)) = 0 by ring, zpow_zero]
    have hre : U ^ (-(u : ℤ)) * (U ^ (2 * (u : ℤ) - (M : ℤ)) * U1p ^ (2 * (u : ℤ) - (M : ℤ))) *
          (U ^ ((M : ℤ) - (u : ℤ)) * U2p ^ ((M : ℤ) - (u : ℤ))) =
        (U ^ (-(u : ℤ)) * U ^ (2 * (u : ℤ) - (M : ℤ)) * U ^ ((M : ℤ) - (u : ℤ))) *
          (U1p ^ (2 * (u : ℤ) - (M : ℤ)) * U2p ^ ((M : ℤ) - (u : ℤ))) := by ac_rfl
    rw [hre, hU0, one_mul]
  have hTv : Tunit p E M (M - u) hp =
      U1m ^ ((u : ℤ) - (M : ℤ)) * U2m ^ ((M : ℤ) - 2 * (u : ℤ)) * U3m ^ (u : ℤ) := by
    unfold Tunit
    rw [unitPow_eq_of_not_dvd _ hp hpu', unitPow_eq_of_not_dvd _ hp hMu',
      unitPow_eq_of_not_dvd _ hp h2Mu', hUU1m, hUU2m, hUU3m, mul_zpow, mul_zpow, mul_zpow]
    have hsubZ : ((M - u : ℕ) : ℤ) = (M : ℤ) - (u : ℤ) := by omega
    rw [hsubZ]
    have he1 : 2 * ((M : ℤ) - (u : ℤ)) - (M : ℤ) = (M : ℤ) - 2 * (u : ℤ) := by ring
    have he2 : (M : ℤ) - ((M : ℤ) - (u : ℤ)) = (u : ℤ) := by ring
    have he3 : -((M : ℤ) - (u : ℤ)) = (u : ℤ) - (M : ℤ) := by ring
    rw [he1, he2, he3]
    have hnU0 : negU ^ ((u : ℤ) - (M : ℤ)) * negU ^ ((M : ℤ) - 2 * (u : ℤ)) * negU ^ (u : ℤ) = 1 := by
      rw [← zpow_add, ← zpow_add,
        show ((u : ℤ) - (M : ℤ)) + ((M : ℤ) - 2 * (u : ℤ)) + (u : ℤ) = 0 by ring, zpow_zero]
    have hre : (negU ^ ((u : ℤ) - (M : ℤ)) * U1m ^ ((u : ℤ) - (M : ℤ))) *
          (negU ^ ((M : ℤ) - 2 * (u : ℤ)) * U2m ^ ((M : ℤ) - 2 * (u : ℤ))) *
          (negU ^ (u : ℤ) * U3m ^ (u : ℤ)) =
        (negU ^ ((u : ℤ) - (M : ℤ)) * negU ^ ((M : ℤ) - 2 * (u : ℤ)) * negU ^ (u : ℤ)) *
          (U1m ^ ((u : ℤ) - (M : ℤ)) * U2m ^ ((M : ℤ) - 2 * (u : ℤ)) * U3m ^ (u : ℤ)) := by ac_rfl
    rw [hre, hnU0, one_mul]
  let Aunit : (ZMod (p ^ E))ˣ := (U1p ^ 2 * U1m * U3m) * (U2p * U2m ^ 2)⁻¹
  let Bunit : (ZMod (p ^ E))ˣ := (U2p * U2m) * (U1p * U1m)⁻¹
  have hprod_unit : Tunit p E M u hp * Tunit p E M (M - u) hp = Aunit ^ u * Bunit ^ M := by
    rw [hTu, hTv, ← zpow_natCast Aunit u, ← zpow_natCast Bunit M]
    simp only [Aunit, Bunit, mul_zpow, inv_zpow, mul_inv, ← zpow_natCast, ← zpow_mul]
    have eU1p : U1p ^ (((2 : ℕ) : ℤ) * (u : ℤ)) * U1p ^ (-(M : ℤ)) =
        U1p ^ (2 * (u : ℤ) - (M : ℤ)) := by
      rw [← zpow_add, show ((2 : ℕ) : ℤ) * (u : ℤ) + -(M : ℤ) = 2 * (u : ℤ) - (M : ℤ) by push_cast; ring]
    have eU2p : U2p ^ (-(u : ℤ)) * U2p ^ (M : ℤ) =
        U2p ^ ((M : ℤ) - (u : ℤ)) := by
      rw [← zpow_add, show -(u : ℤ) + (M : ℤ) = (M : ℤ) - (u : ℤ) by ring]
    have eU1m : U1m ^ (u : ℤ) * U1m ^ (-(M : ℤ)) =
        U1m ^ ((u : ℤ) - (M : ℤ)) := by
      rw [← zpow_add, show (u : ℤ) + -(M : ℤ) = (u : ℤ) - (M : ℤ) by ring]
    have eU2m : U2m ^ (-(((2 : ℕ) : ℤ) * (u : ℤ))) * U2m ^ (M : ℤ) =
        U2m ^ ((M : ℤ) - 2 * (u : ℤ)) := by
      rw [← zpow_add, show -(((2 : ℕ) : ℤ) * (u : ℤ)) + (M : ℤ) = (M : ℤ) - 2 * (u : ℤ) by push_cast; ring]
    symm
    calc (U1p ^ (((2 : ℕ) : ℤ) * (u : ℤ)) * U1m ^ (u : ℤ) * U3m ^ (u : ℤ) *
            ((U2p ^ (u : ℤ))⁻¹ * (U2m ^ (((2 : ℕ) : ℤ) * (u : ℤ)))⁻¹)) *
          (U2p ^ (M : ℤ) * U2m ^ (M : ℤ) * ((U1p ^ (M : ℤ))⁻¹ * (U1m ^ (M : ℤ))⁻¹))
        = (U1p ^ (((2 : ℕ) : ℤ) * (u : ℤ)) * (U1p ^ (M : ℤ))⁻¹) *
            ((U2p ^ (u : ℤ))⁻¹ * U2p ^ (M : ℤ)) *
            (U1m ^ (u : ℤ) * (U1m ^ (M : ℤ))⁻¹) *
            ((U2m ^ (((2 : ℕ) : ℤ) * (u : ℤ)))⁻¹ * U2m ^ (M : ℤ)) * U3m ^ (u : ℤ) := by ac_rfl
      _ = U1p ^ (2 * (u : ℤ) - (M : ℤ)) * U2p ^ ((M : ℤ) - (u : ℤ)) *
            (U1m ^ ((u : ℤ) - (M : ℤ)) * U2m ^ ((M : ℤ) - 2 * (u : ℤ)) * U3m ^ (u : ℤ)) := by
          simp only [← zpow_neg, eU1p, eU2p, eU1m, eU2m]; ac_rfl
  have hAval : (Aunit : ZMod (p ^ E)) = 1 + deltaA := by
    have huDenA : uDenA = U2p * U2m ^ 2 := rfl
    have hmulA : (uDenA : ZMod (p ^ E)) * (Aunit : ZMod (p ^ E)) =
        (uDenA : ZMod (p ^ E)) * (1 + deltaA) := by
      have h1 : (uDenA : ZMod (p ^ E)) * (Aunit : ZMod (p ^ E)) =
          ((U1p ^ 2 * U1m * U3m : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) := by
        rw [← Units.val_mul]
        congr 1
        rw [huDenA]
        calc (U2p * U2m ^ 2) * ((U1p ^ 2 * U1m * U3m) * (U2p * U2m ^ 2)⁻¹)
            = (U1p ^ 2 * U1m * U3m) * ((U2p * U2m ^ 2) * (U2p * U2m ^ 2)⁻¹) := by ac_rfl
          _ = U1p ^ 2 * U1m * U3m := by rw [mul_inv_cancel, mul_one]
      have h2 : (uDenA : ZMod (p ^ E)) * (1 + deltaA) =
          (uDenA : ZMod (p ^ E)) + 3 * x ^ 3 * (x - 2) := by
        simp only [deltaA, mul_add, mul_one]
        have htmp : (uDenA : ZMod (p ^ E)) * (3 * x ^ 3 * (x - 2) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ)) =
            3 * x ^ 3 * (x - 2) * ((uDenA : ZMod (p ^ E)) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ)) := by ring
        rw [htmp, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [h1, h2, huDenA]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, hU1p_v, hU2p_v, hU1m_v, hU2m_v, hU3m_v]
      ring
    exact uDenA.isUnit.mul_left_cancel hmulA
  have hBval : (Bunit : ZMod (p ^ E)) = 1 + deltaB := by
    have huDenB : uDenB = U1p * U1m := by
      ext; simp only [uDenB, IsUnit.unit_spec, Units.val_mul, hU1p_v, hU1m_v]; ring
    have hmulB : (uDenB : ZMod (p ^ E)) * (Bunit : ZMod (p ^ E)) =
        (uDenB : ZMod (p ^ E)) * (1 + deltaB) := by
      have h1 : (uDenB : ZMod (p ^ E)) * (Bunit : ZMod (p ^ E)) =
          ((U2p * U2m : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) := by
        rw [← Units.val_mul]
        congr 1
        rw [huDenB]
        calc (U1p * U1m) * ((U2p * U2m) * (U1p * U1m)⁻¹)
            = (U2p * U2m) * ((U1p * U1m) * (U1p * U1m)⁻¹) := by ac_rfl
          _ = U2p * U2m := by rw [mul_inv_cancel, mul_one]
      have h2 : (uDenB : ZMod (p ^ E)) * (1 + deltaB) =
          (uDenB : ZMod (p ^ E)) + (-3) * x ^ 2 := by
        simp only [deltaB, mul_add, mul_one]
        have htmp : (uDenB : ZMod (p ^ E)) * ((-3) * x ^ 2 * (uDenB⁻¹ : (ZMod (p ^ E))ˣ)) =
            (-3) * x ^ 2 * ((uDenB : ZMod (p ^ E)) * (uDenB⁻¹ : (ZMod (p ^ E))ˣ)) := by ring
        rw [htmp, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [h1, h2, huDenB]
      simp only [Units.val_mul, hU1p_v, hU2p_v, hU1m_v, hU2m_v]
      ring
    exact uDenB.isUnit.mul_left_cancel hmulB
  rw [hprod_unit, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hAval, hBval]

/-! ### 6. Nilpotent collapse and sum of $u^{-2}$ divisibility -/

lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {d : R} (hd : d * d = 0) (m : ℕ) :
    (1 + d) ^ m = 1 + (m : R) * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    calc (1 + (m : R) * d) * (1 + d) = 1 + ((m : R) + 1) * d + (m : R) * (d * d) := by ring
      _ = 1 + ((m + 1 : ℕ) : R) * d := by rw [hd]; push_cast; ring

lemma prod_one_add_mul_of_sq_eq_zero {α R : Type*} [DecidableEq α] [CommRing R] (s : Finset α)
    {c : R} (hc : c * c = 0) (f : α → R) :
    ∏ i ∈ s, (1 + c * f i) = 1 + c * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih]
    calc (1 + c * f a) * (1 + c * ∑ i ∈ s, f i)
        = 1 + c * (f a + ∑ i ∈ s, f i) + (c * c) * (f a * ∑ i ∈ s, f i) := by ring
      _ = 1 + c * (f a + ∑ i ∈ s, f i) := by rw [hc, zero_mul, add_zero]

private lemma Tunit_mul_symm_collapse {p E M u : ℕ} (hp : p.Prime) (hM : p ∣ M) (hE : 1 ≤ E)
    (huM : u < M) (hpu : ¬ p ∣ u)
    (h4 : (3 : ZMod (p ^ E)) * ((M : ZMod (p ^ E)) * (u : ZMod (p ^ E))⁻¹) ^ 4 = 0)
    (hdA2 : ∀ (d : ZMod (p ^ E)), ((M : ZMod (p ^ E)) * (u : ZMod (p ^ E))⁻¹) ^ 3 * 3 ∣ d → d * d = 0)
    (hdB2 : ∀ (d : ZMod (p ^ E)), ((M : ZMod (p ^ E)) * (u : ZMod (p ^ E))⁻¹) ^ 2 * 3 ∣ d → d * d = 0)
    (hdAB : ∀ (d1 d2 : ZMod (p ^ E)),
      ((M : ZMod (p ^ E)) * (u : ZMod (p ^ E))⁻¹) ^ 3 * 3 ∣ d1 →
      ((M : ZMod (p ^ E)) * (u : ZMod (p ^ E))⁻¹) ^ 2 * 3 ∣ d2 → d1 * d2 = 0)
    (hM4 : (3 : ZMod (p ^ E)) * (M : ZMod (p ^ E)) * ((M : ZMod (p ^ E)) * (u : ZMod (p ^ E))⁻¹) ^ 4 = 0) :
    ((Tunit p E M u hp * Tunit p E M (M - u) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) =
      1 + (-9 * (M : ZMod (p ^ E)) ^ 3) * (u : ZMod (p ^ E))⁻¹ ^ 2 := by
  have hmain := Tunit_mul_symm hp hM hE huM hpu
  dsimp only at hmain
  set uZ : ZMod (p ^ E) := (u : ZMod (p ^ E))
  set invU : ZMod (p ^ E) := uZ⁻¹
  set x : ZMod (p ^ E) := (M : ZMod (p ^ E)) * invU
  set hx0 : x ^ E = 0 := x_pow_E_eq_zero hM invU
  set uDenA : (ZMod (p ^ E))ˣ :=
    (isUnit_one_sub_of_pow_eq_zero (y := -(2 * x)) (by rw [neg_pow, mul_pow, hx0, mul_zero, mul_zero])).unit *
      ((isUnit_one_sub_of_pow_eq_zero (y := 2 * x) (by rw [mul_pow, hx0, mul_zero])).unit) ^ 2
  set uDenB : (ZMod (p ^ E))ˣ :=
    (isUnit_one_sub_of_pow_eq_zero (y := x ^ 2)
      (by rw [← pow_mul, mul_comm 2 E, pow_mul, hx0, zero_pow (by omega)])).unit
  set deltaA : ZMod (p ^ E) := 3 * x ^ 3 * (x - 2) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ)
  set deltaB : ZMod (p ^ E) := (-3) * x ^ 2 * (uDenB⁻¹ : (ZMod (p ^ E))ˣ)
  have hdA_dvd : x ^ 3 * 3 ∣ deltaA := ⟨(x - 2) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ), by simp [deltaA]; ring⟩
  have hdB_dvd : x ^ 2 * 3 ∣ deltaB := ⟨-(uDenB⁻¹ : (ZMod (p ^ E))ˣ), by simp [deltaB]; ring⟩
  have hdA_sq : deltaA * deltaA = 0 := hdA2 deltaA hdA_dvd
  have hdB_sq : deltaB * deltaB = 0 := hdB2 deltaB hdB_dvd
  have hdAB_mul : deltaA * deltaB = 0 := hdAB deltaA deltaB hdA_dvd hdB_dvd
  have hA_eq : deltaA = -6 * x ^ 3 := by
    have hden_val : (uDenA : ZMod (p ^ E)) = (1 + 2 * x) * (1 - 2 * x) ^ 2 := by
      simp [uDenA, Units.val_mul, Units.val_pow_eq_pow_val, sub_neg_eq_add]
    have hmul : (uDenA : ZMod (p ^ E)) * deltaA = (uDenA : ZMod (p ^ E)) * (-6 * x ^ 3) := by
      have hL : (uDenA : ZMod (p ^ E)) * deltaA = 3 * x ^ 3 * (x - 2) := by
        simp only [deltaA]
        calc (uDenA : ZMod (p ^ E)) * (3 * x ^ 3 * (x - 2) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ))
            = 3 * x ^ 3 * (x - 2) * ((uDenA : ZMod (p ^ E)) * (uDenA⁻¹ : (ZMod (p ^ E))ˣ)) := by ring
          _ = 3 * x ^ 3 * (x - 2) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have hR : (uDenA : ZMod (p ^ E)) * (-6 * x ^ 3) =
          -6 * x ^ 3 + (3 * x ^ 4) * (4 + 8 * x - 16 * x ^ 2) := by
        rw [hden_val]; ring
      have hL' : 3 * x ^ 3 * (x - 2) = -6 * x ^ 3 + (3 * x ^ 4) * 1 := by ring
      rw [hL, hL', hR, h4, zero_mul, zero_mul]
    exact uDenA.isUnit.mul_left_cancel hmul
  have hMB_eq : (M : ZMod (p ^ E)) * deltaB = -3 * (M : ZMod (p ^ E)) * x ^ 2 := by
    have hden_val : (uDenB : ZMod (p ^ E)) = 1 - x ^ 2 := by simp [uDenB]
    have hmul : (uDenB : ZMod (p ^ E)) * ((M : ZMod (p ^ E)) * deltaB) =
        (uDenB : ZMod (p ^ E)) * (-3 * (M : ZMod (p ^ E)) * x ^ 2) := by
      have hL : (uDenB : ZMod (p ^ E)) * ((M : ZMod (p ^ E)) * deltaB) = -3 * (M : ZMod (p ^ E)) * x ^ 2 := by
        simp only [deltaB]
        calc (uDenB : ZMod (p ^ E)) * ((M : ZMod (p ^ E)) * ((-3) * x ^ 2 * (uDenB⁻¹ : (ZMod (p ^ E))ˣ)))
            = (-3) * (M : ZMod (p ^ E)) * x ^ 2 *
                ((uDenB : ZMod (p ^ E)) * (uDenB⁻¹ : (ZMod (p ^ E))ˣ)) := by ring
          _ = -3 * (M : ZMod (p ^ E)) * x ^ 2 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have hR : (uDenB : ZMod (p ^ E)) * (-3 * (M : ZMod (p ^ E)) * x ^ 2) =
          -3 * (M : ZMod (p ^ E)) * x ^ 2 + (3 * (M : ZMod (p ^ E)) * x ^ 4) := by
        rw [hden_val]; ring
      rw [hL, hR, hM4, add_zero]
    exact uDenB.isUnit.mul_left_cancel hmul
  rw [hmain, one_add_pow_of_sq_eq_zero hdA_sq u, one_add_pow_of_sq_eq_zero hdB_sq M]
  have hmul_AB : (1 + uZ * deltaA) * (1 + (M : ZMod (p ^ E)) * deltaB) =
      1 + uZ * deltaA + (M : ZMod (p ^ E)) * deltaB := by
    calc (1 + uZ * deltaA) * (1 + (M : ZMod (p ^ E)) * deltaB)
        = 1 + uZ * deltaA + (M : ZMod (p ^ E)) * deltaB + uZ * (M : ZMod (p ^ E)) * (deltaA * deltaB) := by ring
      _ = 1 + uZ * deltaA + (M : ZMod (p ^ E)) * deltaB := by rw [hdAB_mul, mul_zero, add_zero]
  rw [hmul_AB, hA_eq, hMB_eq]
  have hux : uZ * x = (M : ZMod (p ^ E)) := by
    calc uZ * ((M : ZMod (p ^ E)) * invU) = (M : ZMod (p ^ E)) * (uZ * invU) := by ring
      _ = (M : ZMod (p ^ E)) := by rw [ZMod.mul_inv_of_unit uZ (isUnit_natCast_zmod_pow hp hpu), mul_one]
  calc 1 + uZ * (-6 * x ^ 3) + -3 * (M : ZMod (p ^ E)) * x ^ 2
      = 1 + (-6) * (uZ * x) * x ^ 2 + (-3) * (M : ZMod (p ^ E)) * x ^ 2 := by ring
    _ = 1 + (-9) * (M : ZMod (p ^ E)) * x ^ 2 := by rw [hux]; ring
    _ = 1 + (-9 * (M : ZMod (p ^ E)) ^ 3) * invU ^ 2 := by simp [x]; ring

/-- Unified pair collapse for all primes `p` and exponents `E`:
    requires only `E ≤ 1 + 4*(k+1)` when `3 ∣ (3 : ZMod (p^E))` (and `E ≤ 4*(k+1)` when `p ≠ 3`,
    or `E ≤ 2 + 4*(k+1)` for `p = 3`!). Specifically, taking `(3 : ZMod (p^E))`-free bounds
    plus `E ≤ (k + 1) * 4` (for `p ≠ 3`) or `E ≤ 4 * k + 5` (for `p = 3`)! -/
private lemma Tunit_pair_collapse_of_le {p E M k u : ℕ} (hp : p.Prime) (hM : p ∣ M)
    (hMk1 : p ^ (k + 1) ∣ M) (hE : 1 ≤ E) (huM : u < M)
    (h4 : (3 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4) = 0)
    (h5 : (3 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 5) = 0)
    (h6 : (9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4) = 0) :
    ((Tunit p E M u hp * Tunit p E M (M - u) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) =
      1 + (-9 * (M : ZMod (p ^ E)) ^ 3) * (if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0) := by
  by_cases hpu : p ∣ u
  · have hpu' : p ∣ (M - u) := Nat.dvd_sub hM hpu
    simp [Tunit, unitPow, hpu, hpu', dvd_add hM hpu, dvd_add (dvd_mul_of_dvd_right hM 2) hpu,
      dvd_add hM hpu', dvd_add (dvd_mul_of_dvd_right hM 2) hpu']
  · rw [if_pos hpu]
    have hM_dvd_Z : (p : ZMod (p ^ E)) ^ (k + 1) ∣ (M : ZMod (p ^ E)) :=
      zmod_pow_dvd_of_nat_pow_dvd hMk1
    rcases hM_dvd_Z with ⟨q, hq⟩
    refine Tunit_mul_symm_collapse hp hM hE huM hpu ?_ ?_ ?_ ?_ ?_
    · rw [hq]
      calc (3 : ZMod (p ^ E)) * ((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 4
          = ((3 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4)) * (q ^ 4 * (u : ZMod (p ^ E))⁻¹ ^ 4) := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ = 0 := by rw [h4, zero_mul]
    · intro d ⟨y, hy⟩
      rw [hy, hq]
      have h6_0 : (9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 6) = 0 := by
        calc (9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 6)
            = ((9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 2) := by
                rw [mul_assoc, ← pow_add, show (k + 1) * 4 + (k + 1) * 2 = (k + 1) * 6 by ring]
          _ = 0 := by rw [h6, zero_mul]
      calc (((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 3 * 3 * y) *
            (((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 3 * 3 * y)
          = ((9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 6)) *
              (q ^ 6 * (u : ZMod (p ^ E))⁻¹ ^ 6 * y ^ 2) := by
              rw [mul_pow, mul_pow, ← pow_mul]
              have hp6 : (p : ZMod (p ^ E)) ^ ((k + 1) * 3) * (p : ZMod (p ^ E)) ^ ((k + 1) * 3) =
                  (p : ZMod (p ^ E)) ^ ((k + 1) * 6) := by
                rw [← pow_add, show (k + 1) * 3 + (k + 1) * 3 = (k + 1) * 6 by ring]
              calc (p : ZMod (p ^ E)) ^ ((k + 1) * 3) * q ^ 3 * (u : ZMod (p ^ E))⁻¹ ^ 3 * 3 * y *
                    ((p : ZMod (p ^ E)) ^ ((k + 1) * 3) * q ^ 3 * (u : ZMod (p ^ E))⁻¹ ^ 3 * 3 * y)
                  = 9 * ((p : ZMod (p ^ E)) ^ ((k + 1) * 3) * (p : ZMod (p ^ E)) ^ ((k + 1) * 3)) *
                      (q ^ 6 * (u : ZMod (p ^ E))⁻¹ ^ 6 * y ^ 2) := by ring
                _ = 9 * (p : ZMod (p ^ E)) ^ ((k + 1) * 6) *
                      (q ^ 6 * (u : ZMod (p ^ E))⁻¹ ^ 6 * y ^ 2) := by rw [hp6]
        _ = 0 := by rw [h6_0, zero_mul]
    · intro d ⟨y, hy⟩
      rw [hy, hq]
      calc (((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 2 * 3 * y) *
            (((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 2 * 3 * y)
          = ((9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4)) *
              (q ^ 4 * (u : ZMod (p ^ E))⁻¹ ^ 4 * y ^ 2) := by
              rw [mul_pow, mul_pow, ← pow_mul]
              have hp4 : (p : ZMod (p ^ E)) ^ ((k + 1) * 2) * (p : ZMod (p ^ E)) ^ ((k + 1) * 2) =
                  (p : ZMod (p ^ E)) ^ ((k + 1) * 4) := by
                rw [← pow_add, show (k + 1) * 2 + (k + 1) * 2 = (k + 1) * 4 by ring]
              calc (p : ZMod (p ^ E)) ^ ((k + 1) * 2) * q ^ 2 * (u : ZMod (p ^ E))⁻¹ ^ 2 * 3 * y *
                    ((p : ZMod (p ^ E)) ^ ((k + 1) * 2) * q ^ 2 * (u : ZMod (p ^ E))⁻¹ ^ 2 * 3 * y)
                  = 9 * ((p : ZMod (p ^ E)) ^ ((k + 1) * 2) * (p : ZMod (p ^ E)) ^ ((k + 1) * 2)) *
                      (q ^ 4 * (u : ZMod (p ^ E))⁻¹ ^ 4 * y ^ 2) := by ring
                _ = 9 * (p : ZMod (p ^ E)) ^ ((k + 1) * 4) *
                      (q ^ 4 * (u : ZMod (p ^ E))⁻¹ ^ 4 * y ^ 2) := by rw [hp4]
        _ = 0 := by rw [h6, zero_mul]
    · intro d1 d2 ⟨y1, hy1⟩ ⟨y2, hy2⟩
      rw [hy1, hy2, hq]
      have h5_9 : (9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 5) = 0 := by
        calc (9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 5)
            = ((9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4)) * (p : ZMod (p ^ E)) ^ (k + 1) := by
                rw [mul_assoc, ← pow_add, show (k + 1) * 4 + (k + 1) = (k + 1) * 5 by ring]
          _ = 0 := by rw [h6, zero_mul]
      calc (((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 3 * 3 * y1) *
            (((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 2 * 3 * y2)
          = ((9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 5)) *
              (q ^ 5 * (u : ZMod (p ^ E))⁻¹ ^ 5 * y1 * y2) := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
              have hp5 : (p : ZMod (p ^ E)) ^ ((k + 1) * 3) * (p : ZMod (p ^ E)) ^ ((k + 1) * 2) =
                  (p : ZMod (p ^ E)) ^ ((k + 1) * 5) := by
                rw [← pow_add, show (k + 1) * 3 + (k + 1) * 2 = (k + 1) * 5 by ring]
              calc (p : ZMod (p ^ E)) ^ ((k + 1) * 3) * q ^ 3 * (u : ZMod (p ^ E))⁻¹ ^ 3 * 3 * y1 *
                    ((p : ZMod (p ^ E)) ^ ((k + 1) * 2) * q ^ 2 * (u : ZMod (p ^ E))⁻¹ ^ 2 * 3 * y2)
                  = 9 * ((p : ZMod (p ^ E)) ^ ((k + 1) * 3) * (p : ZMod (p ^ E)) ^ ((k + 1) * 2)) *
                      (q ^ 5 * (u : ZMod (p ^ E))⁻¹ ^ 5 * y1 * y2) := by ring
                _ = 9 * (p : ZMod (p ^ E)) ^ ((k + 1) * 5) *
                      (q ^ 5 * (u : ZMod (p ^ E))⁻¹ ^ 5 * y1 * y2) := by rw [hp5]
        _ = 0 := by rw [h5_9, zero_mul]
    · rw [hq]
      calc (3 : ZMod (p ^ E)) * ((p : ZMod (p ^ E)) ^ (k + 1) * q) *
            ((p : ZMod (p ^ E)) ^ (k + 1) * q * (u : ZMod (p ^ E))⁻¹) ^ 4
          = ((3 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 5)) * (q ^ 5 * (u : ZMod (p ^ E))⁻¹ ^ 4) := by
              rw [mul_pow, mul_pow, ← pow_mul]
              have hp5 : (p : ZMod (p ^ E)) ^ (k + 1) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4) =
                  (p : ZMod (p ^ E)) ^ ((k + 1) * 5) := by
                rw [← pow_add, show k + 1 + (k + 1) * 4 = (k + 1) * 5 by ring]
              calc 3 * ((p : ZMod (p ^ E)) ^ (k + 1) * q) *
                    ((p : ZMod (p ^ E)) ^ ((k + 1) * 4) * q ^ 4 * (u : ZMod (p ^ E))⁻¹ ^ 4)
                  = 3 * ((p : ZMod (p ^ E)) ^ (k + 1) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4)) *
                      (q ^ 5 * (u : ZMod (p ^ E))⁻¹ ^ 4) := by ring
                _ = 3 * (p : ZMod (p ^ E)) ^ ((k + 1) * 5) *
                      (q ^ 5 * (u : ZMod (p ^ E))⁻¹ ^ 4) := by rw [hp5]
        _ = 0 := by rw [h5, zero_mul]

lemma sum_sq_mul_six (m : ℕ) :
    6 * (∑ v ∈ Finset.range (m + 1), v ^ 2) = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma pow_dvd_sum_sq_not_dvd {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    p ^ a ∣ 6 * (∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, v ^ 2) := by
  have hsplit : ∑ v ∈ Finset.range (p ^ a), v ^ 2 =
      (∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, v ^ 2) +
      (∑ v ∈ Finset.range (p ^ a) with p ∣ v, v ^ 2) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hdiv_part : ∑ v ∈ Finset.range (p ^ a) with p ∣ v, v ^ 2 =
      p ^ 2 * ∑ w ∈ Finset.range (p ^ (a - 1)), w ^ 2 := by
    have hbij : ∑ v ∈ Finset.range (p ^ a) with p ∣ v, v ^ 2 =
        ∑ w ∈ Finset.range (p ^ (a - 1)), (p * w) ^ 2 := by
      refine Finset.sum_bij (fun v _ => v / p) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
        rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← pow_succ', show a - 1 + 1 = a by omega]
        exact hv.1
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_filter] at hv₁ hv₂
        calc v₁ = v₁ / p * p := (Nat.div_mul_cancel hv₁.2).symm
          _ = v₂ / p * p := by rw [heq]
          _ = v₂ := Nat.div_mul_cancel hv₂.2
      · intro w hw
        simp only [Finset.mem_range] at hw
        refine ⟨p * w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right p w⟩,
          Nat.mul_div_cancel_left w hp.pos⟩
        calc p * w < p * p ^ (a - 1) := Nat.mul_lt_mul_of_pos_left hw hp.pos
          _ = p ^ (a - 1 + 1) := by rw [← Nat.pow_succ']
          _ = p ^ a := by rw [show a - 1 + 1 = a by omega]
      · intro v hv
        simp only [Finset.mem_filter] at hv
        rw [Nat.mul_div_cancel' hv.2]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  have htotal : p ^ a ∣ 6 * ∑ v ∈ Finset.range (p ^ a), v ^ 2 := by
    have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hm : p ^ a = (p ^ a - 1) + 1 := (Nat.sub_add_cancel hpa1).symm
    rw [hm, sum_sq_mul_six (p ^ a - 1), ← hm]
    exact ⟨(p ^ a - 1) * (2 * (p ^ a - 1) + 1), by ring⟩
  have hsub_part : p ^ a ∣ 6 * (p ^ 2 * ∑ w ∈ Finset.range (p ^ (a - 1)), w ^ 2) := by
    rcases eq_or_lt_of_le ha with rfl | _
    · simp only [Nat.sub_self, pow_zero, pow_one]
      exact ⟨6 * p * ∑ w ∈ Finset.range 1, w ^ 2, by ring⟩
    · have hpa_sub : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ p hp.pos
      have hm : p ^ (a - 1) = (p ^ (a - 1) - 1) + 1 := (Nat.sub_add_cancel hpa_sub).symm
      have hd : p ^ (a - 1) ∣ 6 * ∑ w ∈ Finset.range (p ^ (a - 1)), w ^ 2 := by
        rw [hm, sum_sq_mul_six (p ^ (a - 1) - 1), ← hm]
        exact ⟨(p ^ (a - 1) - 1) * (2 * (p ^ (a - 1) - 1) + 1), by ring⟩
      have hd2 : p ^ (a + 1) ∣ p ^ 2 * (6 * ∑ w ∈ Finset.range (p ^ (a - 1)), w ^ 2) := by
        rw [show a + 1 = 2 + (a - 1) by omega, pow_add]
        exact mul_dvd_mul_left _ hd
      have hd3 : p ^ a ∣ p ^ (a + 1) := pow_dvd_pow p (by omega)
      have hd4 := dvd_trans hd3 hd2
      simpa [mul_left_comm, mul_comm, mul_assoc] using hd4
  have hmul6 : 6 * ∑ v ∈ Finset.range (p ^ a), v ^ 2 =
      6 * (∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, v ^ 2) +
      6 * (p ^ 2 * ∑ w ∈ Finset.range (p ^ (a - 1)), w ^ 2) := by
    rw [hsplit, hdiv_part, mul_add]
  exact (Nat.dvd_add_left hsub_part).mp (hmul6 ▸ htotal)

lemma sum_inv_sq_eq_sum_sq_zmod {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, (v : ZMod (p ^ a))⁻¹ ^ 2) =
      ∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, (v : ZMod (p ^ a)) ^ 2 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have h1 : (∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, (v : ZMod (p ^ a))⁻¹ ^ 2) =
      ∑ x : (ZMod (p ^ a))ˣ, ((x⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) ^ 2 := by
    refine Finset.sum_bij (fun v hv => (isUnit_natCast_zmod_pow (E := a) hp (Finset.mem_filter.mp hv).2).unit) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hv₁ hv₂
      have hv12 : (v₁ : ZMod (p ^ a)) = (v₂ : ZMod (p ^ a)) := by
        have := congrArg Units.val heq
        simpa [IsUnit.unit_spec] using this
      have hval := congrArg ZMod.val hv12
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hv₁.1, Nat.mod_eq_of_lt hv₂.1] using hval
    · intro x _
      set v := (x : ZMod (p ^ a)).val
      have hv_lt : v < p ^ a := ZMod.val_lt _
      have hpu : ¬ p ∣ v := by
        intro hdv
        have hux : IsUnit (v : ZMod (p ^ a)) := by simp [v]
        have hcop := (ZMod.isUnit_iff_coprime v (p ^ a)).mp hux
        have hpdvd : p ∣ Nat.gcd v (p ^ a) := dvd_gcd hdv (dvd_pow_self p (by omega))
        rw [hcop] at hpdvd
        exact hp.not_dvd_one hpdvd
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hpu⟩, ?_⟩
      ext; simp [v]
    · intro v hv
      have hpu := (Finset.mem_filter.mp hv).2
      set U := (isUnit_natCast_zmod_pow (E := a) hp hpu).unit
      have hU : (U : ZMod (p ^ a)) = (v : ZMod (p ^ a)) := IsUnit.unit_spec _
      have hinv : ((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = (v : ZMod (p ^ a))⁻¹ := by
        have hmul : (v : ZMod (p ^ a)) * (v : ZMod (p ^ a))⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ (isUnit_natCast_zmod_pow hp hpu)
        have hmul' : (U : ZMod (p ^ a)) * (v : ZMod (p ^ a))⁻¹ = 1 := hU ▸ hmul
        have hmulU : (U : ZMod (p ^ a)) * ((U⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        exact U.isUnit.mul_left_cancel (hmul'.trans hmulU.symm) |>.symm
      rw [hinv]
  have h2 : ∑ x : (ZMod (p ^ a))ˣ, ((x⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) ^ 2 =
      ∑ x : (ZMod (p ^ a))ˣ, (x : ZMod (p ^ a)) ^ 2 :=
    Equiv.sum_comp (Equiv.inv (ZMod (p ^ a))ˣ) (fun x : (ZMod (p ^ a))ˣ => (x : ZMod (p ^ a)) ^ 2)
  have h3 : (∑ x : (ZMod (p ^ a))ˣ, (x : ZMod (p ^ a)) ^ 2) =
      ∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, (v : ZMod (p ^ a)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun v hv => (isUnit_natCast_zmod_pow (E := a) hp (Finset.mem_filter.mp hv).2).unit) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hv₁ hv₂
      have hv12 : (v₁ : ZMod (p ^ a)) = (v₂ : ZMod (p ^ a)) := by
        have := congrArg Units.val heq
        simpa [IsUnit.unit_spec] using this
      have hval := congrArg ZMod.val hv12
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hv₁.1, Nat.mod_eq_of_lt hv₂.1] using hval
    · intro x _
      set v := (x : ZMod (p ^ a)).val
      have hv_lt : v < p ^ a := ZMod.val_lt _
      have hpu : ¬ p ∣ v := by
        intro hdv
        have hux : IsUnit (v : ZMod (p ^ a)) := by simp [v]
        have hcop := (ZMod.isUnit_iff_coprime v (p ^ a)).mp hux
        have hpdvd : p ∣ Nat.gcd v (p ^ a) := dvd_gcd hdv (dvd_pow_self p (by omega))
        rw [hcop] at hpdvd
        exact hp.not_dvd_one hpdvd
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hpu⟩, ?_⟩
      ext; simp [v]
    · intro v hv
      simp [IsUnit.unit_spec]
  rw [h1, h2, h3]

private lemma sum_range_mul_eq_sum_sum {R : Type*} [AddCommMonoid R] (Q q : ℕ) (f : ℕ → R) :
    ∑ u ∈ Finset.range (Q * q), f u =
      ∑ j ∈ Finset.range Q, ∑ v ∈ Finset.range q, f (j * q + v) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma sum_inv_sq_block_zmod {p a L E : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (haE : a ≤ E)
    (hL : p ^ a ∣ L) :
    ZMod.castHom (pow_dvd_pow p haE) (ZMod (p ^ a))
        (∑ u ∈ Finset.Ico 1 L, if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0) =
      ((L / p ^ a : ℕ) : ZMod (p ^ a)) *
        ∑ v ∈ Finset.range (p ^ a) with ¬ p ∣ v, (v : ZMod (p ^ a)) ^ 2 := by
  set q := p ^ a
  have hq_pos : 0 < q := pow_pos hp.pos a
  have hcast_inv : ∀ u : ℕ, ¬ p ∣ u →
      ZMod.castHom (pow_dvd_pow p haE) (ZMod q) ((u : ZMod (p ^ E))⁻¹) = (u : ZMod q)⁻¹ := by
    intro u hu
    have hmul : (u : ZMod q) * ZMod.castHom (pow_dvd_pow p haE) (ZMod q) ((u : ZMod (p ^ E))⁻¹) = 1 := by
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p haE) (ZMod q))
        (ZMod.mul_inv_of_unit (u : ZMod (p ^ E)) (isUnit_natCast_zmod_pow hp hu))
      simpa [map_mul, map_natCast, map_one] using h1
    have hmul2 : (u : ZMod q) * (u : ZMod q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (u : ZMod q) (isUnit_natCast_zmod_pow hp hu)
    exact (isUnit_natCast_zmod_pow hp hu).mul_left_cancel (hmul.trans hmul2.symm)
  have hIco_range : (∑ u ∈ Finset.Ico 1 L, if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0) =
      ∑ u ∈ Finset.range L, if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0 := by
    cases L with
    | zero => simp
    | succ L' =>
      have h0 : Finset.range (L' + 1) = insert 0 (Finset.Ico 1 (L' + 1)) := by
        ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp), if_neg (by simp [dvd_zero]), zero_add]
  rw [hIco_range, map_sum]
  have hmap : ∑ u ∈ Finset.range L,
      ZMod.castHom (pow_dvd_pow p haE) (ZMod q) (if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0) =
      ∑ u ∈ Finset.range L, if ¬ p ∣ u then (u : ZMod q)⁻¹ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : p ∣ u
    · simp [hu]
    · simp [hu, map_pow, hcast_inv u hu]
  rw [hmap]
  rcases hL with ⟨Q, rfl⟩
  have hQ : q * Q / q = Q := Nat.mul_div_cancel_left Q hq_pos
  rw [hQ, mul_comm q Q, sum_range_mul_eq_sum_sum]
  have hblock : ∀ j ∈ Finset.range Q,
      (∑ v ∈ Finset.range q, if ¬ p ∣ (j * q + v) then ((j * q + v : ℕ) : ZMod q)⁻¹ ^ 2 else 0) =
        ∑ v ∈ Finset.range q with ¬ p ∣ v, (v : ZMod q)⁻¹ ^ 2 := by
    intro j _
    have hcongr : ∀ v ∈ Finset.range q,
        (if ¬ p ∣ (j * q + v) then ((j * q + v : ℕ) : ZMod q)⁻¹ ^ 2 else 0) =
          if ¬ p ∣ v then (v : ZMod q)⁻¹ ^ 2 else 0 := by
      intro v _
      have hpq : p ∣ j * q := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) j
      have hiff : p ∣ (j * q + v) ↔ p ∣ v := Nat.dvd_add_right hpq
      have hz : ((j * q + v : ℕ) : ZMod q) = (v : ZMod q) := by
        push_cast
        have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
        rw [hq0, mul_zero, zero_add]
      by_cases hv : p ∣ v
      · have hjv : p ∣ j * q + v := hiff.mpr hv
        simp [hv, hjv]
      · have hjv : ¬ p ∣ j * q + v := fun h => hv (hiff.mp h)
        simp [hv, hjv, hz]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_filter]
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_inv_sq_eq_sum_sq_zmod hp ha]

lemma zmod_pow_dvd_of_castHom_eq_zero {p a E : ℕ} (haE : a ≤ E) (hp : 0 < p)
    {x : ZMod (p ^ E)} (hx : ZMod.castHom (pow_dvd_pow p haE) (ZMod (p ^ a)) x = 0) :
    (p : ZMod (p ^ E)) ^ a ∣ x := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne'⟩
  have hval : ((x.val : ℕ) : ZMod (p ^ a)) = 0 := by
    have h1 : ZMod.castHom (pow_dvd_pow p haE) (ZMod (p ^ a)) (x.val : ZMod (p ^ E)) = 0 := by
      rw [ZMod.natCast_zmod_val]; exact hx
    simpa [map_natCast] using h1
  have hdvd : p ^ a ∣ x.val := (ZMod.natCast_eq_zero_iff x.val (p ^ a)).mp hval
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ZMod (p ^ E)), ?_⟩
  calc x = (x.val : ZMod (p ^ E)) := (ZMod.natCast_zmod_val x).symm
    _ = ((p ^ a * q : ℕ) : ZMod (p ^ E)) := by rw [hq]
    _ = (p : ZMod (p ^ E)) ^ a * (q : ZMod (p ^ E)) := by push_cast; ring

/-! ### 7. Reduction of $T(u) \pmod p$ for odd primes -/

private lemma castHom_Tunit_eq_one_mod_prime {p E M u : ℕ} (hp : p.Prime) (hM : p ∣ M)
    (hE : 1 ≤ E) :
    ZMod.castHom (dvd_pow_self p (by omega : E ≠ 0)) (ZMod p)
      ((Tunit p E M u hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) = 1 := by
  let f := ZMod.castHom (dvd_pow_self p (by omega : E ≠ 0)) (ZMod p)
  by_cases hpu : p ∣ u
  · have hMu : p ∣ M + u := dvd_add hM hpu
    have h2Mu : p ∣ 2 * M + u := dvd_add (dvd_mul_of_dvd_right hM 2) hpu
    have hT1 : Tunit p E M u hp = 1 := by
      unfold Tunit
      rw [unitPow_eq_one_of_dvd _ hp hpu, unitPow_eq_one_of_dvd _ hp hMu,
        unitPow_eq_one_of_dvd _ hp h2Mu, one_mul, one_mul]
    rw [hT1, Units.val_one, map_one]
  · have hMu : ¬ p ∣ (M + u) := fun h => hpu ((Nat.dvd_add_right hM).mp h)
    have h2Mu : ¬ p ∣ (2 * M + u) := fun h => hpu ((Nat.dvd_add_right (dvd_mul_of_dvd_right hM 2)).mp h)
    have hM0 : f (M : ZMod (p ^ E)) = 0 := by
      change ZMod.castHom (dvd_pow_self p (by omega : E ≠ 0)) (ZMod p) (M : ZMod (p ^ E)) = 0
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact hM
    let fu : (ZMod (p ^ E))ˣ →* (ZMod p)ˣ := Units.map f.toMonoidHom
    let up : (ZMod p)ˣ := fu (isUnit_natCast_zmod_pow (E := E) hp hpu).unit
    have hu_eq1 : fu (isUnit_natCast_zmod_pow (E := E) hp hMu).unit = up := by
      ext
      simp only [fu, up, Units.coe_map, IsUnit.unit_spec]
      change f ((M + u : ℕ) : ZMod (p ^ E)) = f (u : ZMod (p ^ E))
      rw [Nat.cast_add, map_add, hM0, zero_add]
    have hu_eq2 : fu (isUnit_natCast_zmod_pow (E := E) hp h2Mu).unit = up := by
      ext
      simp only [fu, up, Units.coe_map, IsUnit.unit_spec]
      change f ((2 * M + u : ℕ) : ZMod (p ^ E)) = f (u : ZMod (p ^ E))
      rw [Nat.cast_add, Nat.cast_mul, map_add, map_mul, hM0, mul_zero, zero_add]
    have hprod_u : fu (Tunit p E M u hp) = 1 := by
      unfold Tunit
      rw [unitPow_eq_of_not_dvd _ hp hpu, unitPow_eq_of_not_dvd _ hp hMu,
        unitPow_eq_of_not_dvd _ hp h2Mu, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
        hu_eq1, hu_eq2, ← zpow_add, ← zpow_add,
        show -(u : ℤ) + (2 * (u : ℤ) - (M : ℤ)) + ((M : ℤ) - (u : ℤ)) = 0 by ring, zpow_zero]
    have hval := congrArg Units.val hprod_u
    exact hval

private lemma R_eq_one_of_R_sq_eq_one {p E M : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    (hE : 1 ≤ E) (hM : p ∣ M)
    (hR_sq : ((∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) ^ 2 = 1) :
    ((∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) = 1 := by
  set Rval : ZMod (p ^ E) := ((∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E))
  have hR_mod_p : ZMod.castHom (dvd_pow_self p (by omega : E ≠ 0)) (ZMod p) Rval = 1 := by
    have hprod_val : Rval = ∏ u ∈ Finset.Ico 1 M, ((Tunit p E M u hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) := by
      simp [Rval, Units.coe_prod]
    rw [hprod_val, map_prod]
    refine Finset.prod_eq_one fun u _ => castHom_Tunit_eq_one_mod_prime hp hM hE
  have hRp1_ne : ZMod.castHom (dvd_pow_self p (by omega : E ≠ 0)) (ZMod p) (Rval + 1) ≠ 0 := by
    rw [map_add, map_one, hR_mod_p]
    intro h0
    have h2 : (2 : ZMod p) = 0 := by linear_combination h0
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hRp1_unit : IsUnit (Rval + 1) := by
    have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
    have hndvd : ¬ p ∣ (Rval + 1).val := by
      intro hdv
      apply hRp1_ne
      have h1 : ZMod.castHom (dvd_pow_self p (by omega : E ≠ 0)) (ZMod p)
          ((Rval + 1).val : ZMod (p ^ E)) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdv
      simpa [ZMod.natCast_zmod_val] using h1
    rw [← ZMod.natCast_zmod_val (Rval + 1), ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right E
  have hmul0 : (Rval + 1) * (Rval - 1) = 0 := by
    calc (Rval + 1) * (Rval - 1) = Rval ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [hR_sq]
      _ = 0 := sub_self 1
  have hsub0 : Rval - 1 = 0 := by
    rcases hRp1_unit with ⟨u, hu⟩
    have h1 : (u⁻¹ : (ZMod (p ^ E))ˣ) * ((u : ZMod (p ^ E)) * (Rval - 1)) = 0 := by
      rw [hu, hmul0, mul_zero]
    simpa [← mul_assoc] using h1
  exact sub_eq_zero.mp hsub0

/-! ### 8. Main Theorems: `p ≥ 5`, `p = 3`, `p = 2`, and unified `bala_A008793_supercongruence` -/

/-- For every prime $p \ge 5$, $N \ge 1$, and $k$ with $p^k \mid N$,
    $H_p^*(pN)^3 H_p^*(3pN) \equiv H_p^*(2pN)^3 \pmod{p^{4k+4}}$. -/
theorem ratio_coprime_congruence_ge5 {p N k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hN : 1 ≤ N) (hk : p ^ k ∣ N) :
    ((hyperfactorialCoprime (p * N) p : ZMod (p ^ (4 * k + 4))) ^ 3 *
        hyperfactorialCoprime (3 * (p * N)) p) =
      (hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ (4 * k + 4))) ^ 3 := by
  set M := p * N
  set E := 4 * k + 4
  have hE1 : 1 ≤ E := by omega
  have hMk1 : p ^ (k + 1) ∣ M := by rw [pow_succ']; exact mul_dvd_mul_left p hk
  have hM : p ∣ M := dvd_mul_right p N
  set R : (ZMod (p ^ E))ˣ :=
    (hCoprimeUnit p E M hp) ^ 3 * hCoprimeUnit p E (3 * M) hp * ((hCoprimeUnit p E (2 * M) hp) ^ 3)⁻¹
  have hR_prod : R = ∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp := ratio_unit_eq_prod_Tunit p E M hp hM
  have hR_sq : (R : ZMod (p ^ E)) ^ 2 = 1 := by
    have hbij : ∏ u ∈ Finset.Ico 1 M, Tunit p E M (M - u) hp = ∏ u ∈ Finset.Ico 1 M, Tunit p E M u hp := by
      refine Finset.prod_bij (fun u _ => M - u) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
      · intro v hv; simp only [Finset.mem_Ico] at hv; exact ⟨M - v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u _; rfl
    have hsq_unit : R ^ 2 = ∏ u ∈ Finset.Ico 1 M, (Tunit p E M u hp * Tunit p E M (M - u) hp) := by
      rw [sq, hR_prod]
      conv_lhs => rhs; rw [← hbij]
      rw [← Finset.prod_mul_distrib]
    have hR2_val := congrArg Units.val hsq_unit
    rw [Units.val_pow_eq_pow_val, Units.coe_prod] at hR2_val
    have h4 : (3 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4) = 0 := by
      rw [zmod_pow_eq_zero_of_le (by omega : E ≤ (k + 1) * 4), mul_zero]
    have h5 : (3 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 5) = 0 := by
      rw [zmod_pow_eq_zero_of_le (by omega : E ≤ (k + 1) * 5), mul_zero]
    have h6 : (9 : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ ((k + 1) * 4) = 0 := by
      rw [zmod_pow_eq_zero_of_le (by omega : E ≤ (k + 1) * 4), mul_zero]
    have hterm : ∀ u ∈ Finset.Ico 1 M,
        ((Tunit p E M u hp * Tunit p E M (M - u) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) =
          1 + (-9 * (M : ZMod (p ^ E)) ^ 3) * (if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0) := by
      intro u hu
      simp only [Finset.mem_Ico] at hu
      exact Tunit_pair_collapse_of_le hp hM hMk1 hE1 hu.2 h4 h5 h6
    have hM_dvd_Z : (p : ZMod (p ^ E)) ^ (k + 1) ∣ (M : ZMod (p ^ E)) := zmod_pow_dvd_of_nat_pow_dvd hMk1
    have hM6_zero : (-9 * (M : ZMod (p ^ E)) ^ 3) * (-9 * (M : ZMod (p ^ E)) ^ 3) = 0 := by
      rcases hM_dvd_Z with ⟨q, hq⟩
      rw [hq]
      have hp0 : (p : ZMod (p ^ E)) ^ ((k + 1) * 6) = 0 :=
        zmod_pow_eq_zero_of_le (by omega : E ≤ (k + 1) * 6)
      calc (-9 * ((p : ZMod (p ^ E)) ^ (k + 1) * q) ^ 3) *
            (-9 * ((p : ZMod (p ^ E)) ^ (k + 1) * q) ^ 3)
          = (p : ZMod (p ^ E)) ^ ((k + 1) * 6) * (81 * q ^ 6) := by
              rw [mul_pow, ← pow_mul]; ring
        _ = 0 := by rw [hp0, zero_mul]
    rw [hR2_val, Finset.prod_congr rfl hterm, prod_one_add_mul_of_sq_eq_zero _ hM6_zero]
    have hcast_sum := sum_inv_sq_block_zmod hp (a := k + 1) (E := E) (L := M) (by omega)
      (by omega) hMk1
    have h6_cop : Nat.Coprime (p ^ (k + 1)) 6 := by
      have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact ((hp.coprime_iff_not_dvd.mpr h2).mul_right (hp.coprime_iff_not_dvd.mpr h3)).pow_left (k + 1)
    have hdvd_sumN : p ^ (k + 1) ∣ ∑ v ∈ Finset.range (p ^ (k + 1)) with ¬ p ∣ v, v ^ 2 :=
      h6_cop.dvd_of_dvd_mul_left (pow_dvd_sum_sq_not_dvd hp (by omega))
    have hsum_zero : ((∑ v ∈ Finset.range (p ^ (k + 1)) with ¬ p ∣ v, v ^ 2 : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_sumN
    have hsum_zero' : (∑ v ∈ Finset.range (p ^ (k + 1)) with ¬ p ∣ v, (v : ZMod (p ^ (k + 1))) ^ 2) = 0 := by
      simpa using hsum_zero
    rw [hsum_zero', mul_zero] at hcast_sum
    have hdvd_S : (p : ZMod (p ^ E)) ^ (k + 1) ∣
        ∑ u ∈ Finset.Ico 1 M, (if ¬ p ∣ u then (u : ZMod (p ^ E))⁻¹ ^ 2 else 0) :=
      zmod_pow_dvd_of_castHom_eq_zero (by omega) hp.pos hcast_sum
    rcases hdvd_S with ⟨y, hy⟩
    rcases hM_dvd_Z with ⟨q, hq⟩
    rw [hy, hq]
    have hmul0 : (p : ZMod (p ^ E)) ^ ((k + 1) * 3) * (p : ZMod (p ^ E)) ^ (k + 1) = 0 :=
      zmod_pow_mul_pow_eq_zero (by omega : E ≤ (k + 1) * 3 + (k + 1))
    calc 1 + -9 * ((p : ZMod (p ^ E)) ^ (k + 1) * q) ^ 3 * ((p : ZMod (p ^ E)) ^ (k + 1) * y)
        = 1 + ((p : ZMod (p ^ E)) ^ ((k + 1) * 3) * (p : ZMod (p ^ E)) ^ (k + 1)) * (-9 * q ^ 3 * y) := by
            rw [mul_pow, ← pow_mul]; ring
      _ = 1 := by rw [hmul0, zero_mul, add_zero]
  have hR_one : (R : ZMod (p ^ E)) = 1 := by
    have h := R_eq_one_of_R_sq_eq_one hp (by omega) hE1 hM (hR_prod ▸ hR_sq)
    exact hR_prod ▸ h
  have hR_mul : (R : ZMod (p ^ E)) * ((hCoprimeUnit p E (2 * M) hp) ^ 3 : (ZMod (p ^ E))ˣ) =
      ((hCoprimeUnit p E M hp ^ 3 * hCoprimeUnit p E (3 * M) hp : (ZMod (p ^ E))ˣ) : ZMod (p ^ E)) := by
    rw [← Units.val_mul]; congr 1; simp [R, mul_assoc]
  rw [hR_one, one_mul] at hR_mul
  simpa [Units.val_mul, Units.val_pow_eq_pow_val, val_hCoprimeUnit] using hR_mul.symm

/-- Sharper `p = 3` coprime ratio congruence: modulo `3 ^ (4 * k + 5)` when `3 ^ k ∣ N`. -/
theorem ratio_coprime_congruence_three {N k : ℕ} (_hN : 1 ≤ N) (hk : 3 ^ k ∣ N) :
    ((hyperfactorialCoprime (3 * N) 3 : ZMod (3 ^ (4 * k + 5))) ^ 3 *
        hyperfactorialCoprime (3 * (3 * N)) 3) =
      (hyperfactorialCoprime (2 * (3 * N)) 3 : ZMod (3 ^ (4 * k + 5))) ^ 3 := by
  set M := 3 * N
  set E := 4 * k + 5
  have hp : Nat.Prime 3 := Nat.prime_three
  have hE1 : 1 ≤ E := by omega
  have hMk1 : 3 ^ (k + 1) ∣ M := by rw [pow_succ']; exact mul_dvd_mul_left 3 hk
  have hM : 3 ∣ M := dvd_mul_right 3 N
  set R : (ZMod (3 ^ E))ˣ :=
    (hCoprimeUnit 3 E M hp) ^ 3 * hCoprimeUnit 3 E (3 * M) hp * ((hCoprimeUnit 3 E (2 * M) hp) ^ 3)⁻¹
  have hR_prod : R = ∏ u ∈ Finset.Ico 1 M, Tunit 3 E M u hp := ratio_unit_eq_prod_Tunit 3 E M hp hM
  have hR_sq : (R : ZMod (3 ^ E)) ^ 2 = 1 := by
    have hbij : ∏ u ∈ Finset.Ico 1 M, Tunit 3 E M (M - u) hp = ∏ u ∈ Finset.Ico 1 M, Tunit 3 E M u hp := by
      refine Finset.prod_bij (fun u _ => M - u) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
      · intro v hv; simp only [Finset.mem_Ico] at hv; exact ⟨M - v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u _; rfl
    have hsq_unit : R ^ 2 = ∏ u ∈ Finset.Ico 1 M, (Tunit 3 E M u hp * Tunit 3 E M (M - u) hp) := by
      rw [sq, hR_prod]
      conv_lhs => rhs; rw [← hbij]
      rw [← Finset.prod_mul_distrib]
    have hR2_val := congrArg Units.val hsq_unit
    rw [Units.val_pow_eq_pow_val, Units.coe_prod] at hR2_val
    have h3pow : ∀ a : ℕ, E ≤ a → (3 : ZMod (3 ^ E)) ^ a = 0 := fun a ha => by
      simpa using zmod_pow_eq_zero_of_le (p := 3) (E := E) ha
    have h9_2 : (9 : ZMod (3 ^ E)) = (3 : ZMod (3 ^ E)) ^ 2 := by norm_num
    have h4 : (3 : ZMod (3 ^ E)) * (3 : ZMod (3 ^ E)) ^ ((k + 1) * 4) = 0 := by
      rw [← pow_succ']; exact h3pow _ (by omega)
    have h5 : (3 : ZMod (3 ^ E)) * (3 : ZMod (3 ^ E)) ^ ((k + 1) * 5) = 0 := by
      rw [← pow_succ']; exact h3pow _ (by omega)
    have h6 : (9 : ZMod (3 ^ E)) * (3 : ZMod (3 ^ E)) ^ ((k + 1) * 4) = 0 := by
      rw [h9_2, ← pow_add]; exact h3pow _ (by omega)
    have hterm : ∀ u ∈ Finset.Ico 1 M,
        ((Tunit 3 E M u hp * Tunit 3 E M (M - u) hp : (ZMod (3 ^ E))ˣ) : ZMod (3 ^ E)) =
          1 + (-9 * (M : ZMod (3 ^ E)) ^ 3) * (if ¬ 3 ∣ u then (u : ZMod (3 ^ E))⁻¹ ^ 2 else 0) := by
      intro u hu
      simp only [Finset.mem_Ico] at hu
      exact Tunit_pair_collapse_of_le hp hM hMk1 hE1 hu.2 (by simpa using h4) (by simpa using h5) (by simpa using h6)
    have hM_dvd_Z : (3 : ZMod (3 ^ E)) ^ (k + 1) ∣ (M : ZMod (3 ^ E)) := by
      simpa using zmod_pow_dvd_of_nat_pow_dvd (p := 3) (E := E) hMk1
    have hM6_zero : (-9 * (M : ZMod (3 ^ E)) ^ 3) * (-9 * (M : ZMod (3 ^ E)) ^ 3) = 0 := by
      rcases hM_dvd_Z with ⟨q, hq⟩
      rw [hq]
      have h81_0 : ((81 : ℕ) : ZMod (3 ^ E)) * ((3 : ℕ) : ZMod (3 ^ E)) ^ ((k + 1) * 6) = 0 := by
        have hd : 3 ^ E ∣ 81 * 3 ^ ((k + 1) * 6) := by
          rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_add]
          exact pow_dvd_pow 3 (by omega)
        simpa [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have h81eq : (-9 : ZMod (3 ^ E)) * (-9 : ZMod (3 ^ E)) = ((81 : ℕ) : ZMod (3 ^ E)) := by norm_num
      calc (-9 * ((3 : ZMod (3 ^ E)) ^ (k + 1) * q) ^ 3) *
            (-9 * ((3 : ZMod (3 ^ E)) ^ (k + 1) * q) ^ 3)
          = (((-9 : ZMod (3 ^ E)) * (-9 : ZMod (3 ^ E))) * (3 : ZMod (3 ^ E)) ^ ((k + 1) * 6)) * q ^ 6 := by
              rw [mul_pow, ← pow_mul]; ring
        _ = (((81 : ℕ) : ZMod (3 ^ E)) * ((3 : ℕ) : ZMod (3 ^ E)) ^ ((k + 1) * 6)) * q ^ 6 := by
              rw [h81eq]; norm_num
        _ = 0 := by rw [h81_0, zero_mul]
    rw [hR2_val, Finset.prod_congr rfl hterm, prod_one_add_mul_of_sq_eq_zero _ hM6_zero]
    cases k with
    | zero =>
      rcases hM_dvd_Z with ⟨q, hq⟩
      rw [hq, zero_add, pow_one]
      have h9_0 : ((9 : ℕ) : ZMod (3 ^ E)) * ((3 : ℕ) : ZMod (3 ^ E)) ^ 3 = 0 := by
        have hd : 3 ^ E ∣ 9 * 3 ^ 3 := by
          change 3 ^ (4 * 0 + 5) ∣ 9 * 3 ^ 3
          norm_num
        have h0 := (ZMod.natCast_eq_zero_iff (9 * 3 ^ 3) (3 ^ E)).mpr hd
        push_cast at h0
        exact h0
      have h9 : (-9 : ZMod (3 ^ E)) * (3 * q) ^ 3 = 0 := by
        calc (-9 : ZMod (3 ^ E)) * (3 * q) ^ 3
            = -((((9 : ℕ) : ZMod (3 ^ E)) * ((3 : ℕ) : ZMod (3 ^ E)) ^ 3) * q ^ 3) := by
                rw [mul_pow]; norm_num; ring
          _ = 0 := by rw [h9_0, zero_mul, neg_zero]
      rw [h9, zero_mul, add_zero]
    | succ k' =>
      have hk1 : k' + 1 ≤ k' + 2 := by omega
      have hMk : 3 ^ (k' + 1) ∣ M := dvd_trans (pow_dvd_pow 3 hk1) hMk1
      have hcast_sum := sum_inv_sq_block_zmod hp (a := k' + 1) (E := E) (L := M) (by omega)
        (by omega) hMk
      have h3_dvd_Q : 3 ∣ (M / 3 ^ (k' + 1)) := by
        rcases hMk1 with ⟨q, hq⟩
        rw [hq, show (k' + 1 + 1) = (k' + 1) + 1 from rfl, pow_succ, mul_assoc,
          Nat.mul_div_cancel_left _ (pow_pos hp.pos (k' + 1))]
        exact dvd_mul_right 3 q
      have h2_cop : Nat.Coprime (3 ^ (k' + 1)) 2 :=
        ((hp.coprime_iff_not_dvd.mpr (by decide)).pow_left (k' + 1))
      have hdvd_3S : 3 ^ (k' + 1) ∣ 3 * ∑ v ∈ Finset.range (3 ^ (k' + 1)) with ¬ 3 ∣ v, v ^ 2 := by
        have h := pow_dvd_sum_sq_not_dvd hp (a := k' + 1) (by omega)
        rw [show 6 = 2 * 3 by norm_num, mul_assoc] at h
        exact h2_cop.dvd_of_dvd_mul_left h
      have hdvd_sumN : 3 ^ k' ∣ ∑ v ∈ Finset.range (3 ^ (k' + 1)) with ¬ 3 ∣ v, v ^ 2 := by
        rcases hdvd_3S with ⟨m, hm⟩
        refine ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ?_⟩
        rw [← mul_assoc, ← pow_succ']
        exact hm
      have hprod_dvd : 3 ^ (k' + 1) ∣
          (M / 3 ^ (k' + 1)) * ∑ v ∈ Finset.range (3 ^ (k' + 1)) with ¬ 3 ∣ v, v ^ 2 := by
        conv_lhs => rw [pow_succ']
        exact mul_dvd_mul h3_dvd_Q hdvd_sumN
      have hsum_zero : ((M / 3 ^ (k' + 1) : ℕ) : ZMod (3 ^ (k' + 1))) *
          (∑ v ∈ Finset.range (3 ^ (k' + 1)) with ¬ 3 ∣ v, (v : ZMod (3 ^ (k' + 1))) ^ 2) = 0 := by
        have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hprod_dvd
        simpa [Nat.cast_mul, Nat.cast_sum] using h0
      rw [hsum_zero] at hcast_sum
      have hdvd_S : (3 : ZMod (3 ^ E)) ^ (k' + 1) ∣
          ∑ u ∈ Finset.Ico 1 M, (if ¬ 3 ∣ u then (u : ZMod (3 ^ E))⁻¹ ^ 2 else 0) := by
        simpa using zmod_pow_dvd_of_castHom_eq_zero (by omega) hp.pos hcast_sum
      rcases hdvd_S with ⟨y, hy⟩
      rcases hM_dvd_Z with ⟨q, hq⟩
      rw [hy, hq]
      have hmul0 : ((9 : ℕ) : ZMod (3 ^ E)) * ((3 : ℕ) : ZMod (3 ^ E)) ^ ((k' + 2) * 3 + (k' + 1)) = 0 := by
        have hd : 3 ^ E ∣ 9 * 3 ^ ((k' + 2) * 3 + (k' + 1)) := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add]
          exact pow_dvd_pow 3 (by omega)
        simpa [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
      calc 1 + -9 * ((3 : ZMod (3 ^ E)) ^ (k' + 1 + 1) * q) ^ 3 * ((3 : ZMod (3 ^ E)) ^ (k' + 1) * y)
          = 1 + -(((9 : ℕ) : ZMod (3 ^ E)) * ((3 : ℕ) : ZMod (3 ^ E)) ^ ((k' + 2) * 3 + (k' + 1))) * (q ^ 3 * y) := by
              rw [mul_pow, ← pow_mul]
              have hexp : (k' + 1 + 1) * 3 + (k' + 1) = (k' + 2) * 3 + (k' + 1) := by ring
              norm_num; ring_nf
        _ = 1 := by rw [hmul0, neg_zero, zero_mul, add_zero]
  have hR_one : (R : ZMod (3 ^ E)) = 1 := by
    have h := R_eq_one_of_R_sq_eq_one hp (by omega) hE1 hM (hR_prod ▸ hR_sq)
    exact hR_prod ▸ h
  have hR_mul : (R : ZMod (3 ^ E)) * ((hCoprimeUnit 3 E (2 * M) hp) ^ 3 : (ZMod (3 ^ E))ˣ) =
      ((hCoprimeUnit 3 E M hp ^ 3 * hCoprimeUnit 3 E (3 * M) hp : (ZMod (3 ^ E))ˣ) : ZMod (3 ^ E)) := by
    rw [← Units.val_mul]; congr 1; simp [R, mul_assoc]
  rw [hR_one, one_mul] at hR_mul
  simpa [Units.val_mul, Units.val_pow_eq_pow_val, val_hCoprimeUnit] using hR_mul.symm

/-- For $p = 2$, $N \ge 1$, and $k$ with $2^k \mid N$,
    $H_2^*(2N)^3 H_2^*(6N) \equiv H_2^*(4N)^3 \pmod{2^{4k+2}}$. -/
theorem ratio_coprime_congruence_two {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ^ k ∣ N) :
    ((hyperfactorialCoprime (2 * N) 2 : ZMod (2 ^ (4 * k + 2))) ^ 3 *
        hyperfactorialCoprime (3 * (2 * N)) 2) =
      (hyperfactorialCoprime (2 * (2 * N)) 2 : ZMod (2 ^ (4 * k + 2))) ^ 3 := by
  set M := 2 * N
  set E := 4 * k + 2
  have hp : Nat.Prime 2 := Nat.prime_two
  have hE1 : 1 ≤ E := by omega
  have hMk1 : 2 ^ (k + 1) ∣ M := by rw [pow_succ']; exact mul_dvd_mul_left 2 hk
  have hM : 2 ∣ M := dvd_mul_right 2 N
  set R : (ZMod (2 ^ E))ˣ :=
    (hCoprimeUnit 2 E M hp) ^ 3 * hCoprimeUnit 2 E (3 * M) hp * ((hCoprimeUnit 2 E (2 * M) hp) ^ 3)⁻¹
  have hR_prod : R = ∏ u ∈ Finset.Ico 1 M, Tunit 2 E M u hp := ratio_unit_eq_prod_Tunit 2 E M hp hM
  have h2pow : ∀ a : ℕ, E ≤ a → (2 : ZMod (2 ^ E)) ^ a = 0 := fun a ha => by
    simpa using zmod_pow_eq_zero_of_le (p := 2) (E := E) ha
  have hM_dvd_Z : (2 : ZMod (2 ^ E)) ^ (k + 1) ∣ (M : ZMod (2 ^ E)) := by
    simpa using zmod_pow_dvd_of_nat_pow_dvd (p := 2) (E := E) hMk1
  have h4 : (3 : ZMod (2 ^ E)) * (2 : ZMod (2 ^ E)) ^ ((k + 1) * 4) = 0 := by
    rw [h2pow _ (by omega), mul_zero]
  have h5 : (3 : ZMod (2 ^ E)) * (2 : ZMod (2 ^ E)) ^ ((k + 1) * 5) = 0 := by
    rw [h2pow _ (by omega), mul_zero]
  have h6 : (9 : ZMod (2 ^ E)) * (2 : ZMod (2 ^ E)) ^ ((k + 1) * 4) = 0 := by
    rw [h2pow _ (by omega), mul_zero]
  have hpair_collapse : ∀ u ∈ Finset.Ico 1 N,
      ((Tunit 2 E M u hp * Tunit 2 E M (M - u) hp : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) =
        1 + (-9 * (M : ZMod (2 ^ E)) ^ 3) * (if ¬ 2 ∣ u then (u : ZMod (2 ^ E))⁻¹ ^ 2 else 0) := by
    intro u hu
    simp only [Finset.mem_Ico] at hu
    exact Tunit_pair_collapse_of_le hp hM hMk1 hE1 (by omega) (by simpa using h4) (by simpa using h5) (by simpa using h6)
  have hM6_zero : (-9 * (M : ZMod (2 ^ E)) ^ 3) * (-9 * (M : ZMod (2 ^ E)) ^ 3) = 0 := by
    rcases hM_dvd_Z with ⟨q, hq⟩
    rw [hq]
    have h0 : (2 : ZMod (2 ^ E)) ^ ((k + 1) * 6) = 0 := h2pow _ (by omega)
    calc (-9 * ((2 : ZMod (2 ^ E)) ^ (k + 1) * q) ^ 3) *
          (-9 * ((2 : ZMod (2 ^ E)) ^ (k + 1) * q) ^ 3)
        = (2 : ZMod (2 ^ E)) ^ ((k + 1) * 6) * (81 * q ^ 6) := by
            rw [mul_pow, ← pow_mul]; ring
      _ = 0 := by rw [h0, zero_mul]
  have hsplit_all : Finset.Ico 1 (2 * N) =
      insert N (Finset.Ico 1 N ∪ Finset.Ico (N + 1) (2 * N)) := by
    ext u; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]; omega
  have hN_nmem : N ∉ Finset.Ico 1 N ∪ Finset.Ico (N + 1) (2 * N) := by
    simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 N) (Finset.Ico (N + 1) (2 * N)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_Ico] at hx1 hx2; omega
  have hupper : ∏ u ∈ Finset.Ico (N + 1) (2 * N), Tunit 2 E M u hp =
      ∏ u ∈ Finset.Ico 1 N, Tunit 2 E M (M - u) hp := by
    refine Finset.prod_bij (fun u _ => M - u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
    · intro v hv; simp only [Finset.mem_Ico] at hv; exact ⟨M - v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro u hu; simp only [Finset.mem_Ico] at hu; rw [show M - (M - u) = u by omega]
  have hR_one : (R : ZMod (2 ^ E)) = 1 := by
    cases k with
    | zero =>
      have hR_u : R = Tunit 2 E M N hp *
          ∏ u ∈ Finset.Ico 1 N, (Tunit 2 E M u hp * Tunit 2 E M (M - u) hp) := by
        rw [hR_prod]
        change ∏ u ∈ Finset.Ico 1 (2 * N), Tunit 2 E M u hp = _
        rw [hsplit_all, Finset.prod_insert hN_nmem, Finset.prod_union hdisj, hupper,
          Finset.prod_mul_distrib]
      have hR_val := congrArg Units.val hR_u
      simp only [Units.val_mul, Units.coe_prod] at hR_val
      have hpairs : (∏ u ∈ Finset.Ico 1 N,
          ((Tunit 2 E M u hp * Tunit 2 E M (M - u) hp : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E))) = 1 := by
        rw [Finset.prod_congr rfl hpair_collapse, prod_one_add_mul_of_sq_eq_zero _ hM6_zero]
        have hM3_0 : (-9 * (M : ZMod (2 ^ E)) ^ 3) = 0 := by
          rcases hM_dvd_Z with ⟨q, hq⟩
          rw [hq, zero_add, pow_one]
          have h0 : (2 : ZMod (2 ^ E)) ^ 3 = 0 := h2pow 3 (by omega)
          calc (-9 : ZMod (2 ^ E)) * (2 * q) ^ 3 = (2 : ZMod (2 ^ E)) ^ 3 * (-9 * q ^ 3) := by ring
            _ = 0 := by rw [h0, zero_mul]
        rw [hM3_0, zero_mul, add_zero]
      have hTN : ((Tunit 2 E M N hp : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 1 := by
        by_cases h2N : 2 ∣ N
        · have hTN1 : Tunit 2 E M N hp = 1 := by
            unfold Tunit
            rw [unitPow_eq_one_of_dvd _ hp h2N,
              unitPow_eq_one_of_dvd _ hp (dvd_add hM h2N),
              unitPow_eq_one_of_dvd _ hp (dvd_add (dvd_mul_of_dvd_right hM 2) h2N),
              one_mul, one_mul]
          simp [hTN1]
        · have hMN : ¬ 2 ∣ M + N := fun h => h2N ((Nat.dvd_add_right hM).mp h)
          have h2MN : ¬ 2 ∣ 2 * M + N := fun h => h2N ((Nat.dvd_add_right (dvd_mul_of_dvd_right hM 2)).mp h)
          have heq0 : 2 * (N : ℤ) - (M : ℤ) = 0 := by
            change 2 * (N : ℤ) - ((2 * N : ℕ) : ℤ) = 0; push_cast; ring
          have heq2 : (M : ℤ) - (N : ℤ) = (N : ℤ) := by
            change ((2 * N : ℕ) : ℤ) - (N : ℤ) = (N : ℤ); push_cast; ring
          have h2MN_eq : (isUnit_natCast_zmod_pow (E := E) hp h2MN).unit =
              (isUnit_natCast_zmod_pow (E := E) hp h2N).unit := by
            ext
            simp only [IsUnit.unit_spec]
            have h4_0 : ((4 : ℕ) : ZMod (2 ^ E)) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow 2 (by omega : E ≤ 2)
            rw [show 2 * M + N = 4 * N + N by simp [M]; ring, Nat.cast_add, Nat.cast_mul, h4_0,
              zero_mul, zero_add]
          have hTN1 : Tunit 2 E M N hp = 1 := by
            unfold Tunit
            rw [heq0, heq2, unitPow_eq_of_not_dvd _ hp h2N, unitPow_eq_of_not_dvd _ hp hMN,
              unitPow_eq_of_not_dvd _ hp h2MN, h2MN_eq, zpow_zero, mul_one, ← zpow_add,
              neg_add_cancel, zpow_zero]
          simp [hTN1]
      simp only [Units.val_mul] at hpairs
      rw [hR_val, hpairs, hTN, mul_one]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have h2N : 2 ∣ N := dvd_trans (pow_dvd_pow 2 hk1) hk
      have hTN1 : Tunit 2 E M N hp = 1 := by
        unfold Tunit
        rw [unitPow_eq_one_of_dvd _ hp h2N,
          unitPow_eq_one_of_dvd _ hp (dvd_add hM h2N),
          unitPow_eq_one_of_dvd _ hp (dvd_add (dvd_mul_of_dvd_right hM 2) h2N),
          one_mul, one_mul]
      have hR_u : R = ∏ u ∈ Finset.Ico 1 N, (Tunit 2 E M u hp * Tunit 2 E M (M - u) hp) := by
        rw [hR_prod]
        change ∏ u ∈ Finset.Ico 1 (2 * N), Tunit 2 E M u hp = _
        rw [hsplit_all, Finset.prod_insert hN_nmem, hTN1, one_mul, Finset.prod_union hdisj, hupper,
          Finset.prod_mul_distrib]
      have hR_val := congrArg Units.val hR_u
      rw [Units.coe_prod, Finset.prod_congr rfl hpair_collapse,
        prod_one_add_mul_of_sq_eq_zero _ hM6_zero] at hR_val
      have hcast_sum := sum_inv_sq_block_zmod hp (a := k' + 1) (E := E) (L := N) (by omega)
        (by omega) hk
      have h3_cop : Nat.Coprime (2 ^ (k' + 1)) 3 :=
        (hp.coprime_iff_not_dvd.mpr (by decide)).pow_left (k' + 1)
      have hdvd_2S : 2 ^ (k' + 1) ∣ 2 * ∑ v ∈ Finset.range (2 ^ (k' + 1)) with ¬ 2 ∣ v, v ^ 2 := by
        have h := pow_dvd_sum_sq_not_dvd hp (a := k' + 1) (by omega)
        rw [show 6 = 3 * 2 by norm_num, mul_assoc] at h
        exact h3_cop.dvd_of_dvd_mul_left h
      have hdvd_sumN : 2 ^ k' ∣ ∑ v ∈ Finset.range (2 ^ (k' + 1)) with ¬ 2 ∣ v, v ^ 2 := by
        rcases hdvd_2S with ⟨m, hm⟩
        refine ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
        rw [← mul_assoc, ← pow_succ']
        exact hm
      have hprod_dvd : 2 ^ k' ∣
          (N / 2 ^ (k' + 1)) * ∑ v ∈ Finset.range (2 ^ (k' + 1)) with ¬ 2 ∣ v, v ^ 2 :=
        dvd_mul_of_dvd_right hdvd_sumN _
      have hsum_zero : ZMod.castHom (pow_dvd_pow 2 (by omega : k' ≤ E)) (ZMod (2 ^ k'))
          (∑ u ∈ Finset.Ico 1 N, if ¬ 2 ∣ u then (u : ZMod (2 ^ E))⁻¹ ^ 2 else 0) = 0 := by
        have hc := congrArg (ZMod.castHom (pow_dvd_pow 2 (by omega : k' ≤ k' + 1)) (ZMod (2 ^ k'))) hcast_sum
        have hcomp : ∀ x : ZMod (2 ^ E),
            ZMod.castHom (pow_dvd_pow 2 (by omega : k' ≤ k' + 1)) (ZMod (2 ^ k'))
              (ZMod.castHom (pow_dvd_pow 2 (by omega : k' + 1 ≤ E)) (ZMod (2 ^ (k' + 1))) x) =
            ZMod.castHom (pow_dvd_pow 2 (by omega : k' ≤ E)) (ZMod (2 ^ k')) x := by
          intro x
          have : NeZero (2 ^ E) := ⟨pow_ne_zero E Nat.prime_two.ne_zero⟩
          rw [← ZMod.natCast_zmod_val x]
          simp only [map_natCast]
        rw [hcomp] at hc
        rw [hc, map_mul]
        have hS0 : ZMod.castHom (pow_dvd_pow 2 (by omega : k' ≤ k' + 1)) (ZMod (2 ^ k'))
            (∑ v ∈ Finset.range (2 ^ (k' + 1)) with ¬ 2 ∣ v, (v : ZMod (2 ^ (k' + 1))) ^ 2) = 0 := by
          have h1 : (∑ v ∈ Finset.range (2 ^ (k' + 1)) with ¬ 2 ∣ v, (v : ZMod (2 ^ (k' + 1))) ^ 2) =
              ((∑ v ∈ Finset.range (2 ^ (k' + 1)) with ¬ 2 ∣ v, v ^ 2 : ℕ) : ZMod (2 ^ (k' + 1))) := by
            push_cast; rfl
          rw [h1, map_natCast, ZMod.natCast_eq_zero_iff]
          exact hdvd_sumN
        rw [hS0, mul_zero]
      have hdvd_S : (2 : ZMod (2 ^ E)) ^ k' ∣
          ∑ u ∈ Finset.Ico 1 N, (if ¬ 2 ∣ u then (u : ZMod (2 ^ E))⁻¹ ^ 2 else 0) :=
        zmod_pow_dvd_of_castHom_eq_zero (by omega) hp.pos hsum_zero
      rcases hdvd_S with ⟨y, hy⟩
      rcases hM_dvd_Z with ⟨q, hq⟩
      rw [hR_val, hy, hq]
      have hmul0 : (2 : ZMod (2 ^ E)) ^ ((k' + 1 + 1) * 3) * (2 : ZMod (2 ^ E)) ^ k' = 0 :=
        zmod_pow_mul_pow_eq_zero (by omega : E ≤ (k' + 1 + 1) * 3 + k')
      calc 1 + -9 * ((2 : ZMod (2 ^ E)) ^ (k' + 1 + 1) * q) ^ 3 * ((2 : ZMod (2 ^ E)) ^ k' * y)
          = 1 + ((2 : ZMod (2 ^ E)) ^ ((k' + 1 + 1) * 3) * (2 : ZMod (2 ^ E)) ^ k') * (-9 * q ^ 3 * y) := by
              rw [mul_pow, ← pow_mul]; ring
        _ = 1 := by rw [hmul0, zero_mul, add_zero]
  have hR_mul : (R : ZMod (2 ^ E)) * ((hCoprimeUnit 2 E (2 * M) hp) ^ 3 : (ZMod (2 ^ E))ˣ) =
      ((hCoprimeUnit 2 E M hp ^ 3 * hCoprimeUnit 2 E (3 * M) hp : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) := by
    rw [← Units.val_mul]; congr 1; simp [R, mul_assoc]
  rw [hR_one, one_mul] at hR_mul
  simpa [Units.val_mul, Units.val_pow_eq_pow_val, val_hCoprimeUnit] using hR_mul.symm

/-! ### 9. Final supercongruence theorems -/

private lemma macMahonA_congr_of_ratio_zmod {p N E : ℕ} (hp : p.Prime) (_hE : 1 ≤ E)
    (hRatio : ((hyperfactorialCoprime (p * N) p : ZMod (p ^ E)) ^ 3 *
        hyperfactorialCoprime (3 * (p * N)) p) =
      (hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ E)) ^ 3) :
    (macMahonA (p * N) : ZMod (p ^ E)) = (macMahonA N : ZMod (p ^ E)) ^ p := by
  have hid := macMahonA_mul_prime_identity p N hp.pos
  have hidZ := congrArg (Nat.cast : ℕ → ZMod (p ^ E)) hid
  push_cast at hidZ
  rw [mul_assoc, hRatio] at hidZ
  have hcop : Nat.Coprime (hyperfactorialCoprime (2 * (p * N)) p ^ 3) (p ^ E) :=
    ((coprime_hyperfactorialCoprime (m := 2 * (p * N)) hp).pow_left 3).pow_right E
  have hunit : IsUnit ((hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ E)) ^ 3) := by
    rw [← Nat.cast_pow, ZMod.isUnit_iff_coprime]
    exact hcop
  have hmul : (hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ E)) ^ 3 * (macMahonA (p * N) : ZMod (p ^ E)) =
      (hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ E)) ^ 3 * (macMahonA N : ZMod (p ^ E)) ^ p := by
    calc _ = (macMahonA (p * N) : ZMod (p ^ E)) *
              (hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ E)) ^ 3 := by ring
      _ = (macMahonA N : ZMod (p ^ E)) ^ p *
            (hyperfactorialCoprime (2 * (p * N)) p : ZMod (p ^ E)) ^ 3 := hidZ
      _ = _ := by ring
  exact hunit.mul_left_cancel hmul

/-- Supercongruence for all primes `p ≥ 5` and `n, r ≥ 1`:
    `a(n * p ^ r) ≡ a(n * p ^ (r - 1)) ^ p  [MOD p ^ (4 * r)]`. -/
theorem bala_A008793_ge5 {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (macMahonA (n * p ^ r) : ZMod (p ^ (4 * r))) =
      (macMahonA (n * p ^ (r - 1)) : ZMod (p ^ (4 * r))) ^ p := by
  set N := n * p ^ (r - 1)
  have hN : 1 ≤ N := Nat.mul_pos hn (pow_pos hp.pos _)
  have hk : p ^ (r - 1) ∣ N := dvd_mul_left _ _
  have hR := ratio_coprime_congruence_ge5 hp hp5 hN hk
  have h4 : 4 * (r - 1) + 4 = 4 * r := by omega
  rw [h4] at hR
  have hc := macMahonA_congr_of_ratio_zmod hp (by omega) hR
  have hpN : p * N = n * p ^ r := by
    rw [show N = n * p ^ (r - 1) from rfl]
    calc p * (n * p ^ (r - 1)) = n * (p * p ^ (r - 1)) := by ring
      _ = n * p ^ (r - 1 + 1) := by rw [← pow_succ']
      _ = n * p ^ r := by rw [Nat.sub_add_cancel hr]
  simpa [hpN] using hc

/-- Sharper supercongruence for `p = 3` and `n, r ≥ 1`: holds modulo `3 ^ (4 * r + 1)`. -/
theorem bala_A008793_three {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (macMahonA (n * 3 ^ r) : ZMod (3 ^ (4 * r + 1))) =
      (macMahonA (n * 3 ^ (r - 1)) : ZMod (3 ^ (4 * r + 1))) ^ 3 := by
  set N := n * 3 ^ (r - 1)
  have hN : 1 ≤ N := Nat.mul_pos hn (pow_pos (by omega) _)
  have hk : 3 ^ (r - 1) ∣ N := dvd_mul_left _ _
  have hR := ratio_coprime_congruence_three hN hk
  have h4 : 4 * (r - 1) + 5 = 4 * r + 1 := by omega
  rw [h4] at hR
  have hc := macMahonA_congr_of_ratio_zmod Nat.prime_three (by omega) hR
  have hpN : 3 * N = n * 3 ^ r := by
    rw [show N = n * 3 ^ (r - 1) from rfl]
    calc 3 * (n * 3 ^ (r - 1)) = n * (3 * 3 ^ (r - 1)) := by ring
      _ = n * 3 ^ (r - 1 + 1) := by rw [← pow_succ']
      _ = n * 3 ^ r := by rw [Nat.sub_add_cancel hr]
  simpa [hpN] using hc

/-- Complete `p = 2` supercongruence for `n, r ≥ 1`: holds modulo `2 ^ (4 * r)`. -/
theorem bala_A008793_two {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (macMahonA (n * 2 ^ r) : ZMod (2 ^ (4 * r))) =
      (macMahonA (n * 2 ^ (r - 1)) : ZMod (2 ^ (4 * r))) ^ 2 := by
  set N := n * 2 ^ (r - 1)
  have hN : 1 ≤ N := Nat.mul_pos hn (pow_pos (by omega) _)
  have hk : 2 ^ (r - 1) ∣ N := dvd_mul_left _ _
  have hR := ratio_coprime_congruence_two hN hk
  have h4 : 4 * (r - 1) + 2 = 4 * r - 2 := by omega
  rw [h4] at hR
  have hdvd_ratio : (2 : ℤ) ^ (4 * r - 2) ∣
      ((hyperfactorialCoprime (2 * N) 2 : ℤ) ^ 3 * (hyperfactorialCoprime (3 * (2 * N)) 2 : ℤ) -
        (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3) := by
    rw [show (2 : ℤ) ^ (4 * r - 2) = ((2 ^ (4 * r - 2) : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hR
  have h4_dvd : (2 : ℤ) ^ 2 ∣ (macMahonA N : ℤ) ^ 2 := by
    exact_mod_cast four_dvd_macMahonA_sq hN
  have h4r_dvd : (2 : ℤ) ^ (4 * r) ∣ (macMahonA N : ℤ) ^ 2 *
      ((hyperfactorialCoprime (2 * N) 2 : ℤ) ^ 3 * (hyperfactorialCoprime (3 * (2 * N)) 2 : ℤ) -
        (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3) := by
    have hexp : 2 + (4 * r - 2) = 4 * r := by omega
    rw [← hexp, pow_add]
    exact mul_dvd_mul h4_dvd hdvd_ratio
  have hid := macMahonA_mul_prime_identity 2 N (by omega)
  have hidZ : (macMahonA (2 * N) : ℤ) * (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3 -
      (macMahonA N : ℤ) ^ 2 * (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3 =
      (macMahonA N : ℤ) ^ 2 *
        ((hyperfactorialCoprime (2 * N) 2 : ℤ) ^ 3 * (hyperfactorialCoprime (3 * (2 * N)) 2 : ℤ) -
          (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3) := by
    have hidZ' : (macMahonA (2 * N) : ℤ) * (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3 =
        (macMahonA N : ℤ) ^ 2 * (hyperfactorialCoprime (2 * N) 2 : ℤ) ^ 3 *
          (hyperfactorialCoprime (3 * (2 * N)) 2 : ℤ) := by
      exact_mod_cast hid
    linear_combination hidZ'
  rw [← hidZ] at h4r_dvd
  have hcast : (((macMahonA (2 * N) : ℤ) * (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3 -
      (macMahonA N : ℤ) ^ 2 * (hyperfactorialCoprime (2 * (2 * N)) 2 : ℤ) ^ 3 : ℤ) : ZMod (2 ^ (4 * r))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4r_dvd
  have hcast' : (macMahonA (2 * N) : ZMod (2 ^ (4 * r))) *
        (hyperfactorialCoprime (2 * (2 * N)) 2 : ZMod (2 ^ (4 * r))) ^ 3 -
      (macMahonA N : ZMod (2 ^ (4 * r))) ^ 2 *
        (hyperfactorialCoprime (2 * (2 * N)) 2 : ZMod (2 ^ (4 * r))) ^ 3 = 0 := by
    simpa using hcast
  have hmul : (hyperfactorialCoprime (2 * (2 * N)) 2 : ZMod (2 ^ (4 * r))) ^ 3 *
        (macMahonA (2 * N) : ZMod (2 ^ (4 * r))) =
      (hyperfactorialCoprime (2 * (2 * N)) 2 : ZMod (2 ^ (4 * r))) ^ 3 *
        (macMahonA N : ZMod (2 ^ (4 * r))) ^ 2 := by
    have hsub0 := sub_eq_zero.mp hcast'
    linear_combination hsub0
  have hcop : Nat.Coprime (hyperfactorialCoprime (2 * (2 * N)) 2 ^ 3) (2 ^ (4 * r)) :=
    ((coprime_hyperfactorialCoprime (m := 2 * (2 * N)) Nat.prime_two).pow_left 3).pow_right (4 * r)
  have hunit : IsUnit ((hyperfactorialCoprime (2 * (2 * N)) 2 : ZMod (2 ^ (4 * r))) ^ 3) := by
    rw [← Nat.cast_pow, ZMod.isUnit_iff_coprime]; exact hcop
  have hres := hunit.mul_left_cancel hmul
  have hpN : 2 * N = n * 2 ^ r := by
    rw [show N = n * 2 ^ (r - 1) from rfl]
    calc 2 * (n * 2 ^ (r - 1)) = n * (2 * 2 ^ (r - 1)) := by ring
      _ = n * 2 ^ (r - 1 + 1) := by rw [← pow_succ']
      _ = n * 2 ^ r := by rw [Nat.sub_add_cancel hr]
  simpa [hpN] using hres

/-- **Main Theorem (Peter Bala's OEIS A008793 Supercongruence Conjecture):**
For all primes `p` and all integers `n ≥ 1`, `r ≥ 1`,
$$a(n p^r) \equiv a(n p^{r-1})^p \pmod{p^{4r}}.$$ -/
theorem bala_A008793_supercongruence {p n r : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (macMahonA (n * p ^ r) : ZMod (p ^ (4 * r))) =
      (macMahonA (n * p ^ (r - 1)) : ZMod (p ^ (4 * r))) ^ p := by
  by_cases hp2 : p = 2
  · subst hp2
    exact bala_A008793_two hn hr
  · by_cases hp3 : p = 3
    · subst hp3
      have h3 := bala_A008793_three hn hr
      have hc := congrArg (ZMod.castHom (pow_dvd_pow 3 (by omega : 4 * r ≤ 4 * r + 1)) (ZMod (3 ^ (4 * r)))) h3
      simpa [map_pow, map_natCast] using hc
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        rcases hp.eq_two_or_odd with rfl | _
        · exact absurd rfl hp2
        · omega
      exact bala_A008793_ge5 hp hp5 hn hr

end MacMahonA008793
