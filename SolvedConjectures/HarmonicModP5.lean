import Mathlib

/-!
# Elementary Harmonic and Binomial Congruences Modulo $p^5$

This module proves, completely from first principles (no Bernoulli numbers, no external axioms),
the harmonic power-sum, generalized central binomial, and multiple harmonic congruences modulo
$p^5$ needed for Peter Bala's modulo $p^5$ Apéry supercongruences (`BalaAperyModP5.lean`).

Main results (for every prime $p \ge 7$, working in `ZMod (p ^ 5)`):
- `pow_dvd_H1`, `pow_dvd_H2`, `pow_dvd_H3`, `pow_dvd_H4`: $p^2 \mid H_1$, $p \mid H_2$,
  $p^2 \mid H_3$, $p \mid H_4$, together with `two_mul_p_H1_eq_neg_W`: $2 p H_1 = -p^2 H_2$.
- `pow_dvd_S22`, `pow_dvd_S31`: $p \mid S_{2,2}$ and $p \mid S_{3,1}$.
- `two_mul_choose_mul_prime_mod_p5`: $2 \binom{ap}{p} = 2a - a^2(a-1) W$ in `ZMod (p ^ 5)`
  for all $a \ge 1$, where $W = p^2 H_2$.
- `pow_dvd_sum_h1_sq_div_sq`, `pow_dvd_sum_e2_div_sq`:
  $p \mid \sum_{m=1}^{p-1} (H_{m-1}^{(1)})^2 / m^2$ and $p \mid \sum_{m=1}^{p-1} e_2(m-1)/m^2$,
  proved via the integer polynomial $g(x) = ((1-x)^p - 1 + x^p)/p$.
- `two_mul_p3_S21_eq_three_W`: $2 p^3 S_{2,1} = 3 W$ in `ZMod (p ^ 5)`.
-/

namespace BalaAperyModP5

open Finset BigOperators

section BasicHelpers

/-- Absorption identity: `(n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1)`. -/
lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.choose_zero_succ, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
            rw [← Nat.choose_succ_succ n k]; ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (k + 1) * (n + 1).choose (k + 1) + (k + 1 + 1) * (n + 1).choose (k + 1 + 1) +
              (n + 1).choose (k + 1) := by rw [ih k, ih (k + 1)]
        _ = (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) := by ring
        _ = (k + 1 + 1) * (n + 1 + 1).choose (k + 1 + 1) := by
            rw [← Nat.choose_succ_succ (n + 1) (k + 1)]

lemma isUnit_natCast_zmod_pow {p m k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    IsUnit (k : ZMod (p ^ m)) := by
  have hcop : Nat.Coprime k (p ^ m) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm.pow_right m
  exact (ZMod.isUnit_iff_coprime k (p ^ m)).mpr hcop

lemma isUnit_natCast_zmod_prime {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    IsUnit (k : ZMod p) :=
  (ZMod.isUnit_iff_coprime k p).mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm

lemma inv_mul_cancel_zmod_pow {p m k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ m))⁻¹ * (k : ZMod (p ^ m)) = 1 :=
  ZMod.inv_mul_of_unit (k : ZMod (p ^ m)) (isUnit_natCast_zmod_pow hp hk1 hkp)

lemma mul_inv_cancel_zmod_pow {p m k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ m)) * (k : ZMod (p ^ m))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (k : ZMod (p ^ m)) (isUnit_natCast_zmod_pow hp hk1 hkp)

lemma mul_inv_cancel_zmod_prime {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) * (k : ZMod p)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (k : ZMod p) (isUnit_natCast_zmod_prime hp hk1 hkp)

lemma zmod_pow_eq_zero (p m : ℕ) : ((p : ZMod (p ^ m)) ^ m) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma pow_dvd_one_of_castHom_prime_eq_zero {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n)
    (x : ZMod (p ^ n))
    (hx : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ n)) ^ 1 ∣ x := by
  have : NeZero (p ^ n) := ⟨by positivity⟩
  have hval : (x.val : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) (x.val : ZMod (p ^ n)) = 0 := by
      rw [ZMod.natCast_zmod_val]; exact hx
    simpa [map_natCast] using h1
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ZMod (p ^ n)), ?_⟩
  calc x = (x.val : ZMod (p ^ n)) := (ZMod.natCast_zmod_val x).symm
    _ = ((p * q : ℕ) : ZMod (p ^ n)) := by rw [hq]
    _ = (p : ZMod (p ^ n)) ^ 1 * (q : ZMod (p ^ n)) := by push_cast; ring

lemma pow_dvd_of_mul_unit_dvd {p n k : ℕ} {u x : ZMod (p ^ n)} (hu : IsUnit u)
    (h : (p : ZMod (p ^ n)) ^ k ∣ u * x) : (p : ZMod (p ^ n)) ^ k ∣ x := by
  rcases h with ⟨y, hy⟩
  rcases hu with ⟨u', rfl⟩
  refine ⟨(u'⁻¹ : (ZMod (p ^ n))ˣ) * y, ?_⟩
  have h1 : (u'⁻¹ : (ZMod (p ^ n))ˣ) * ((u' : ZMod (p ^ n)) * x) =
      (u'⁻¹ : (ZMod (p ^ n))ˣ) * ((p : ZMod (p ^ n)) ^ k * y) := by
    rw [hy]
  calc x = ((u'⁻¹ : (ZMod (p ^ n))ˣ) * (u' : ZMod (p ^ n))) * x := by simp
    _ = (u'⁻¹ : (ZMod (p ^ n))ˣ) * ((u' : ZMod (p ^ n)) * x) := by ring
    _ = (u'⁻¹ : (ZMod (p ^ n))ˣ) * ((p : ZMod (p ^ n)) ^ k * y) := h1
    _ = (p : ZMod (p ^ n)) ^ k * ((u'⁻¹ : (ZMod (p ^ n))ˣ) * y) := by ring

lemma mul_eq_zero_of_pow_dvd {p n a b : ℕ} {x : ZMod (p ^ n)} (hab : n ≤ a + b)
    (hx : (p : ZMod (p ^ n)) ^ b ∣ x) : (p : ZMod (p ^ n)) ^ a * x = 0 := by
  rcases hx with ⟨y, rfl⟩
  have hpow : (p : ZMod (p ^ n)) ^ (a + b) = 0 := by
    have hsplit : a + b = n + (a + b - n) := by omega
    rw [hsplit, pow_add, zmod_pow_eq_zero, zero_mul]
  calc (p : ZMod (p ^ n)) ^ a * ((p : ZMod (p ^ n)) ^ b * y)
      = (p : ZMod (p ^ n)) ^ (a + b) * y := by rw [← mul_assoc, ← pow_add]
    _ = 0 := by rw [hpow, zero_mul]

lemma mul_eq_of_pow_dvd_sub {p n a b : ℕ} {x y : ZMod (p ^ n)} (hab : n ≤ a + b)
    (h : (p : ZMod (p ^ n)) ^ b ∣ (x - y)) :
    (p : ZMod (p ^ n)) ^ a * x = (p : ZMod (p ^ n)) ^ a * y := by
  have h0 : (p : ZMod (p ^ n)) ^ a * (x - y) = 0 := mul_eq_zero_of_pow_dvd hab h
  exact sub_eq_zero.mp (by linear_combination h0)

lemma castHom_prime_inv_of_coprime {p n j : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hj1 : 1 ≤ j) (hjp : j < p) :
    ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) ((j : ZMod (p ^ n))⁻¹) =
      (j : ZMod p)⁻¹ := by
  have hu : IsUnit (j : ZMod p) := isUnit_natCast_zmod_prime hp hj1 hjp
  have hmul : (j : ZMod p) *
      ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) ((j : ZMod (p ^ n))⁻¹) = 1 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p))
      (mul_inv_cancel_zmod_pow (m := n) hp hj1 hjp)
    simpa [map_mul, map_natCast, map_one] using h1
  have hmul2 : (j : ZMod p) * (j : ZMod p)⁻¹ = 1 := mul_inv_cancel_zmod_prime hp hj1 hjp
  exact hu.mul_left_cancel (hmul.trans hmul2.symm)

end BasicHelpers

section RecursiveSymm

/-- Recursive prefix power sums and elementary symmetric polynomials of `f` on `Ico 1 k`. -/
def hPow {R : Type*} [CommRing R] (f : ℕ → R) (s : ℕ) (k : ℕ) : R :=
  ∑ j ∈ Ico 1 k, (f j) ^ s

def e1 {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => if 1 ≤ k then e1 f k + f k else 0

def e2 {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => if 1 ≤ k then e2 f k + f k * e1 f k else 0

def e3 {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => if 1 ≤ k then e3 f k + f k * e2 f k else 0

def e4 {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => if 1 ≤ k then e4 f k + f k * e3 f k else 0

lemma hPow_succ {R : Type*} [CommRing R] (f : ℕ → R) (s k : ℕ) (hk : 1 ≤ k) :
    hPow f s (k + 1) = hPow f s k + (f k) ^ s := by
  unfold hPow
  rw [Finset.sum_Ico_succ_top hk]

lemma e1_eq_hPow_one {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    e1 f k = hPow f 1 k := by
  induction k with
  | zero => simp [e1, hPow]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · simp only [e1, hk, ↓reduceIte, ih, hPow_succ f 1 k hk, pow_one]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [e1, hPow]

lemma newton_e2 {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    2 * e2 f k = e1 f k * hPow f 1 k - hPow f 2 k := by
  induction k with
  | zero => simp [e1, e2, hPow]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · simp only [e1, e2, hk, ↓reduceIte, hPow_succ f 1 k hk, hPow_succ f 2 k hk, pow_one]
      have h1 := e1_eq_hPow_one f k
      linear_combination ih + f k * h1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [e1, e2, hPow]

lemma newton_e3 {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    3 * e3 f k = e2 f k * hPow f 1 k - e1 f k * hPow f 2 k + hPow f 3 k := by
  induction k with
  | zero => simp [e1, e2, e3, hPow]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · simp only [e1, e2, e3, hk, ↓reduceIte,
        hPow_succ f 1 k hk, hPow_succ f 2 k hk, hPow_succ f 3 k hk, pow_one]
      have h2 := newton_e2 f k
      linear_combination ih + f k * h2
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [e1, e2, e3, hPow]

lemma newton_e4 {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    4 * e4 f k =
      e3 f k * hPow f 1 k - e2 f k * hPow f 2 k + e1 f k * hPow f 3 k - hPow f 4 k := by
  induction k with
  | zero => simp [e1, e2, e3, e4, hPow]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · simp only [e1, e2, e3, e4, hk, ↓reduceIte,
        hPow_succ f 1 k hk, hPow_succ f 2 k hk, hPow_succ f 3 k hk, hPow_succ f 4 k hk, pow_one]
      have h3 := newton_e3 f k
      linear_combination ih + f k * h3
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [e1, e2, e3, e4, hPow]

lemma prod_one_add_mul_mod_cube {R : Type*} [CommRing R] (f : ℕ → R) (t : R) (k : ℕ) :
    t ^ 3 ∣ ((∏ j ∈ Ico 1 k, (1 + t * f j)) - (1 + t * e1 f k + t ^ 2 * e2 f k)) := by
  induction k with
  | zero => simp [e1, e2]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · rw [Finset.prod_Ico_succ_top hk]
      simp only [e1, e2, hk, ↓reduceIte]
      rcases ih with ⟨q, hq⟩
      refine ⟨q * (1 + t * f k) + f k * e2 f k, ?_⟩
      linear_combination (1 + t * f k) * hq
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [e1, e2]

lemma prod_one_add_mul_mod_pow5 {R : Type*} [CommRing R] (f : ℕ → R) (t : R) (k : ℕ) :
    t ^ 5 ∣ ((∏ j ∈ Ico 1 k, (1 + t * f j)) -
      (1 + t * e1 f k + t ^ 2 * e2 f k + t ^ 3 * e3 f k + t ^ 4 * e4 f k)) := by
  induction k with
  | zero => simp [e1, e2, e3, e4]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · rw [Finset.prod_Ico_succ_top hk]
      simp only [e1, e2, e3, e4, hk, ↓reduceIte]
      rcases ih with ⟨q, hq⟩
      refine ⟨q * (1 + t * f k) + f k * e4 f k, ?_⟩
      linear_combination (1 + t * f k) * hq
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [e1, e2, e3, e4]

lemma prod_one_sub_sq_mod_pow4 {R : Type*} [CommRing R] (f : ℕ → R) (t : R) (k : ℕ) :
    t ^ 4 ∣ ((∏ j ∈ Ico 1 k, (1 - t ^ 2 * (f j) ^ 2)) - (1 - t ^ 2 * hPow f 2 k)) := by
  induction k with
  | zero => simp [hPow]
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · rw [Finset.prod_Ico_succ_top hk, hPow_succ f 2 k hk]
      rcases ih with ⟨q, hq⟩
      refine ⟨q * (1 - t ^ 2 * (f k) ^ 2) + hPow f 2 k * (f k) ^ 2, ?_⟩
      linear_combination (1 - t ^ 2 * (f k) ^ 2) * hq
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [hPow]

end RecursiveSymm

section HarmonicModP5

/-- Inverse map `j ↦ (j : ZMod (p ^ 5))⁻¹`. -/
def inv5 (p : ℕ) (j : ℕ) : ZMod (p ^ 5) := (j : ZMod (p ^ 5))⁻¹

lemma mul_inv5 {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 5)) * inv5 p k = 1 :=
  mul_inv_cancel_zmod_pow hp hk1 hkp

lemma inv5_mul {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    inv5 p k * (k : ZMod (p ^ 5)) = 1 :=
  inv_mul_cancel_zmod_pow hp hk1 hkp

/-- Harmonic sum $H_s = \sum_{k=1}^{p-1} k^{-s}$ in `ZMod (p ^ 5)`. -/
def Hsum (p s : ℕ) : ZMod (p ^ 5) := hPow (inv5 p) s p

/-- The single governing parameter $W = p^2 H_2$ in `ZMod (p ^ 5)`. -/
def Wparam (p : ℕ) : ZMod (p ^ 5) := (p : ZMod (p ^ 5)) ^ 2 * Hsum p 2

/-- Prefix harmonic sum $H_{k-1}^{(s)}$ in `ZMod (p ^ 5)`. -/
def Hpref (p s k : ℕ) : ZMod (p ^ 5) := hPow (inv5 p) s k

/-- Prefix second elementary symmetric sum $e_2(k - 1)$ in `ZMod (p ^ 5)`. -/
def E2pref (p k : ℕ) : ZMod (p ^ 5) := e2 (inv5 p) k

/-- Double harmonic sums $S_{2,1}, S_{2,2}, S_{3,1}$ in `ZMod (p ^ 5)`. -/
def S21 (p : ℕ) : ZMod (p ^ 5) := ∑ k ∈ Ico 1 p, Hpref p 1 k * (inv5 p k) ^ 2

def S22 (p : ℕ) : ZMod (p ^ 5) := ∑ k ∈ Ico 1 p, Hpref p 2 k * (inv5 p k) ^ 2

def S31 (p : ℕ) : ZMod (p ^ 5) := ∑ k ∈ Ico 1 p, Hpref p 1 k * (inv5 p k) ^ 3

/-- Power sum vanishing in `ZMod p` for `1 ≤ s < p - 1`. -/
theorem zmod_prime_sum_inv_pow_eq_zero {p s : ℕ} (hp : p.Prime)
    (hs1 : 1 ≤ s) (hsp : s < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ s = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Rewrite the sum over `Ico 1 p` as a sum over `(ZMod p)ˣ`.
  have hsum_units :
      ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ s = ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s := by
    refine Finset.sum_nbij'
      (fun k => if hk : k ∈ Ico 1 p then
        (isUnit_natCast_zmod_prime hp (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).unit
      else 1)
      (fun u => (u : ZMod p).val)
      ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro u _
      rw [Finset.mem_Ico]
      have hne : (u : ZMod p) ≠ 0 := u.ne_zero
      have hpos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero (fun h => hne (by
        have := ZMod.natCast_zmod_val (u : ZMod p)
        rw [h, Nat.cast_zero] at this
        exact this.symm))
      exact ⟨hpos, ZMod.val_lt _⟩
    · intro k hk
      simp only [hk, ↓reduceDIte]
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hcoe : ((isUnit_natCast_zmod_prime hp (Finset.mem_Ico.mp hk).1 hkp).unit : ZMod p) =
          (k : ZMod p) :=
        (isUnit_natCast_zmod_prime hp (Finset.mem_Ico.mp hk).1 hkp).unit_spec
      rw [hcoe, ZMod.val_natCast_of_lt hkp]
    · intro u _
      have hne : (u : ZMod p) ≠ 0 := u.ne_zero
      have hpos : 1 ≤ (u : ZMod p).val := Nat.pos_of_ne_zero (fun h => hne (by
        have := ZMod.natCast_zmod_val (u : ZMod p)
        rw [h, Nat.cast_zero] at this
        exact this.symm))
      have hmem : (u : ZMod p).val ∈ Ico 1 p := Finset.mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩
      simp only [hmem, ↓reduceDIte]
      ext
      have hcoe : ((isUnit_natCast_zmod_prime hp hpos (ZMod.val_lt _)).unit : ZMod p) =
          ((u : ZMod p).val : ZMod p) :=
        (isUnit_natCast_zmod_prime hp hpos (ZMod.val_lt _)).unit_spec
      rw [hcoe, ZMod.natCast_zmod_val]
    · intro k hk
      simp only [hk, ↓reduceDIte]
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      set u : (ZMod p)ˣ := (isUnit_natCast_zmod_prime hp hk1 hkp).unit
      have hu : (u : ZMod p) = (k : ZMod p) := (isUnit_natCast_zmod_prime hp hk1 hkp).unit_spec
      have hinv : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = (k : ZMod p)⁻¹ := by
        have h1 : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have h2 : (u : ZMod p) * (k : ZMod p)⁻¹ = 1 := by
          rw [hu]; exact mul_inv_cancel_zmod_prime hp hk1 hkp
        exact mul_left_cancel₀ u.ne_zero (h1.trans h2.symm)
      rw [hinv]
  rw [hsum_units]
  -- Pick a generator `g` of the cyclic group `(ZMod p)ˣ` of order `p - 1`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgs_ne : (g ^ s : (ZMod p)ˣ) ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ s := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle : p - 1 ≤ s := Nat.le_of_dvd hs1 hdvd
    omega
  have hgs_val_ne : ((g⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s ≠ 1 := by
    intro h1
    apply hgs_ne
    have hinv_s : (g⁻¹ ^ s : (ZMod p)ˣ) = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact h1
    calc g ^ s = ((g⁻¹) ^ s)⁻¹ := by rw [inv_pow, inv_inv]
      _ = 1⁻¹ := by rw [hinv_s]
      _ = 1 := inv_one
  set S : ZMod p := ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s
  have hshift : ((g⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s * S = S := by
    simp only [S, Finset.mul_sum]
    have hstep : ∀ u : (ZMod p)ˣ,
        ((g⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s =
          (((g * u)⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s := by
      intro u
      rw [← mul_pow, mul_inv_rev, Units.val_mul, mul_comm]
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun v : (ZMod p)ˣ => ((v⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s)
  have hzero : (((g⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s - 1) * S = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgs_val_ne)

/-- Lemma 2(1): For prime $p \ge 7$ and $1 \le s \le 4$, $p \mid H_s$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_Hsum {p s : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ Hsum p s := by
  apply pow_dvd_one_of_castHom_prime_eq_zero hp.pos (by omega : 1 ≤ 5)
  have h1 : ZMod.castHom (dvd_pow_self p (by omega : 5 ≠ 0)) (ZMod p) (Hsum p s) =
      ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ s := by
    unfold Hsum hPow inv5
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [map_pow, castHom_prime_inv_of_coprime hp (by omega : 1 ≤ 5)
      (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
  rw [h1]
  exact zmod_prime_sum_inv_pow_eq_zero hp hs1 (by omega : s < p - 1)

lemma pow_dvd_H1_one {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ Hsum p 1 := pow_dvd_Hsum hp hp7 (by omega) (by omega)

theorem pow_dvd_H2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ Hsum p 2 := pow_dvd_Hsum hp hp7 (by omega) (by omega)

theorem pow_dvd_H4 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ Hsum p 4 := pow_dvd_Hsum hp hp7 (by omega) (by omega)

/-- Reindexing `k ↦ p - k` on `Ico 1 p`. -/
lemma sum_Ico_reflect {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ → R) :
    ∑ k ∈ Ico 1 p, f (p - k) = ∑ k ∈ Ico 1 p, f k := by
  refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro _ _; rfl

/-- Helper: `p ∣ (inv5 p (p - k) + inv5 p k)` in `ZMod (p ^ 5)` for `1 ≤ k < p`. -/
lemma pow_dvd_inv5_reflect_add {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ (inv5 p (p - k) + inv5 p k) := by
  have hpk1 : 1 ≤ p - k := by omega
  have hpkp : p - k < p := by omega
  have hunit : IsUnit ((k : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))) :=
    (isUnit_natCast_zmod_pow hp hk1 hkp).mul (isUnit_natCast_zmod_pow hp hpk1 hpkp)
  apply pow_dvd_of_mul_unit_dvd hunit
  have h1 := mul_inv5 hp hk1 hkp
  have h2 := mul_inv5 hp hpk1 hpkp
  have hadd : (k : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkp)]
  refine ⟨1, ?_⟩
  calc (k : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5)) * (inv5 p (p - k) + inv5 p k)
      = (k : ZMod (p ^ 5)) * (((p - k : ℕ) : ZMod (p ^ 5)) * inv5 p (p - k)) +
        ((p - k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * inv5 p k) := by ring
    _ = (k : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5)) := by rw [h1, h2]; ring
    _ = (p : ZMod (p ^ 5)) ^ 1 * 1 := by rw [hadd, pow_one, mul_one]

/-- Exact algebraic identity in `ZMod (p ^ 5)` for `k⁻¹ + (p - k)⁻¹`. -/
lemma inv_add_reflect_inv {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    inv5 p k + inv5 p (p - k) + (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 +
      (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 3 + (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 4 =
      (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 * inv5 p (p - k) := by
  have hk_ne := mul_inv5 hp hk1 hkp
  have hpk1 : 1 ≤ p - k := by omega
  have hpkp : p - k < p := by omega
  have hpk_ne := mul_inv5 hp hpk1 hpkp
  have hcast : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) :=
    Nat.cast_sub (le_of_lt hkp)
  have hmul : (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) *
      (inv5 p k + inv5 p (p - k) + (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 +
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 3 + (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 4 -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 * inv5 p (p - k)) = 0 := by
    have hk4 : (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 = 1 := by
      rw [← mul_pow, hk_ne, one_pow]
    have hk3 : (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 3 = (k : ZMod (p ^ 5)) := by
      calc (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 3
          = (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * inv5 p k) ^ 3 := by ring
        _ = (k : ZMod (p ^ 5)) := by rw [hk_ne, one_pow, mul_one]
    have hk2 : (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 2 = (k : ZMod (p ^ 5)) ^ 2 := by
      calc (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 2
          = (k : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5)) * inv5 p k) ^ 2 := by ring
        _ = (k : ZMod (p ^ 5)) ^ 2 := by rw [hk_ne, one_pow, mul_one]
    have hk1' : (k : ZMod (p ^ 5)) ^ 4 * inv5 p k = (k : ZMod (p ^ 5)) ^ 3 := by
      calc (k : ZMod (p ^ 5)) ^ 4 * inv5 p k
          = (k : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5)) * inv5 p k) := by ring
        _ = (k : ZMod (p ^ 5)) ^ 3 := by rw [hk_ne, mul_one]
    calc (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) *
          (inv5 p k + inv5 p (p - k) + (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 +
            (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 3 + (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 4 -
            (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 * inv5 p (p - k))
        = ((p - k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) ^ 4 * inv5 p k) +
          (k : ZMod (p ^ 5)) ^ 4 * (((p - k : ℕ) : ZMod (p ^ 5)) * inv5 p (p - k)) +
          (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 2) +
          (p : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 3) +
          (p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4) -
          (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4) *
            (((p - k : ℕ) : ZMod (p ^ 5)) * inv5 p (p - k)) := by ring
      _ = ((p - k : ℕ) : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) ^ 3 + (k : ZMod (p ^ 5)) ^ 4 +
          (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) ^ 2 +
          (p : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) +
          (p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5)) - (p : ZMod (p ^ 5)) ^ 4 := by
          rw [hk1', hk2, hk3, hk4, hpk_ne]; ring
      _ = 0 := by rw [hcast]; ring
  have hu : IsUnit ((k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5))) :=
    ((isUnit_natCast_zmod_pow hp hk1 hkp).pow 4).mul (isUnit_natCast_zmod_pow hp hpk1 hpkp)
  exact sub_eq_zero.mp (hu.mul_left_cancel (hmul.trans (mul_zero _).symm))

/-- Lemma 2(2): For prime $p \ge 7$, $p^2 \mid H_3$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_H3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 2 ∣ Hsum p 3 := by
  have hterm : ∀ k ∈ Ico 1 p,
      (p : ZMod (p ^ 5)) ^ 2 ∣
        ((inv5 p k) ^ 3 + (inv5 p (p - k)) ^ 3 + 3 * (p : ZMod (p ^ 5)) * (inv5 p k) ^ 4) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have hpk1 : 1 ≤ p - k := by omega
    have hpkp : p - k < p := by omega
    have hk_ne := mul_inv5 hp hk1 hkp
    have hpk_ne := mul_inv5 hp hpk1 hpkp
    have hcast : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) :=
      Nat.cast_sub (le_of_lt hkp)
    have hhu : IsUnit ((k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3) :=
      ((isUnit_natCast_zmod_pow hp hk1 hkp).pow 4).mul
        ((isUnit_natCast_zmod_pow hp hpk1 hpkp).pow 3)
    apply pow_dvd_of_mul_unit_dvd hhu
    have hk3 : (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 3 = (k : ZMod (p ^ 5)) := by
      calc (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 3
          = (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * inv5 p k) ^ 3 := by ring
        _ = (k : ZMod (p ^ 5)) := by rw [hk_ne, one_pow, mul_one]
    have hk4 : (k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 = 1 := by
      rw [← mul_pow, hk_ne, one_pow]
    have hpk3 : ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 * (inv5 p (p - k)) ^ 3 = 1 := by
      rw [← mul_pow, hpk_ne, one_pow]
    refine ⟨3 * (p : ZMod (p ^ 5)) ^ 2 - 8 * (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) +
        6 * (k : ZMod (p ^ 5)) ^ 2, ?_⟩
    calc (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
          ((inv5 p k) ^ 3 + (inv5 p (p - k)) ^ 3 + 3 * (p : ZMod (p ^ 5)) * (inv5 p k) ^ 4)
        = ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 3) +
          (k : ZMod (p ^ 5)) ^ 4 * (((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 * (inv5 p (p - k)) ^ 3) +
          3 * (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
            ((k : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4) := by ring
      _ = ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 * (k : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)) ^ 4 +
          3 * (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 := by
          rw [hk3, hpk3, hk4]; ring
      _ = (p : ZMod (p ^ 5)) ^ 2 * (3 * (p : ZMod (p ^ 5)) ^ 2 -
            8 * (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) + 6 * (k : ZMod (p ^ 5)) ^ 2) := by
          rw [hcast]; ring
  have hsum_dvd := Finset.dvd_sum hterm
  have hsum_eq : ∑ k ∈ Ico 1 p, ((inv5 p k) ^ 3 + (inv5 p (p - k)) ^ 3 +
      3 * (p : ZMod (p ^ 5)) * (inv5 p k) ^ 4) =
      2 * Hsum p 3 + 3 * (p : ZMod (p ^ 5)) * Hsum p 4 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have href : ∑ k ∈ Ico 1 p, (inv5 p (p - k)) ^ 3 = Hsum p 3 :=
      sum_Ico_reflect p (fun k => (inv5 p k) ^ 3)
    rw [href]
    unfold Hsum hPow
    ring
  rw [hsum_eq] at hsum_dvd
  have h4 : (p : ZMod (p ^ 5)) ^ 2 ∣ (3 * (p : ZMod (p ^ 5)) * Hsum p 4) := by
    rcases pow_dvd_H4 hp hp7 with ⟨q, hq⟩
    exact ⟨3 * q, by rw [hq]; ring⟩
  have h2H3 : (p : ZMod (p ^ 5)) ^ 2 ∣ (2 * Hsum p 3) := by
    simpa [add_sub_cancel_right] using dvd_sub hsum_dvd h4
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  exact pow_dvd_of_mul_unit_dvd h2u h2H3

/-- Lemma 2(3): For prime $p \ge 7$, $p^4 \mid (2 H_1 + p H_2)$, $p^2 \mid H_1$, and
$2 p H_1 = -W$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_two_H1_add_p_H2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 ∣ (2 * Hsum p 1 + (p : ZMod (p ^ 5)) * Hsum p 2) := by
  have hsum : ∑ k ∈ Ico 1 p, (inv5 p k + inv5 p (p - k) +
      (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 +
      (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 3 +
      (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 4) =
      ∑ k ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 * inv5 p (p - k) :=
    Finset.sum_congr rfl (fun k hk =>
      inv_add_reflect_inv hp (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
  have hlhs : ∑ k ∈ Ico 1 p, (inv5 p k + inv5 p (p - k) +
      (p : ZMod (p ^ 5)) * (inv5 p k) ^ 2 +
      (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 3 +
      (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 4) =
      2 * Hsum p 1 + (p : ZMod (p ^ 5)) * Hsum p 2 +
      (p : ZMod (p ^ 5)) ^ 2 * Hsum p 3 + (p : ZMod (p ^ 5)) ^ 3 * Hsum p 4 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have href : ∑ k ∈ Ico 1 p, inv5 p (p - k) = Hsum p 1 := by
      simpa [Hsum, hPow, pow_one] using sum_Ico_reflect p (fun k => inv5 p k)
    rw [href]
    unfold Hsum hPow
    simp only [pow_one]
    ring
  have hrhs_dvd : (p : ZMod (p ^ 5)) ^ 4 ∣
      ∑ k ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4 * inv5 p (p - k) :=
    Finset.dvd_sum (fun k _ => ⟨(inv5 p k) ^ 4 * inv5 p (p - k), by ring⟩)
  rw [hlhs] at hsum
  rw [← hsum] at hrhs_dvd
  have h3 : (p : ZMod (p ^ 5)) ^ 4 ∣ ((p : ZMod (p ^ 5)) ^ 2 * Hsum p 3) := by
    rcases pow_dvd_H3 hp hp7 with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; ring⟩
  have h4 : (p : ZMod (p ^ 5)) ^ 4 ∣ ((p : ZMod (p ^ 5)) ^ 3 * Hsum p 4) := by
    rcases pow_dvd_H4 hp hp7 with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; ring⟩
  simpa [add_sub_cancel_right] using dvd_sub (dvd_sub hrhs_dvd h4) h3

theorem pow_dvd_H1 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 2 ∣ Hsum p 1 := by
  have h4 := pow_dvd_two_H1_add_p_H2 hp hp7
  have h2_sum : (p : ZMod (p ^ 5)) ^ 2 ∣ (2 * Hsum p 1 + (p : ZMod (p ^ 5)) * Hsum p 2) :=
    dvd_trans ⟨(p : ZMod (p ^ 5)) ^ 2, by ring⟩ h4
  have hpH2 : (p : ZMod (p ^ 5)) ^ 2 ∣ ((p : ZMod (p ^ 5)) * Hsum p 2) := by
    rcases pow_dvd_H2 hp hp7 with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; ring⟩
  have h2H1 : (p : ZMod (p ^ 5)) ^ 2 ∣ (2 * Hsum p 1) := by
    simpa [add_sub_cancel_right] using dvd_sub h2_sum hpH2
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  exact pow_dvd_of_mul_unit_dvd h2u h2H1

theorem two_mul_p_H1_eq_neg_W {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * (p : ZMod (p ^ 5)) * Hsum p 1 = -Wparam p := by
  have h := mul_eq_zero_of_pow_dvd (a := 1) (b := 4) (by omega) (pow_dvd_two_H1_add_p_H2 hp hp7)
  unfold Wparam
  linear_combination h

theorem pow_dvd_Wparam {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 ∣ Wparam p := by
  rcases pow_dvd_H2 hp hp7 with ⟨q, hq⟩
  exact ⟨q, by unfold Wparam; rw [hq]; ring⟩

/-- Lemma 2(4a): $p \mid S_{2,2}$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_S22 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ S22 p := by
  have h2S22 : 2 * S22 p = (Hsum p 2) ^ 2 - Hsum p 4 := by
    have hrec : ∀ k : ℕ, 2 * ∑ m ∈ Ico 1 k, hPow (inv5 p) 2 m * (inv5 p m) ^ 2 =
        (hPow (inv5 p) 2 k) ^ 2 - hPow (inv5 p) 4 k := by
      intro k
      induction k with
      | zero => simp [hPow]
      | succ k ih =>
        by_cases hk : 1 ≤ k
        · rw [Finset.sum_Ico_succ_top hk, hPow_succ (inv5 p) 2 k hk, hPow_succ (inv5 p) 4 k hk]
          linear_combination ih
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [hPow]
    simpa [S22, Hsum, Hpref] using hrec p
  have hdvd : (p : ZMod (p ^ 5)) ^ 1 ∣ (2 * S22 p) := by
    rw [h2S22]
    have h2 : (p : ZMod (p ^ 5)) ^ 1 ∣ (Hsum p 2) ^ 2 := by
      rcases pow_dvd_H2 hp hp7 with ⟨q, hq⟩
      exact ⟨(p : ZMod (p ^ 5)) * q ^ 2, by rw [hq]; ring⟩
    exact dvd_sub h2 (pow_dvd_H4 hp hp7)
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  exact pow_dvd_of_mul_unit_dvd h2u hdvd

/-- Lemma 2(4b): $p \mid S_{3,1}$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_S31 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ S31 p := by
  apply pow_dvd_one_of_castHom_prime_eq_zero hp.pos (by omega : 1 ≤ 5)
  set φ := ZMod.castHom (dvd_pow_self p (by omega : 5 ≠ 0)) (ZMod p)
  have hS31_eq : φ (S31 p) =
      ∑ k ∈ Ico 1 p, (∑ j ∈ Ico 1 k, (j : ZMod p)⁻¹) * ((k : ZMod p)⁻¹) ^ 3 := by
    unfold S31 Hpref hPow inv5
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [map_mul, map_sum, map_pow, castHom_prime_inv_of_coprime hp (by omega)
      (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjp : j < p := lt_trans (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hk).2
    rw [pow_one]
    exact castHom_prime_inv_of_coprime hp (by omega) hj1 hjp
  rw [hS31_eq]
  set f : ℕ → ZMod p := fun j => (j : ZMod p)⁻¹
  set S31_p : ZMod p := ∑ k ∈ Ico 1 p, (∑ j ∈ Ico 1 k, f j) * (f k) ^ 3
  set S13_p : ZMod p := ∑ k ∈ Ico 1 p, (∑ j ∈ Ico 1 k, (f j) ^ 3) * f k
  have hshuf : S31_p + S13_p =
      (∑ k ∈ Ico 1 p, f k) * (∑ k ∈ Ico 1 p, (f k) ^ 3) - ∑ k ∈ Ico 1 p, (f k) ^ 4 := by
    have hrec : ∀ n : ℕ,
        (∑ k ∈ Ico 1 n, (∑ j ∈ Ico 1 k, f j) * (f k) ^ 3) +
        (∑ k ∈ Ico 1 n, (∑ j ∈ Ico 1 k, (f j) ^ 3) * f k) =
        (∑ k ∈ Ico 1 n, f k) * (∑ k ∈ Ico 1 n, (f k) ^ 3) - ∑ k ∈ Ico 1 n, (f k) ^ 4 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        by_cases hn : 1 ≤ n
        · simp only [Finset.sum_Ico_succ_top hn]
          linear_combination ih
        · have hn0 : n = 0 := by omega
          subst hn0
          simp
    exact hrec p
  have hsum_zero : ∀ s, 1 ≤ s → s ≤ 4 → ∑ k ∈ Ico 1 p, (f k) ^ s = 0 :=
    fun s hs1 hs4 => zmod_prime_sum_inv_pow_eq_zero hp hs1 (by omega : s < p - 1)
  have hsum_add : S31_p + S13_p = 0 := by
    rw [hshuf]
    have h1 : ∑ k ∈ Ico 1 p, f k = 0 := by simpa [pow_one] using hsum_zero 1 (by omega) (by omega)
    rw [h1, hsum_zero 3 (by omega) (by omega), hsum_zero 4 (by omega) (by omega)]
    ring
  have hf_neg : ∀ k ∈ Ico 1 p, f (p - k) = -f k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have hpk1 : 1 ≤ p - k := by omega
    have hpkp : p - k < p := by omega
    have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub (le_of_lt hkp), ZMod.natCast_self, zero_sub]
    have hu : IsUnit (k : ZMod p) := isUnit_natCast_zmod_prime hp hk1 hkp
    have hmul : (k : ZMod p) * f (p - k) = (k : ZMod p) * (-f k) := by
      have h1 : ((p - k : ℕ) : ZMod p) * f (p - k) = 1 := mul_inv_cancel_zmod_prime hp hpk1 hpkp
      rw [hcast] at h1
      have h2 : (k : ZMod p) * f k = 1 := mul_inv_cancel_zmod_prime hp hk1 hkp
      linear_combination -h1 + h2
    exact hu.mul_left_cancel hmul
  have href_eq : S31_p = S13_p := by
    set T := (Ico 1 p ×ˢ Ico 1 p).filter (fun x : ℕ × ℕ => x.1 < x.2)
    have h1 : S31_p = ∑ x ∈ T, f x.1 * (f x.2) ^ 3 := by
      simp only [S31_p, Finset.sum_mul, T, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter]
      omega
    have h2 : S13_p = ∑ x ∈ T, (f x.1) ^ 3 * f x.2 := by
      simp only [S13_p, Finset.sum_mul, T, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter]
      omega
    rw [h1, h2]
    refine Finset.sum_nbij' (fun x => (p - x.2, p - x.1)) (fun x => (p - x.2, p - x.1))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
      ext <;> dsimp <;> omega
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
      ext <;> dsimp <;> omega
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product] at hx
      dsimp
      rw [hf_neg x.2 hx.1.2, hf_neg x.1 hx.1.1]
      ring
  have h2S31 : (2 : ZMod p) * S31_p = 0 := by
    linear_combination hsum_add + href_eq
  have h2u : IsUnit (2 : ZMod p) := by
    simpa using isUnit_natCast_zmod_prime hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  exact h2u.mul_left_cancel (h2S31.trans (mul_zero _).symm)

end HarmonicModP5

section BinomialFactorizations

/-- Exact binomial factorization of `(p - 1).choose k` in `ZMod (p ^ 5)`. -/
theorem choose_pred_prime_zmod {p k : ℕ} (hp : p.Prime) (hkp : k < p) :
    (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) =
      (-1 : ZMod (p ^ 5)) ^ k * ∏ j ∈ Ico 1 (k + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkp' : k < p := by omega
    have hk1_pos : 1 ≤ k + 1 := by omega
    have hu : IsUnit ((k + 1 : ℕ) : ZMod (p ^ 5)) := isUnit_natCast_zmod_pow hp hk1_pos hkp
    apply hu.mul_left_cancel
    have hstep_nat : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      have h2 := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hstep_zmod : ((k + 1 : ℕ) : ZMod (p ^ 5)) * (((p - 1).choose (k + 1) : ℕ) : ZMod (p ^ 5)) =
        (((p - 1 - k : ℕ) : ZMod (p ^ 5))) * (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) hstep_nat
    rw [hstep_zmod, ih hkp', Finset.prod_Ico_succ_top hk1_pos]
    have hcast : ((p - 1 - k : ℕ) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) - ((k + 1 : ℕ) : ZMod (p ^ 5)) := by
      have hsub : p - 1 - k = p - (k + 1) := by omega
      rw [hsub, Nat.cast_sub (le_of_lt hkp)]
    have hk1_mul := mul_inv5 hp hk1_pos hkp
    rw [hcast]
    calc ((p : ZMod (p ^ 5)) - ((k + 1 : ℕ) : ZMod (p ^ 5))) *
          ((-1 : ZMod (p ^ 5)) ^ k * ∏ j ∈ Ico 1 (k + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p j))
        = (-1 : ZMod (p ^ 5)) ^ (k + 1) *
          (((k + 1 : ℕ) : ZMod (p ^ 5)) -
            (p : ZMod (p ^ 5)) * (((k + 1 : ℕ) : ZMod (p ^ 5)) * inv5 p (k + 1))) *
          ∏ j ∈ Ico 1 (k + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by
          rw [hk1_mul, pow_succ (-1 : ZMod (p ^ 5)) k]; ring
      _ = ((k + 1 : ℕ) : ZMod (p ^ 5)) *
          ((-1 : ZMod (p ^ 5)) ^ (k + 1) *
            ((∏ j ∈ Ico 1 (k + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p j)) *
              (1 - (p : ZMod (p ^ 5)) * inv5 p (k + 1)))) := by ring

/-- Exact binomial factorization of `p.choose k` for `1 ≤ k < p` in `ZMod (p ^ 5)`. -/
theorem choose_prime_zmod {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((p.choose k : ℕ) : ZMod (p ^ 5)) =
      (-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
        ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by
  have hu : IsUnit (k : ZMod (p ^ 5)) := isUnit_natCast_zmod_pow hp hk1 hkp
  apply hu.mul_left_cancel
  have habs : k * p.choose k = p * (p - 1).choose (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [hq]
    simpa [Nat.succ_sub_one] using (add_one_mul_choose_eq q m).symm
  have habs_z : (k : ZMod (p ^ 5)) * ((p.choose k : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * (((p - 1).choose (k - 1) : ℕ) : ZMod (p ^ 5)) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) habs
  rw [habs_z, choose_pred_prime_zmod hp (by omega : k - 1 < p)]
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub]
  have hk_mul := mul_inv5 hp hk1 hkp
  calc (p : ZMod (p ^ 5)) *
        ((-1 : ZMod (p ^ 5)) ^ (k - 1) * ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j))
      = ((k : ZMod (p ^ 5)) * inv5 p k) * (p : ZMod (p ^ 5)) *
        (-1 : ZMod (p ^ 5)) ^ (k - 1) * ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by
        rw [hk_mul, one_mul]; ring
    _ = (k : ZMod (p ^ 5)) *
        ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
          ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)) := by ring

/-- Exact binomial factorization of `(p + k).choose k` for `k < p` in `ZMod (p ^ 5)`. -/
theorem choose_add_prime_zmod {p k : ℕ} (hp : p.Prime) (hkp : k < p) :
    (((p + k).choose k : ℕ) : ZMod (p ^ 5)) =
      ∏ j ∈ Ico 1 (k + 1), (1 + (p : ZMod (p ^ 5)) * inv5 p j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkp' : k < p := by omega
    have hk1_pos : 1 ≤ k + 1 := by omega
    have hu : IsUnit ((k + 1 : ℕ) : ZMod (p ^ 5)) := isUnit_natCast_zmod_pow hp hk1_pos hkp
    apply hu.mul_left_cancel
    have hstep_nat : (k + 1) * (p + (k + 1)).choose (k + 1) = (p + k + 1) * (p + k).choose k := by
      have h := add_one_mul_choose_eq (p + k) k
      have h1 : p + (k + 1) = p + k + 1 := by omega
      rw [h1]; linarith
    have hstep_z : ((k + 1 : ℕ) : ZMod (p ^ 5)) * (((p + (k + 1)).choose (k + 1) : ℕ) : ZMod (p ^ 5)) =
        (((p + k + 1 : ℕ) : ZMod (p ^ 5))) * (((p + k).choose k : ℕ) : ZMod (p ^ 5)) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) hstep_nat
    rw [hstep_z, ih hkp', Finset.prod_Ico_succ_top hk1_pos]
    have hk1_mul := mul_inv5 hp hk1_pos hkp
    have hcast : ((p + k + 1 : ℕ) : ZMod (p ^ 5)) =
        ((k + 1 : ℕ) : ZMod (p ^ 5)) * (1 + (p : ZMod (p ^ 5)) * inv5 p (k + 1)) := by
      calc ((p + k + 1 : ℕ) : ZMod (p ^ 5))
          = ((k + 1 : ℕ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) := by push_cast; ring
        _ = ((k + 1 : ℕ) : ZMod (p ^ 5)) +
            (p : ZMod (p ^ 5)) * (((k + 1 : ℕ) : ZMod (p ^ 5)) * inv5 p (k + 1)) := by
            rw [hk1_mul, mul_one]
        _ = ((k + 1 : ℕ) : ZMod (p ^ 5)) * (1 + (p : ZMod (p ^ 5)) * inv5 p (k + 1)) := by ring
    rw [hcast]
    ring

/-- Exact binomial factorization of `(p - 1 + k).choose k` for `1 ≤ k < p` in `ZMod (p ^ 5)`. -/
theorem choose_pred_add_prime_zmod {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * inv5 p k * ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j) := by
  have hu : IsUnit (k : ZMod (p ^ 5)) := isUnit_natCast_zmod_pow hp hk1 hkp
  apply hu.mul_left_cancel
  have habs : k * (p - 1 + k).choose k = p * (p + (k - 1)).choose (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hsub1 : p - 1 + (m + 1) = p + m := by have := hp.pos; omega
    have hsub2 : m + 1 - 1 = m := by omega
    rw [hsub1, hsub2]
    have h4 := Nat.choose_succ_right_eq (p + m) m
    have h5 : p + m - m = p := by omega
    rw [h5] at h4
    linarith
  have habs_z : (k : ZMod (p ^ 5)) * (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * (((p + (k - 1)).choose (k - 1) : ℕ) : ZMod (p ^ 5)) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) habs
  rw [habs_z, choose_add_prime_zmod hp (by omega : k - 1 < p)]
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub]
  have hk_mul := mul_inv5 hp hk1 hkp
  calc (p : ZMod (p ^ 5)) * ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)
      = ((k : ZMod (p ^ 5)) * inv5 p k) * (p : ZMod (p ^ 5)) *
        ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j) := by rw [hk_mul, one_mul]
    _ = (k : ZMod (p ^ 5)) *
        ((p : ZMod (p ^ 5)) * inv5 p k * ∏ j ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p j)) := by ring

/-- Exact factorization of `(a * p).choose p` in `ZMod (p ^ 5)` for any `a ≥ 1`. -/
theorem choose_mul_prime_zmod {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (((a * p).choose p : ℕ) : ZMod (p ^ 5)) =
      (a : ZMod (p ^ 5)) *
        ∏ j ∈ Ico 1 p, (1 + ((a - 1 : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) * inv5 p j) := by
  have hnat_step : ∀ m : ℕ, m < p →
      ((((a - 1) * p + m).choose m : ℕ) : ZMod (p ^ 5)) =
        ∏ j ∈ Ico 1 (m + 1), (1 + ((a - 1 : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) * inv5 p j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hu : IsUnit ((m + 1 : ℕ) : ZMod (p ^ 5)) := isUnit_natCast_zmod_pow hp hm1 hm
      apply hu.mul_left_cancel
      have hrec : (m + 1) * ((a - 1) * p + (m + 1)).choose (m + 1) =
          ((a - 1) * p + m + 1) * ((a - 1) * p + m).choose m := by
        have h := add_one_mul_choose_eq ((a - 1) * p + m) m
        have h1 : (a - 1) * p + (m + 1) = (a - 1) * p + m + 1 := by omega
        rw [h1]; linarith
      have hrec_z : ((m + 1 : ℕ) : ZMod (p ^ 5)) *
          ((((a - 1) * p + (m + 1)).choose (m + 1) : ℕ) : ZMod (p ^ 5)) =
          (((a - 1) * p + m + 1 : ℕ) : ZMod (p ^ 5)) *
          ((((a - 1) * p + m).choose m : ℕ) : ZMod (p ^ 5)) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) hrec
      rw [hrec_z, ih (by omega), Finset.prod_Ico_succ_top hm1]
      have hm_mul := mul_inv5 hp hm1 hm
      have hcast : (((a - 1) * p + m + 1 : ℕ) : ZMod (p ^ 5)) =
          ((m + 1 : ℕ) : ZMod (p ^ 5)) *
            (1 + ((a - 1 : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) * inv5 p (m + 1)) := by
        calc (((a - 1) * p + m + 1 : ℕ) : ZMod (p ^ 5))
            = ((m + 1 : ℕ) : ZMod (p ^ 5)) + ((a - 1 : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) := by
              push_cast; ring
          _ = ((m + 1 : ℕ) : ZMod (p ^ 5)) +
              ((a - 1 : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) *
                (((m + 1 : ℕ) : ZMod (p ^ 5)) * inv5 p (m + 1)) := by rw [hm_mul, mul_one]
          _ = ((m + 1 : ℕ) : ZMod (p ^ 5)) *
              (1 + ((a - 1 : ℕ) : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) * inv5 p (m + 1)) := by ring
      rw [hcast]; ring
  have hp_pos : 0 < p := hp.pos
  have habs : p * (a * p).choose p = (a * p) * (a * p - 1).choose (p - 1) := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have haq : a * p = (a * p - 1) + 1 := by
      have : 1 ≤ a * p := Nat.mul_pos (by omega) hp_pos
      omega
    have h := add_one_mul_choose_eq (a * p - 1) q
    have hq1 : q + 1 = p := by omega
    rw [hq1, ← haq] at h
    have hq2 : p - 1 = q := by omega
    rw [hq2]; linarith
  have habs_div : (a * p).choose p = a * ((a - 1) * p + (p - 1)).choose (p - 1) := by
    have hsub : a * p - 1 = (a - 1) * p + (p - 1) := by
      have : a * p = (a - 1) * p + p := by
        calc a * p = (a - 1 + 1) * p := by rw [Nat.sub_add_cancel ha]
          _ = (a - 1) * p + p := by ring
      omega
    rw [hsub] at habs
    exact Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)
  have hcast_eq : (((a * p).choose p : ℕ) : ZMod (p ^ 5)) =
      (a : ZMod (p ^ 5)) * ((((a - 1) * p + (p - 1)).choose (p - 1) : ℕ) : ZMod (p ^ 5)) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) habs_div
  rw [hcast_eq, hnat_step (p - 1) (by omega)]
  have hsub : p - 1 + 1 = p := by omega
  rw [hsub]

/-- Lemma 3: For prime $p \ge 7$ and $a \ge 1$,
$2 \binom{ap}{p} = 2a - a^2(a-1) W$ in `ZMod (p ^ 5)`. -/
theorem two_mul_choose_mul_prime_mod_p5 {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (ha : 1 ≤ a) :
    2 * (((a * p).choose p : ℕ) : ZMod (p ^ 5)) =
      2 * (a : ZMod (p ^ 5)) - (a : ZMod (p ^ 5)) ^ 2 * ((a - 1 : ℕ) : ZMod (p ^ 5)) * Wparam p := by
  rw [choose_mul_prime_zmod hp ha]
  set c : ZMod (p ^ 5) := ((a - 1 : ℕ) : ZMod (p ^ 5))
  set t : ZMod (p ^ 5) := c * (p : ZMod (p ^ 5))
  have hprod_dvd := prod_one_add_mul_mod_pow5 (inv5 p) t p
  have ht5 : t ^ 5 = 0 := by
    calc t ^ 5 = c ^ 5 * (p : ZMod (p ^ 5)) ^ 5 := by ring
      _ = 0 := by rw [zmod_pow_eq_zero, mul_zero]
  have hprod : ∏ j ∈ Ico 1 p, (1 + t * inv5 p j) =
      1 + t * e1 (inv5 p) p + t ^ 2 * e2 (inv5 p) p +
      t ^ 3 * e3 (inv5 p) p + t ^ 4 * e4 (inv5 p) p := by
    rcases hprod_dvd with ⟨q, hq⟩
    rw [ht5, zero_mul] at hq
    exact sub_eq_zero.mp hq
  have he1 : e1 (inv5 p) p = Hsum p 1 := e1_eq_hPow_one (inv5 p) p
  have h2e2 : 2 * e2 (inv5 p) p = (Hsum p 1) ^ 2 - Hsum p 2 := by
    have := newton_e2 (inv5 p) p
    unfold Hsum
    rw [he1] at this
    simpa [Hsum, sq] using this
  have hH1_sq : (p : ZMod (p ^ 5)) ^ 4 ∣ (Hsum p 1) ^ 2 := by
    rcases pow_dvd_H1 hp hp7 with ⟨q, hq⟩
    exact ⟨q ^ 2, by rw [hq]; ring⟩
  have h2e2_p1 : (p : ZMod (p ^ 5)) ^ 1 ∣ e2 (inv5 p) p := by
    have hd : (p : ZMod (p ^ 5)) ^ 1 ∣ (2 * e2 (inv5 p) p) := by
      rw [h2e2]
      exact dvd_sub (dvd_trans ⟨(p : ZMod (p ^ 5)) ^ 3, by ring⟩ hH1_sq) (pow_dvd_H2 hp hp7)
    have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
      simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
    exact pow_dvd_of_mul_unit_dvd h2u hd
  have he3_p2 : (p : ZMod (p ^ 5)) ^ 2 ∣ e3 (inv5 p) p := by
    have hd : (p : ZMod (p ^ 5)) ^ 2 ∣ (3 * e3 (inv5 p) p) := by
      rw [newton_e3 (inv5 p) p, he1]
      have h1 : (p : ZMod (p ^ 5)) ^ 2 ∣ (e2 (inv5 p) p * Hsum p 1) := by
        rcases h2e2_p1 with ⟨q1, hq1⟩
        rcases pow_dvd_H1 hp hp7 with ⟨q2, hq2⟩
        exact ⟨(p : ZMod (p ^ 5)) * q1 * q2, by rw [hq1, hq2]; ring⟩
      have h2 : (p : ZMod (p ^ 5)) ^ 2 ∣ (Hsum p 1 * Hsum p 2) := by
        rcases pow_dvd_H1 hp hp7 with ⟨q1, hq1⟩
        rcases pow_dvd_H2 hp hp7 with ⟨q2, hq2⟩
        exact ⟨(p : ZMod (p ^ 5)) * q1 * q2, by rw [hq1, hq2]; ring⟩
      exact dvd_add (dvd_sub h1 h2) (pow_dvd_H3 hp hp7)
    have h3u : IsUnit (3 : ZMod (p ^ 5)) := by
      simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 3) (by omega : 3 < p)
    exact pow_dvd_of_mul_unit_dvd h3u hd
  have he4_p1 : (p : ZMod (p ^ 5)) ^ 1 ∣ e4 (inv5 p) p := by
    have hd : (p : ZMod (p ^ 5)) ^ 1 ∣ (4 * e4 (inv5 p) p) := by
      rw [newton_e4 (inv5 p) p, he1]
      have h1 : (p : ZMod (p ^ 5)) ^ 1 ∣ (e3 (inv5 p) p * Hsum p 1) := by
        rcases he3_p2 with ⟨q, hq⟩
        exact ⟨(p : ZMod (p ^ 5)) * q * Hsum p 1, by rw [hq]; ring⟩
      have h2 : (p : ZMod (p ^ 5)) ^ 1 ∣ (e2 (inv5 p) p * Hsum p 2) := by
        rcases h2e2_p1 with ⟨q, hq⟩
        exact ⟨q * Hsum p 2, by rw [hq]; ring⟩
      have h3 : (p : ZMod (p ^ 5)) ^ 1 ∣ (Hsum p 1 * Hsum p 3) := by
        rcases pow_dvd_H1 hp hp7 with ⟨q, hq⟩
        exact ⟨(p : ZMod (p ^ 5)) * q * Hsum p 3, by rw [hq]; ring⟩
      exact dvd_sub (dvd_add (dvd_sub h1 h2) h3) (pow_dvd_H4 hp hp7)
    have h4u : IsUnit (4 : ZMod (p ^ 5)) := by
      simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 4) (by omega : 4 < p)
    exact pow_dvd_of_mul_unit_dvd h4u hd
  have ht3e3 : t ^ 3 * e3 (inv5 p) p = 0 := by
    have h := mul_eq_zero_of_pow_dvd (a := 3) (b := 2) (by omega) he3_p2
    calc t ^ 3 * e3 (inv5 p) p = c ^ 3 * ((p : ZMod (p ^ 5)) ^ 3 * e3 (inv5 p) p) := by ring
      _ = 0 := by rw [h, mul_zero]
  have ht4e4 : t ^ 4 * e4 (inv5 p) p = 0 := by
    have h := mul_eq_zero_of_pow_dvd (a := 4) (b := 1) (by omega) he4_p1
    calc t ^ 4 * e4 (inv5 p) p = c ^ 4 * ((p : ZMod (p ^ 5)) ^ 4 * e4 (inv5 p) p) := by ring
      _ = 0 := by rw [h, mul_zero]
  have h2p2e2 : 2 * (p : ZMod (p ^ 5)) ^ 2 * e2 (inv5 p) p = -Wparam p := by
    have h0 := mul_eq_zero_of_pow_dvd (a := 2) (b := 4) (by omega) hH1_sq
    unfold Wparam
    linear_combination (p : ZMod (p ^ 5)) ^ 2 * h2e2 + h0
  have h2pH1 : 2 * (p : ZMod (p ^ 5)) * Hsum p 1 = -Wparam p := two_mul_p_H1_eq_neg_W hp hp7
  have hprod_simp : ∏ j ∈ Ico 1 p, (1 + c * (p : ZMod (p ^ 5)) * inv5 p j) =
      1 + c * (p : ZMod (p ^ 5)) * Hsum p 1 + c ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * e2 (inv5 p) p := by
    change ∏ j ∈ Ico 1 p, (1 + t * inv5 p j) = _
    rw [hprod, ht3e3, ht4e4, he1]
    simp only [t]
    ring
  rw [hprod_simp]
  have hc_add : c + 1 = (a : ZMod (p ^ 5)) := by
    have h : (a - 1) + 1 = a := Nat.sub_add_cancel ha
    simpa [c, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod (p ^ 5))) h
  calc 2 * ((a : ZMod (p ^ 5)) *
        (1 + c * (p : ZMod (p ^ 5)) * Hsum p 1 + c ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * e2 (inv5 p) p))
      = 2 * (a : ZMod (p ^ 5)) +
        (a : ZMod (p ^ 5)) * c * (2 * (p : ZMod (p ^ 5)) * Hsum p 1) +
        (a : ZMod (p ^ 5)) * c ^ 2 * (2 * (p : ZMod (p ^ 5)) ^ 2 * e2 (inv5 p) p) := by ring
    _ = 2 * (a : ZMod (p ^ 5)) - (a : ZMod (p ^ 5)) * c * (c + 1) * Wparam p := by
        rw [h2pH1, h2p2e2]; ring
    _ = 2 * (a : ZMod (p ^ 5)) - (a : ZMod (p ^ 5)) ^ 2 * c * Wparam p := by
        rw [hc_add]; ring

theorem choose_two_mul_prime_mod_p5 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) = 2 - 2 * Wparam p := by
  have h := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 2) (by omega)
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  apply h2u.mul_left_cancel
  linear_combination h

theorem fd3_choose_mod_p5 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (-3 : ZMod (p ^ 5)) * (((1 * p).choose p : ℕ) : ZMod (p ^ 5)) +
      3 * (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) -
      (((3 * p).choose p : ℕ) : ZMod (p ^ 5)) = 3 * Wparam p := by
  have h1 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 1) (by omega)
  have h2 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 2) (by omega)
  have h3 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 3) (by omega)
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  apply h2u.mul_left_cancel
  linear_combination -3 * h1 + 3 * h2 - h3

theorem fd4_choose_mod_p5 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (4 : ZMod (p ^ 5)) * (((1 * p).choose p : ℕ) : ZMod (p ^ 5)) -
      6 * (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) +
      4 * (((3 * p).choose p : ℕ) : ZMod (p ^ 5)) -
      (((4 * p).choose p : ℕ) : ZMod (p ^ 5)) = 0 := by
  have h1 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 1) (by omega)
  have h2 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 2) (by omega)
  have h3 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 3) (by omega)
  have h4 := two_mul_choose_mul_prime_mod_p5 hp hp7 (a := 4) (by omega)
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  apply h2u.mul_left_cancel
  linear_combination 4 * h1 - 6 * h2 + 4 * h3 - h4

end BinomialFactorizations

section PolyGMethod

/-- The integer polynomial $g(x) = \sum_{k=1}^{p-1} \frac{(-1)^k \binom{p}{k}}{p} x^k \in \mathbb{Z}[x]$. -/
noncomputable def gPoly (p : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Ico 1 p, Polynomial.C (((-1 : ℤ) ^ k * ((p.choose k / p : ℕ) : ℤ))) * Polynomial.X ^ k

lemma one_sub_X_pow_eq_sum (n : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) ^ n =
      ∑ k ∈ range (n + 1), Polynomial.C (((-1 : ℤ) ^ k * (n.choose k : ℤ))) * Polynomial.X ^ k := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [one_pow, mul_one, show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1 : ℤ) * Polynomial.X by simp,
    mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
  ring

lemma p_mul_gPoly {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    Polynomial.C (p : ℤ) * gPoly p = (1 - Polynomial.X) ^ p - 1 + Polynomial.X ^ p := by
  have hbin := one_sub_X_pow_eq_sum p
  have hp_pos : 0 < p := hp.pos
  have hsplit : ∑ k ∈ range (p + 1),
      Polynomial.C (((-1 : ℤ) ^ k * (p.choose k : ℤ))) * Polynomial.X ^ k =
      1 + (∑ k ∈ Ico 1 p, Polynomial.C (((-1 : ℤ) ^ k * (p.choose k : ℤ))) * Polynomial.X ^ k) -
      Polynomial.X ^ p := by
    rw [Finset.sum_range_succ]
    have h0 : range p = insert 0 (Ico 1 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    have hneg : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
    simp [hneg]
    ring
  rw [hbin, hsplit]
  have hcancel : (1 + (∑ k ∈ Ico 1 p, Polynomial.C (((-1 : ℤ) ^ k * (p.choose k : ℤ))) *
      Polynomial.X ^ k) - Polynomial.X ^ p) - 1 + Polynomial.X ^ p =
      ∑ k ∈ Ico 1 p, Polynomial.C (((-1 : ℤ) ^ k * (p.choose k : ℤ))) * Polynomial.X ^ k := by ring
  rw [hcancel]
  unfold gPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by have := (Finset.mem_Ico.mp hk).1; omega)
    (Finset.mem_Ico.mp hk).2
  have hmul : (p : ℤ) * ((p.choose k / p : ℕ) : ℤ) = (p.choose k : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  linear_combination (-1 : ℤ) ^ k * hmul

lemma coeff_one_sub_X_pow {n k : ℕ} (hk : k ≤ n) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff k = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  rw [one_sub_X_pow_eq_sum n, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro b _ hbk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hbk), mul_zero]
  · intro hk'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'

lemma eval_zero_one_sub_X_pow_sub_one (p : ℕ) :
    Polynomial.eval (0 : ℤ) ((1 - Polynomial.X : Polynomial ℤ) ^ p - 1) = 0 := by
  simp

lemma coeff_mul_X_pow_ge {R : Type*} [Semiring R] (f : Polynomial R) {k n : ℕ} (h : k < n) :
    (f * Polynomial.X ^ n).coeff k = 0 := by
  rw [Polynomial.coeff_mul_X_pow']
  simp [Nat.not_le.mpr h]

lemma coeff_p_mul_gPoly_pow3 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (p : ℤ) ^ 3 * ((gPoly p) ^ 3).coeff p =
      -3 * (((1 * p).choose p : ℕ) : ℤ) + 3 * (((2 * p).choose p : ℕ) : ℤ) -
        (((3 * p).choose p : ℕ) : ℤ) := by
  have h1 : ((Polynomial.C (p : ℤ) * gPoly p) ^ 3).coeff p =
      (p : ℤ) ^ 3 * ((gPoly p) ^ 3).coeff p := by
    rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  rw [← h1, p_mul_gPoly hp hp_odd]
  set q : Polynomial ℤ := (1 - Polynomial.X) ^ p - 1
  have hq0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact eval_zero_one_sub_X_pow_sub_one p
  have hexp : (q + Polynomial.X ^ p) ^ 3 =
      q ^ 3 + (3 * q ^ 2) * Polynomial.X ^ p + (3 * q) * Polynomial.X ^ (2 * p) +
        (1 : Polynomial ℤ) * Polynomial.X ^ (3 * p) := by ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add]
  have hp_pos : 0 < p := hp.pos
  have hc1 : ((3 * q ^ 2) * Polynomial.X ^ p).coeff p = 0 := by
    rw [Polynomial.coeff_mul_X_pow', if_pos (le_refl p), Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hq0]
  have hc2 : ((3 * q) * Polynomial.X ^ (2 * p)).coeff p = 0 :=
    coeff_mul_X_pow_ge _ (by omega)
  have hc3 : ((1 : Polynomial ℤ) * Polynomial.X ^ (3 * p)).coeff p = 0 :=
    coeff_mul_X_pow_ge _ (by omega)
  rw [hc1, hc2, hc3, add_zero, add_zero, add_zero]
  have hq3 : q ^ 3 =
      (1 - Polynomial.X : Polynomial ℤ) ^ (3 * p) -
      3 * (1 - Polynomial.X : Polynomial ℤ) ^ (2 * p) +
      3 * (1 - Polynomial.X : Polynomial ℤ) ^ (1 * p) - 1 := by
    simp only [q, one_mul]
    rw [show 3 * p = p * 3 by ring, show 2 * p = p * 2 by ring, pow_mul, pow_mul]
    ring
  rw [hq3]
  have hneg : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_one, show p ≠ 0 by omega, ↓reduceIte,
    coeff_one_sub_X_pow (by omega : p ≤ 3 * p),
    coeff_one_sub_X_pow (by omega : p ≤ 2 * p),
    coeff_one_sub_X_pow (by omega : p ≤ 1 * p), hneg]
  ring

lemma coeff_p_mul_gPoly_pow4 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (p : ℤ) ^ 4 * ((gPoly p) ^ 4).coeff p =
      4 * (((1 * p).choose p : ℕ) : ℤ) - 6 * (((2 * p).choose p : ℕ) : ℤ) +
        4 * (((3 * p).choose p : ℕ) : ℤ) - (((4 * p).choose p : ℕ) : ℤ) := by
  have h1 : ((Polynomial.C (p : ℤ) * gPoly p) ^ 4).coeff p =
      (p : ℤ) ^ 4 * ((gPoly p) ^ 4).coeff p := by
    rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  rw [← h1, p_mul_gPoly hp hp_odd]
  set q : Polynomial ℤ := (1 - Polynomial.X) ^ p - 1
  have hq0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact eval_zero_one_sub_X_pow_sub_one p
  have hexp : (q + Polynomial.X ^ p) ^ 4 =
      q ^ 4 + (4 * q ^ 3) * Polynomial.X ^ p + (6 * q ^ 2) * Polynomial.X ^ (2 * p) +
        (4 * q) * Polynomial.X ^ (3 * p) + (1 : Polynomial ℤ) * Polynomial.X ^ (4 * p) := by ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add]
  have hp_pos : 0 < p := hp.pos
  have hc1 : ((4 * q ^ 3) * Polynomial.X ^ p).coeff p = 0 := by
    rw [Polynomial.coeff_mul_X_pow', if_pos (le_refl p), Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hq0]
  have hc2 : ((6 * q ^ 2) * Polynomial.X ^ (2 * p)).coeff p = 0 :=
    coeff_mul_X_pow_ge _ (by omega)
  have hc3 : ((4 * q) * Polynomial.X ^ (3 * p)).coeff p = 0 :=
    coeff_mul_X_pow_ge _ (by omega)
  have hc4 : ((1 : Polynomial ℤ) * Polynomial.X ^ (4 * p)).coeff p = 0 :=
    coeff_mul_X_pow_ge _ (by omega)
  rw [hc1, hc2, hc3, hc4, add_zero, add_zero, add_zero, add_zero]
  have hq4 : q ^ 4 =
      (1 - Polynomial.X : Polynomial ℤ) ^ (4 * p) -
      4 * (1 - Polynomial.X : Polynomial ℤ) ^ (3 * p) +
      6 * (1 - Polynomial.X : Polynomial ℤ) ^ (2 * p) -
      4 * (1 - Polynomial.X : Polynomial ℤ) ^ (1 * p) + 1 := by
    simp only [q, one_mul]
    rw [show 4 * p = p * 4 by ring, show 3 * p = p * 3 by ring,
      show 2 * p = p * 2 by ring, pow_mul, pow_mul, pow_mul]
    ring
  rw [hq4]
  have hneg : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_one, show p ≠ 0 by omega, ↓reduceIte,
    coeff_one_sub_X_pow (by omega : p ≤ 4 * p),
    coeff_one_sub_X_pow (by omega : p ≤ 3 * p),
    coeff_one_sub_X_pow (by omega : p ≤ 2 * p),
    coeff_one_sub_X_pow (by omega : p ≤ 1 * p), hneg]
  ring

/-- Exact formula for `(gPoly p).coeff k` in `ZMod (p ^ 5)` for `1 ≤ k < p`. -/
lemma gPoly_coeff_eq_zmod {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (((gPoly p).coeff k : ℤ) : ZMod (p ^ 5)) =
      -(inv5 p k) * ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by
  have hcoeff : (gPoly p).coeff k = (-1 : ℤ) ^ k * ((p.choose k / p : ℕ) : ℤ) := by
    unfold gPoly
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro b _ hbk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hbk), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Ico.mpr ⟨hk1, hkp⟩) hnot
  rw [hcoeff]
  have habs_nat : k * (p.choose k / p) = (p - 1).choose (k - 1) := by
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
    have hmul : k * p.choose k = p * (p - 1).choose (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [hq]
      simpa [Nat.succ_sub_one] using (add_one_mul_choose_eq q m).symm
    have h1 : p * (k * (p.choose k / p)) = p * (p - 1).choose (k - 1) := by
      calc p * (k * (p.choose k / p)) = k * (p * (p.choose k / p)) := by ring
        _ = k * p.choose k := by rw [Nat.mul_div_cancel' hdvd]
        _ = p * (p - 1).choose (k - 1) := hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have habs_z : (k : ZMod (p ^ 5)) * ((p.choose k / p : ℕ) : ZMod (p ^ 5)) =
      (((p - 1).choose (k - 1) : ℕ) : ZMod (p ^ 5)) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 5))) habs_nat
  have hdiv_z : ((p.choose k / p : ℕ) : ZMod (p ^ 5)) =
      inv5 p k * (((p - 1).choose (k - 1) : ℕ) : ZMod (p ^ 5)) := by
    have hk_inv := inv5_mul hp hk1 hkp
    calc ((p.choose k / p : ℕ) : ZMod (p ^ 5))
        = (inv5 p k * (k : ZMod (p ^ 5))) * ((p.choose k / p : ℕ) : ZMod (p ^ 5)) := by
          rw [hk_inv, one_mul]
      _ = inv5 p k * ((k : ZMod (p ^ 5)) * ((p.choose k / p : ℕ) : ZMod (p ^ 5))) := by ring
      _ = inv5 p k * (((p - 1).choose (k - 1) : ℕ) : ZMod (p ^ 5)) := by rw [habs_z]
  have hcast_lhs : (((-1 : ℤ) ^ k * ((p.choose k / p : ℕ) : ℤ) : ℤ) : ZMod (p ^ 5)) =
      (-1 : ZMod (p ^ 5)) ^ k * ((p.choose k / p : ℕ) : ZMod (p ^ 5)) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [hcast_lhs, hdiv_z, choose_pred_prime_zmod hp (by omega : k - 1 < p)]
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub]
  have hsign : (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ (k - 1) = -1 := by
    have hk1' : (-1 : ZMod (p ^ 5)) ^ k = (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1) := by
      have h : k = (k - 1) + 1 := by omega
      calc (-1 : ZMod (p ^ 5)) ^ k = (-1 : ZMod (p ^ 5)) ^ ((k - 1) + 1) := congrArg _ h
        _ = (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1) := pow_succ _ _
    rw [hk1']
    have hsq : (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (k - 1) = 1 := by
      rw [← mul_pow]; simp
    linear_combination -hsq
  calc (-1 : ZMod (p ^ 5)) ^ k *
        (inv5 p k * ((-1 : ZMod (p ^ 5)) ^ (k - 1) *
          ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j)))
      = ((-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ (k - 1)) * inv5 p k *
        ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by ring
    _ = -(inv5 p k) * ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) := by
        rw [hsign]; ring

lemma gPoly_coeff_zero (p : ℕ) : (gPoly p).coeff 0 = 0 := by
  unfold gPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma gPoly_coeff_mod_p2 {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 5)) ^ 2 ∣
      ((((gPoly p).coeff k : ℤ) : ZMod (p ^ 5)) -
        (-inv5 p k + (p : ZMod (p ^ 5)) * Hpref p 1 k * inv5 p k)) := by
  rw [gPoly_coeff_eq_zmod hp hk1 hkp]
  have hprod := prod_one_add_mul_mod_cube (inv5 p) (-(p : ZMod (p ^ 5))) k
  have heq : ∏ j ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p j) =
      ∏ j ∈ Ico 1 k, (1 + (-(p : ZMod (p ^ 5))) * inv5 p j) :=
    Finset.prod_congr rfl (fun _ _ => by ring)
  rw [heq]
  rcases hprod with ⟨q, hq⟩
  refine ⟨-(inv5 p k) * (e2 (inv5 p) k - (p : ZMod (p ^ 5)) * q), ?_⟩
  have he1 : e1 (inv5 p) k = Hpref p 1 k := e1_eq_hPow_one (inv5 p) k
  rw [he1] at hq
  linear_combination -(inv5 p k) * hq

lemma gPoly_coeff_mod_p {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ ((((gPoly p).coeff k : ℤ) : ZMod (p ^ 5)) - (-inv5 p k)) := by
  rcases gPoly_coeff_mod_p2 hp hk1 hkp with ⟨q, hq⟩
  refine ⟨Hpref p 1 k * inv5 p k + (p : ZMod (p ^ 5)) * q, ?_⟩
  linear_combination hq

/-- Partial-fraction sum: `∑ i ∈ Ico 1 m, inv5 p i * inv5 p (m - i) = 2 * Hpref p 1 m * inv5 p m`. -/
lemma sum_inv_mul_sub_eq {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) :
    ∑ i ∈ Ico 1 m, inv5 p i * inv5 p (m - i) = 2 * Hpref p 1 m * inv5 p m := by
  have hterm : ∀ i ∈ Ico 1 m,
      inv5 p i * inv5 p (m - i) = (inv5 p i + inv5 p (m - i)) * inv5 p m := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have him : i < m := (Finset.mem_Ico.mp hi).2
    have hmi1 : 1 ≤ m - i := by omega
    have hu : IsUnit ((i : ZMod (p ^ 5)) * ((m - i : ℕ) : ZMod (p ^ 5)) * (m : ZMod (p ^ 5))) :=
      ((isUnit_natCast_zmod_pow hp hi1 (lt_trans him hmp)).mul
        (isUnit_natCast_zmod_pow hp hmi1 (by omega))).mul
        (isUnit_natCast_zmod_pow hp hm1 hmp)
    apply hu.mul_left_cancel
    have hi_c := mul_inv5 hp hi1 (lt_trans him hmp)
    have hmi_c := mul_inv5 hp hmi1 (by omega)
    have hm_c := mul_inv5 hp hm1 hmp
    have hadd : (i : ZMod (p ^ 5)) + ((m - i : ℕ) : ZMod (p ^ 5)) = (m : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt him)]
    calc (i : ZMod (p ^ 5)) * ((m - i : ℕ) : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) *
          (inv5 p i * inv5 p (m - i))
        = ((i : ZMod (p ^ 5)) * inv5 p i) * (((m - i : ℕ) : ZMod (p ^ 5)) * inv5 p (m - i)) *
          (m : ZMod (p ^ 5)) := by ring
      _ = (m : ZMod (p ^ 5)) := by rw [hi_c, hmi_c]; ring
      _ = ((m - i : ℕ) : ZMod (p ^ 5)) + (i : ZMod (p ^ 5)) := by rw [← hadd]; ring
      _ = ((m - i : ℕ) : ZMod (p ^ 5)) * ((i : ZMod (p ^ 5)) * inv5 p i) *
            ((m : ZMod (p ^ 5)) * inv5 p m) +
          (i : ZMod (p ^ 5)) * (((m - i : ℕ) : ZMod (p ^ 5)) * inv5 p (m - i)) *
            ((m : ZMod (p ^ 5)) * inv5 p m) := by rw [hi_c, hmi_c, hm_c]; ring
      _ = (i : ZMod (p ^ 5)) * ((m - i : ℕ) : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) *
          ((inv5 p i + inv5 p (m - i)) * inv5 p m) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_add_distrib]
  have href : ∑ i ∈ Ico 1 m, inv5 p (m - i) = ∑ i ∈ Ico 1 m, inv5 p i :=
    sum_Ico_reflect m (inv5 p)
  rw [href]
  unfold Hpref hPow
  simp only [pow_one]
  ring

/-- Reflection of prefix harmonic sum modulo $p$:
$p \mid \bigl(H_{p - m - 1}^{(1)} - (H_{m - 1}^{(1)} + m^{-1})\bigr)$ in `ZMod (p ^ 5)`. -/
lemma Hpref_reflect_mod_p {p m : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hm1 : 1 ≤ m) (hmp : m < p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ (Hpref p 1 (p - m) - (Hpref p 1 m + inv5 p m)) := by
  have hsplit : Hsum p 1 = Hpref p 1 (p - m) + ∑ j ∈ Ico (p - m) p, inv5 p j := by
    unfold Hsum Hpref hPow
    simp only [pow_one]
    exact (Finset.sum_Ico_consecutive (inv5 p) (by omega : 1 ≤ p - m) (by omega : p - m ≤ p)).symm
  have htail_bij : ∑ j ∈ Ico (p - m) p, inv5 p j = ∑ u ∈ Ico 1 (m + 1), inv5 p (p - u) := by
    refine Finset.sum_nbij' (fun j => p - j) (fun u => p - u) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; omega
    · intro u hu; rw [Finset.mem_Ico] at hu; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
  have htail_dvd : (p : ZMod (p ^ 5)) ^ 1 ∣
      ((∑ u ∈ Ico 1 (m + 1), inv5 p (p - u)) + (Hpref p 1 m + inv5 p m)) := by
    have hsum_eq : Hpref p 1 m + inv5 p m = ∑ u ∈ Ico 1 (m + 1), inv5 p u := by
      unfold Hpref hPow
      simp only [pow_one]
      rw [Finset.sum_Ico_succ_top hm1]
    rw [hsum_eq, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum (fun u hu => ?_)
    have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
    have hup : u < p := by have := (Finset.mem_Ico.mp hu).2; omega
    exact pow_dvd_inv5_reflect_add hp hu1 hup
  have hH1 : (p : ZMod (p ^ 5)) ^ 1 ∣ Hsum p 1 := pow_dvd_H1_one hp hp7
  have hdiff : Hpref p 1 (p - m) - (Hpref p 1 m + inv5 p m) =
      Hsum p 1 - ((∑ u ∈ Ico 1 (m + 1), inv5 p (p - u)) + (Hpref p 1 m + inv5 p m)) := by
    rw [hsplit, htail_bij]; ring
  rw [hdiff]
  exact dvd_sub hH1 htail_dvd

/-- Coefficient of `x^m` in `(gPoly p)^2` for `1 ≤ m`. -/
lemma gPoly_sq_coeff_eq {p m : ℕ} (hm1 : 1 ≤ m) :
    ((gPoly p) ^ 2).coeff m = ∑ i ∈ Ico 1 m, (gPoly p).coeff i * (gPoly p).coeff (m - i) := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (gPoly p).coeff i * (gPoly p).coeff j) m]
  rw [Finset.sum_range_succ, Nat.sub_self, gPoly_coeff_zero, mul_zero, add_zero]
  have hrange : range m = insert 0 (Ico 1 m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), gPoly_coeff_zero, zero_mul, zero_add]

lemma gPoly_sq_coeff_mod_p {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣
      (((((gPoly p) ^ 2).coeff m : ℤ) : ZMod (p ^ 5)) - 2 * Hpref p 1 m * inv5 p m) := by
  rw [gPoly_sq_coeff_eq hm1, ← sum_inv_mul_sub_eq hp hm1 hmp]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun i hi => ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have him : i < m := (Finset.mem_Ico.mp hi).2
  rcases gPoly_coeff_mod_p hp hi1 (lt_trans him hmp) with ⟨q1, hq1⟩
  rcases gPoly_coeff_mod_p hp (by omega : 1 ≤ m - i) (by omega : m - i < p) with ⟨q2, hq2⟩
  refine ⟨q1 * (((gPoly p).coeff (m - i) : ℤ) : ZMod (p ^ 5)) - inv5 p i * q2, ?_⟩
  linear_combination (((gPoly p).coeff (m - i) : ℤ) : ZMod (p ^ 5)) * hq1 - inv5 p i * hq2

/-- Lemma 4(1a): For prime $p \ge 7$, $p \mid \sum_{m=1}^{p-1} (H_{m-1}^{(1)})^2 / m^2$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_sum_h1_sq_div_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ ∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hfd4_z : ((p : ℤ) ^ 4 * ((gPoly p) ^ 4).coeff p : ℤ) ≡ 0 [ZMOD ((p ^ 5 : ℕ) : ℤ)] := by
    rw [Int.ModEq, Int.zero_emod, ← Int.dvd_iff_emod_eq_zero]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [coeff_p_mul_gPoly_pow4 hp hp_odd]
    simpa using fd4_choose_mod_p5 hp hp7
  have hfd4_dvd_int : ((p : ℤ) ^ 5) ∣ (p : ℤ) ^ 4 * ((gPoly p) ^ 4).coeff p := by
    have := (Int.modEq_zero_iff_dvd).mp hfd4_z
    simpa [Nat.cast_pow] using this
  have hg4_dvd_int : (p : ℤ) ∣ ((gPoly p) ^ 4).coeff p := by
    rcases hfd4_dvd_int with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hp4_ne : (p : ℤ) ^ 4 ≠ 0 := by positivity
    apply mul_left_cancel₀ hp4_ne
    calc (p : ℤ) ^ 4 * ((gPoly p) ^ 4).coeff p = (p : ℤ) ^ 5 * q := hq
      _ = (p : ℤ) ^ 4 * ((p : ℤ) * q) := by ring
  have hg4_dvd : (p : ZMod (p ^ 5)) ^ 1 ∣ ((((gPoly p) ^ 4).coeff p : ℤ) : ZMod (p ^ 5)) := by
    rcases hg4_dvd_int with ⟨q, hq⟩
    exact ⟨(q : ZMod (p ^ 5)), by rw [hq]; push_cast; ring⟩
  have hg4_eq : ((gPoly p) ^ 4).coeff p =
      ∑ m ∈ Ico 1 p, ((gPoly p) ^ 2).coeff m * ((gPoly p) ^ 2).coeff (p - m) := by
    have h42 : (gPoly p) ^ 4 = (gPoly p) ^ 2 * (gPoly p) ^ 2 := by ring
    rw [h42, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((gPoly p) ^ 2).coeff i * ((gPoly p) ^ 2).coeff j) p]
    have hg2_0 : ((gPoly p) ^ 2).coeff 0 = 0 := by
      rw [sq, Polynomial.mul_coeff_zero, gPoly_coeff_zero, mul_zero]
    rw [Finset.sum_range_succ, Nat.sub_self, hg2_0, mul_zero, add_zero]
    have hrange : range p = insert 0 (Ico 1 p) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), hg2_0, zero_mul, zero_add]
  have hterm_mod : ∀ m ∈ Ico 1 p,
      (p : ZMod (p ^ 5)) ^ 1 ∣
        (((((gPoly p) ^ 2).coeff m : ℤ) : ZMod (p ^ 5)) *
          ((((gPoly p) ^ 2).coeff (p - m) : ℤ) : ZMod (p ^ 5)) -
          ((-4) * (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2 - 4 * Hpref p 1 m * (inv5 p m) ^ 3)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmp : m < p := (Finset.mem_Ico.mp hm).2
    rcases gPoly_sq_coeff_mod_p hp hm1 hmp with ⟨q1, hq1⟩
    rcases gPoly_sq_coeff_mod_p hp (by omega : 1 ≤ p - m) (by omega : p - m < p) with ⟨q2, hq2⟩
    rcases Hpref_reflect_mod_p hp hp7 hm1 hmp with ⟨q3, hq3⟩
    rcases pow_dvd_inv5_reflect_add hp hm1 hmp with ⟨q4, hq4⟩
    refine ⟨q1 * ((((gPoly p) ^ 2).coeff (p - m) : ℤ) : ZMod (p ^ 5)) +
        2 * Hpref p 1 m * inv5 p m * q2 +
        4 * Hpref p 1 m * inv5 p m * inv5 p (p - m) * q3 +
        4 * Hpref p 1 m * inv5 p m * (Hpref p 1 m + inv5 p m) * q4, ?_⟩
    linear_combination
      ((((gPoly p) ^ 2).coeff (p - m) : ℤ) : ZMod (p ^ 5)) * hq1 +
      (2 * Hpref p 1 m * inv5 p m) * hq2 +
      (4 * Hpref p 1 m * inv5 p m * inv5 p (p - m)) * hq3 +
      (4 * Hpref p 1 m * inv5 p m * (Hpref p 1 m + inv5 p m)) * hq4
  have hsum_mod := Finset.dvd_sum hterm_mod
  rw [Finset.sum_sub_distrib] at hsum_mod
  have hlhs_cast : (∑ m ∈ Ico 1 p, ((((gPoly p) ^ 2).coeff m : ℤ) : ZMod (p ^ 5)) *
      ((((gPoly p) ^ 2).coeff (p - m) : ℤ) : ZMod (p ^ 5))) =
      ((((gPoly p) ^ 4).coeff p : ℤ) : ZMod (p ^ 5)) := by
    rw [hg4_eq]; push_cast; rfl
  rw [hlhs_cast] at hsum_mod
  have hrhs_eq : ∑ m ∈ Ico 1 p,
      ((-4 : ZMod (p ^ 5)) * (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2 -
        4 * Hpref p 1 m * (inv5 p m) ^ 3) =
      (-4) * (∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2) - 4 * S31 p := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    rfl
  rw [hrhs_eq] at hsum_mod
  have hneg4 : (p : ZMod (p ^ 5)) ^ 1 ∣
      ((-4) * (∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2) - 4 * S31 p) := by
    simpa [sub_sub_cancel] using dvd_sub hg4_dvd hsum_mod
  have h4S31 : (p : ZMod (p ^ 5)) ^ 1 ∣ (4 * S31 p) := dvd_mul_of_dvd_right (pow_dvd_S31 hp hp7) 4
  have h4sum : (p : ZMod (p ^ 5)) ^ 1 ∣
      ((-4 : ZMod (p ^ 5)) * (∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2)) := by
    simpa [sub_add_cancel] using dvd_add hneg4 h4S31
  have hneg4u : IsUnit (-4 : ZMod (p ^ 5)) := by
    have h4u : IsUnit (4 : ZMod (p ^ 5)) := by
      simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 4) (by omega : 4 < p)
    exact h4u.neg
  exact pow_dvd_of_mul_unit_dvd hneg4u h4sum

/-- Lemma 4(1b): For prime $p \ge 7$, $p \mid \sum_{m=1}^{p-1} e_2(m-1) / m^2$ in `ZMod (p ^ 5)`. -/
theorem pow_dvd_sum_e2_div_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 1 ∣ ∑ m ∈ Ico 1 p, E2pref p m * (inv5 p m) ^ 2 := by
  have h2sum : 2 * ∑ m ∈ Ico 1 p, E2pref p m * (inv5 p m) ^ 2 =
      (∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2) - S22 p := by
    rw [Finset.mul_sum]
    unfold S22
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hnewt := newton_e2 (inv5 p) m
    rw [e1_eq_hPow_one] at hnewt
    unfold E2pref Hpref
    linear_combination (inv5 p m) ^ 2 * hnewt
  have hdvd : (p : ZMod (p ^ 5)) ^ 1 ∣ (2 * ∑ m ∈ Ico 1 p, E2pref p m * (inv5 p m) ^ 2) := by
    rw [h2sum]
    exact dvd_sub (pow_dvd_sum_h1_sq_div_sq hp hp7) (pow_dvd_S22 hp hp7)
  have h2u : IsUnit (2 : ZMod (p ^ 5)) := by
    simpa using isUnit_natCast_zmod_pow (m := 5) hp (by omega : 1 ≤ 2) (by omega : 2 < p)
  exact pow_dvd_of_mul_unit_dvd h2u hdvd

/-- Lemma 4(2): For prime $p \ge 7$, $2 p^3 S_{2,1} = 3 W$ in `ZMod (p ^ 5)`. -/
theorem two_mul_p3_S21_eq_three_W {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * (p : ZMod (p ^ 5)) ^ 3 * S21 p = 3 * Wparam p := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hg3_lhs : (p : ZMod (p ^ 5)) ^ 3 * ((((gPoly p) ^ 3).coeff p : ℤ) : ZMod (p ^ 5)) =
      3 * Wparam p := by
    have hcast := coeff_p_mul_gPoly_pow3 hp hp_odd
    have hz := congrArg (Int.cast (R := ZMod (p ^ 5))) hcast
    push_cast at hz
    rw [hz]
    exact fd3_choose_mod_p5 hp hp7
  have hg3_eq : ((gPoly p) ^ 3).coeff p =
      ∑ m ∈ Ico 1 p, ((gPoly p) ^ 2).coeff m * (gPoly p).coeff (p - m) := by
    have h3 : (gPoly p) ^ 3 = (gPoly p) ^ 2 * gPoly p := by ring
    rw [h3, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((gPoly p) ^ 2).coeff i * (gPoly p).coeff j) p]
    have hg2_0 : ((gPoly p) ^ 2).coeff 0 = 0 := by
      rw [sq, Polynomial.mul_coeff_zero, gPoly_coeff_zero, mul_zero]
    rw [Finset.sum_range_succ, Nat.sub_self, gPoly_coeff_zero, mul_zero, add_zero]
    have hrange : range p = insert 0 (Ico 1 p) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), hg2_0, zero_mul, zero_add]
  set f : ℕ → ZMod (p ^ 5) := fun k => -inv5 p k
  set d : ℕ → ZMod (p ^ 5) := fun k => Hpref p 1 k * inv5 p k
  set f2 : ℕ → ZMod (p ^ 5) := fun m => ∑ i ∈ Ico 1 m, f i * f (m - i)
  have hf2_eq : ∀ m ∈ Ico 1 p, f2 m = 2 * Hpref p 1 m * inv5 p m := by
    intro m hm
    simp only [f2, f, neg_mul_neg]
    exact sum_inv_mul_sub_eq hp (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
  have hg2_mod_p2 : ∀ m ∈ Ico 1 p,
      (p : ZMod (p ^ 5)) ^ 2 ∣
        (((((gPoly p) ^ 2).coeff m : ℤ) : ZMod (p ^ 5)) -
          (f2 m + 2 * (p : ZMod (p ^ 5)) * ∑ i ∈ Ico 1 m, f i * d (m - i))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmp : m < p := (Finset.mem_Ico.mp hm).2
    rw [gPoly_sq_coeff_eq hm1]
    push_cast
    have hsymm : ∑ i ∈ Ico 1 m, d i * f (m - i) = ∑ i ∈ Ico 1 m, f i * d (m - i) := by
      have href := sum_Ico_reflect m (fun i => d i * f (m - i))
      rw [← href]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have him : i < m := (Finset.mem_Ico.mp hi).2
      rw [show m - (m - i) = i by omega, mul_comm]
    have htarget : f2 m + 2 * (p : ZMod (p ^ 5)) * ∑ i ∈ Ico 1 m, f i * d (m - i) =
        ∑ i ∈ Ico 1 m, (f i * f (m - i) + (p : ZMod (p ^ 5)) * (f i * d (m - i) + d i * f (m - i))) := by
      simp only [f2, Finset.sum_add_distrib, ← Finset.mul_sum, hsymm]
      ring
    rw [htarget, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i hi => ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have him : i < m := (Finset.mem_Ico.mp hi).2
    rcases gPoly_coeff_mod_p2 hp hi1 (lt_trans him hmp) with ⟨q1, hq1⟩
    rcases gPoly_coeff_mod_p2 hp (by omega : 1 ≤ m - i) (by omega : m - i < p) with ⟨q2, hq2⟩
    refine ⟨q1 * ((((gPoly p).coeff (m - i) : ℤ) : ZMod (p ^ 5))) +
        (f i + (p : ZMod (p ^ 5)) * d i) * q2 + d i * d (m - i), ?_⟩
    simp only [f, d] at hq1 hq2 ⊢
    linear_combination
      ((((gPoly p).coeff (m - i) : ℤ) : ZMod (p ^ 5))) * hq1 +
      (-inv5 p i + (p : ZMod (p ^ 5)) * (Hpref p 1 i * inv5 p i)) * hq2
  have htriple_symm :
      ∑ m ∈ Ico 1 p, (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m) =
        ∑ m ∈ Ico 1 p, f2 m * d (p - m) := by
    set T3 := (Ico 1 p ×ˢ Ico 1 p).filter (fun x : ℕ × ℕ => x.1 + x.2 < p)
    have hL : ∑ m ∈ Ico 1 p, (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m) =
        ∑ x ∈ T3, f x.1 * d x.2 * f (p - x.1 - x.2) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun s => (s.2, s.1 - s.2))
        (fun x => ⟨x.1 + x.2, x.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨m, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        omega
      · rintro ⟨i, j⟩ hx
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
        simp only [Finset.mem_sigma, Finset.mem_Ico]
        omega
      · rintro ⟨m, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
        refine Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · rintro ⟨i, j⟩ hx
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
        exact Prod.ext rfl (by dsimp; omega)
      · rintro ⟨m, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
        dsimp
        congr 2
        omega
    have hR : ∑ m ∈ Ico 1 p, f2 m * d (p - m) =
        ∑ x ∈ T3, f x.1 * f x.2 * d (p - x.1 - x.2) := by
      simp only [f2]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun s => (s.2, s.1 - s.2))
        (fun x => ⟨x.1 + x.2, x.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨m, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        omega
      · rintro ⟨i, j⟩ hx
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
        simp only [Finset.mem_sigma, Finset.mem_Ico]
        omega
      · rintro ⟨m, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
        refine Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · rintro ⟨i, j⟩ hx
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
        exact Prod.ext rfl (by dsimp; omega)
      · rintro ⟨m, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
        dsimp
        congr 2
        omega
    rw [hL, hR]
    refine Finset.sum_nbij'
      (fun x => (x.1, p - x.1 - x.2))
      (fun x => (x.1, p - x.1 - x.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
      exact Prod.ext rfl (by dsimp; omega)
    · intro x hx
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
      exact Prod.ext rfl (by dsimp; omega)
    · intro x hx
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
      dsimp
      rw [show p - x.1 - (p - x.1 - x.2) = x.2 by omega]
      ring
  have hg3_mod_p2 :
      (p : ZMod (p ^ 5)) ^ 2 ∣
        (((((gPoly p) ^ 3).coeff p : ℤ) : ZMod (p ^ 5)) -
          ((∑ m ∈ Ico 1 p, f2 m * f (p - m)) +
            3 * (p : ZMod (p ^ 5)) * (∑ m ∈ Ico 1 p, f2 m * d (p - m)))) := by
    rw [hg3_eq]
    push_cast
    have hrewrite :
        (∑ m ∈ Ico 1 p, f2 m * f (p - m)) +
          3 * (p : ZMod (p ^ 5)) * (∑ m ∈ Ico 1 p, f2 m * d (p - m)) =
        ∑ m ∈ Ico 1 p, (f2 m * f (p - m) +
          (p : ZMod (p ^ 5)) * (f2 m * d (p - m) +
            2 * (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m))) := by
      have h1 :
          ∑ m ∈ Ico 1 p, (f2 m * f (p - m) +
            (p : ZMod (p ^ 5)) * (f2 m * d (p - m) +
              2 * (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m))) =
          (∑ m ∈ Ico 1 p, f2 m * f (p - m)) +
          (p : ZMod (p ^ 5)) * (∑ m ∈ Ico 1 p, f2 m * d (p - m)) +
          2 * (p : ZMod (p ^ 5)) * (∑ m ∈ Ico 1 p, (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        have ha : ∑ m ∈ Ico 1 p, (p : ZMod (p ^ 5)) * (f2 m * d (p - m)) =
            (p : ZMod (p ^ 5)) * ∑ m ∈ Ico 1 p, f2 m * d (p - m) := (Finset.mul_sum _ _ _).symm
        have hb : ∑ m ∈ Ico 1 p, (p : ZMod (p ^ 5)) * (2 * (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m)) =
            2 * (p : ZMod (p ^ 5)) * ∑ m ∈ Ico 1 p, (∑ i ∈ Ico 1 m, f i * d (m - i)) * f (p - m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [ha, hb]; ring
      rw [h1, htriple_symm]
      ring
    rw [hrewrite, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmp : m < p := (Finset.mem_Ico.mp hm).2
    rcases hg2_mod_p2 m hm with ⟨q1, hq1⟩
    rcases gPoly_coeff_mod_p2 hp (by omega : 1 ≤ p - m) (by omega : p - m < p) with ⟨q2, hq2⟩
    refine ⟨q1 * ((((gPoly p).coeff (p - m) : ℤ) : ZMod (p ^ 5))) +
        (f2 m + 2 * (p : ZMod (p ^ 5)) * ∑ i ∈ Ico 1 m, f i * d (m - i)) * q2 +
        2 * (∑ i ∈ Ico 1 m, f i * d (m - i)) * d (p - m), ?_⟩
    simp only [f, d] at hq2 ⊢
    linear_combination
      ((((gPoly p).coeff (p - m) : ℤ) : ZMod (p ^ 5))) * hq1 +
      (f2 m + 2 * (p : ZMod (p ^ 5)) * ∑ i ∈ Ico 1 m, f i * d (m - i)) * hq2
  have hf2d_dvd_p : (p : ZMod (p ^ 5)) ^ 1 ∣ ∑ m ∈ Ico 1 p, f2 m * d (p - m) := by
    have hterm_d : ∀ m ∈ Ico 1 p,
        (p : ZMod (p ^ 5)) ^ 1 ∣
          (f2 m * d (p - m) -
            ((-2) * (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2 - 2 * Hpref p 1 m * (inv5 p m) ^ 3)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmp : m < p := (Finset.mem_Ico.mp hm).2
      rw [hf2_eq m hm]
      simp only [d]
      rcases Hpref_reflect_mod_p hp hp7 hm1 hmp with ⟨q3, hq3⟩
      rcases pow_dvd_inv5_reflect_add hp hm1 hmp with ⟨q4, hq4⟩
      refine ⟨2 * Hpref p 1 m * inv5 p m * inv5 p (p - m) * q3 +
          2 * Hpref p 1 m * inv5 p m * (Hpref p 1 m + inv5 p m) * q4, ?_⟩
      linear_combination
        (2 * Hpref p 1 m * inv5 p m * inv5 p (p - m)) * hq3 +
        (2 * Hpref p 1 m * inv5 p m * (Hpref p 1 m + inv5 p m)) * hq4
    have hsum_d := Finset.dvd_sum hterm_d
    rw [Finset.sum_sub_distrib] at hsum_d
    have hrhs_d : ∑ m ∈ Ico 1 p,
        ((-2 : ZMod (p ^ 5)) * (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2 -
          2 * Hpref p 1 m * (inv5 p m) ^ 3) =
        (-2) * (∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2) - 2 * S31 p := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
      rfl
    rw [hrhs_d] at hsum_d
    have hrhs_dvd : (p : ZMod (p ^ 5)) ^ 1 ∣
        ((-2) * (∑ m ∈ Ico 1 p, (Hpref p 1 m) ^ 2 * (inv5 p m) ^ 2) - 2 * S31 p) :=
      dvd_sub (dvd_mul_of_dvd_right (pow_dvd_sum_h1_sq_div_sq hp hp7) (-2))
        (dvd_mul_of_dvd_right (pow_dvd_S31 hp hp7) 2)
    simpa [sub_add_cancel] using dvd_add hsum_d hrhs_dvd
  have hf3_mod_p2 : (p : ZMod (p ^ 5)) ^ 2 ∣ ((∑ m ∈ Ico 1 p, f2 m * f (p - m)) - 2 * S21 p) := by
    have hterm_f : ∀ m ∈ Ico 1 p,
        (p : ZMod (p ^ 5)) ^ 2 ∣
          (f2 m * f (p - m) - (2 * Hpref p 1 m * (inv5 p m) ^ 2 +
            2 * (p : ZMod (p ^ 5)) * Hpref p 1 m * (inv5 p m) ^ 3)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmp : m < p := (Finset.mem_Ico.mp hm).2
      have hpm1 : 1 ≤ p - m := by omega
      have hpmp : p - m < p := by omega
      rw [hf2_eq m hm]
      simp only [f]
      have hinv2 : (p : ZMod (p ^ 5)) ^ 2 ∣
          (-inv5 p (p - m) - (inv5 p m + (p : ZMod (p ^ 5)) * (inv5 p m) ^ 2)) := by
        have hunit : IsUnit ((m : ZMod (p ^ 5)) ^ 2 * ((p - m : ℕ) : ZMod (p ^ 5))) :=
          ((isUnit_natCast_zmod_pow hp hm1 hmp).pow 2).mul (isUnit_natCast_zmod_pow hp hpm1 hpmp)
        apply pow_dvd_of_mul_unit_dvd hunit
        have hm_c := mul_inv5 hp hm1 hmp
        have hpm_c := mul_inv5 hp hpm1 hpmp
        have hm2_c : (m : ZMod (p ^ 5)) ^ 2 * (inv5 p m) ^ 2 = 1 := by
          rw [← mul_pow, hm_c, one_pow]
        have hm1_c : (m : ZMod (p ^ 5)) ^ 2 * inv5 p m = (m : ZMod (p ^ 5)) := by
          calc (m : ZMod (p ^ 5)) ^ 2 * inv5 p m
              = (m : ZMod (p ^ 5)) * ((m : ZMod (p ^ 5)) * inv5 p m) := by ring
            _ = (m : ZMod (p ^ 5)) := by rw [hm_c, mul_one]
        have hcast : ((p - m : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (m : ZMod (p ^ 5)) :=
          Nat.cast_sub (le_of_lt hmp)
        refine ⟨-1, ?_⟩
        calc (m : ZMod (p ^ 5)) ^ 2 * ((p - m : ℕ) : ZMod (p ^ 5)) *
              (-inv5 p (p - m) - (inv5 p m + (p : ZMod (p ^ 5)) * (inv5 p m) ^ 2))
            = -(m : ZMod (p ^ 5)) ^ 2 * (((p - m : ℕ) : ZMod (p ^ 5)) * inv5 p (p - m)) -
              ((p - m : ℕ) : ZMod (p ^ 5)) * ((m : ZMod (p ^ 5)) ^ 2 * inv5 p m) -
              (p : ZMod (p ^ 5)) * ((p - m : ℕ) : ZMod (p ^ 5)) *
                ((m : ZMod (p ^ 5)) ^ 2 * (inv5 p m) ^ 2) := by ring
          _ = -(m : ZMod (p ^ 5)) ^ 2 - ((p - m : ℕ) : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) -
              (p : ZMod (p ^ 5)) * ((p - m : ℕ) : ZMod (p ^ 5)) := by rw [hpm_c, hm1_c, hm2_c]; ring
          _ = (p : ZMod (p ^ 5)) ^ 2 * (-1) := by rw [hcast]; ring
      rcases hinv2 with ⟨q, hq⟩
      refine ⟨2 * Hpref p 1 m * inv5 p m * q, ?_⟩
      linear_combination (2 * Hpref p 1 m * inv5 p m) * hq
    have hsum_f := Finset.dvd_sum hterm_f
    rw [Finset.sum_sub_distrib] at hsum_f
    have hrhs_f : ∑ m ∈ Ico 1 p,
        (2 * Hpref p 1 m * (inv5 p m) ^ 2 +
          2 * (p : ZMod (p ^ 5)) * Hpref p 1 m * (inv5 p m) ^ 3) =
        2 * S21 p + 2 * (p : ZMod (p ^ 5)) * S31 p := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      rfl
    rw [hrhs_f] at hsum_f
    have h2pS31 : (p : ZMod (p ^ 5)) ^ 2 ∣ (2 * (p : ZMod (p ^ 5)) * S31 p) := by
      rcases pow_dvd_S31 hp hp7 with ⟨q, hq⟩
      exact ⟨2 * q, by rw [hq]; ring⟩
    simpa [sub_add_eq_sub_sub, sub_add_cancel] using dvd_add hsum_f h2pS31
  have hcomb_p2 :
      (p : ZMod (p ^ 5)) ^ 2 ∣ ((((gPoly p) ^ 3).coeff p : ℤ) : ZMod (p ^ 5)) - 2 * S21 p := by
    have h3pf2d : (p : ZMod (p ^ 5)) ^ 2 ∣
        (3 * (p : ZMod (p ^ 5)) * ∑ m ∈ Ico 1 p, f2 m * d (p - m)) := by
      rcases hf2d_dvd_p with ⟨q, hq⟩
      exact ⟨3 * q, by rw [hq]; ring⟩
    have h1 := dvd_add hg3_mod_p2 h3pf2d
    have h2 := dvd_add h1 hf3_mod_p2
    have heq :
        ((((gPoly p) ^ 3).coeff p : ℤ) : ZMod (p ^ 5)) -
          ((∑ m ∈ Ico 1 p, f2 m * f (p - m)) +
            3 * (p : ZMod (p ^ 5)) * ∑ m ∈ Ico 1 p, f2 m * d (p - m)) +
          3 * (p : ZMod (p ^ 5)) * ∑ m ∈ Ico 1 p, f2 m * d (p - m) +
          ((∑ m ∈ Ico 1 p, f2 m * f (p - m)) - 2 * S21 p) =
        ((((gPoly p) ^ 3).coeff p : ℤ) : ZMod (p ^ 5)) - 2 * S21 p := by ring
    rw [heq] at h2
    exact h2
  have hmul3 := mul_eq_of_pow_dvd_sub (a := 3) (b := 2) (by omega) hcomb_p2
  calc 2 * (p : ZMod (p ^ 5)) ^ 3 * S21 p
      = (p : ZMod (p ^ 5)) ^ 3 * (2 * S21 p) := by ring
    _ = (p : ZMod (p ^ 5)) ^ 3 * ((((gPoly p) ^ 3).coeff p : ℤ) : ZMod (p ^ 5)) := hmul3.symm
    _ = 3 * Wparam p := hg3_lhs

end PolyGMethod

end BalaAperyModP5
