import Mathlib

/-!
# Disproof of Sun's Conjecture 1.2 and Exponential Lower Bounds for `s_r(n)` and `t_2(n)`

Formalization of the main theorems from `arXiv:2606.18234` follow-up (`sun-2606-18234-zero-sum`):
- Exact definitions of `s_r(n)`, `t_r(n)`, and `w_r(n)` with unconditional Pigeonhole upper bounds
  ensuring threshold sets are nonempty.
- **Theorem 1** (`hypercube_avoider_exists`, `sr_lower_bound`):
  `s_r(n) ≥ 2 * (2 ^ r - 1) * (n - 1) + 1` for all `r ≥ 1, n ≥ 2`.
- **Corollary 1** (`s2_lower_bound`, `disproof_sun_conj12_s2`):
  `s_2(n) ≥ 6 * n - 5 > 4 * n + 1 > 4 * n - 3` for all `n ≥ 4`.
- **Corollary 2** (`hypercube_beats_2nr_plus_1`, `s3_3_ge_29`):
  `2 * (2 ^ r - 1) * (n - 1) + 1 > 2 * n * r + 1` for `r ≥ 3, n ≥ 3` and `r = 2, n ≥ 4`,
  and `s_3(3) ≥ 29`.
- **Theorem 2** (`unimodular_transfer_t2`, `disproof_sun_conj12_t2`, `disproof_sun_conj12_t2_prime`):
  `t_2(n) ≥ 6 * n - 5 > 4 * n + 1` for all `n ≥ 5` with `Nat.Coprime n 6` (and all primes `p ≥ 5`).
- **Proposition 3** (`affine_lift_iff_linear_system`):
  Exact equivalence between a lift `a_i = r_i + n * q_i` avoiding all bad `n`-sums and
  consistency of the affine linear system `∑_{i ∈ I} q_{i, d} ≡ -c_I^{(d)} (mod n)`.
- **Small certificate** (`w2_2_ge_5`): `w_2(2) ≥ 5` via `{(1,0), (-1,0), (0,1), (0,-1)}`.
-/

namespace SunZeroSum2D

open scoped BigOperators

/-! ### 1. Faithful Definitions -/

/-- A vector `v : Fin r → ℤ` is nonzero modulo `n`. -/
def IsNonzeroMod (n : ℕ) {r : ℕ} (v : Fin r → ℤ) : Prop :=
  ¬ (∀ j : Fin r, (n : ℤ) ∣ v j)

/-- Every coordinate of `v : Fin r → ℤ` is coprime to `n`. -/
def IsCoprimeVec (n : ℕ) {r : ℕ} (v : Fin r → ℤ) : Prop :=
  ∀ j : Fin r, IsCoprime (v j) (n : ℤ)

/-- A family `a : Fin k → Fin r → ℤ` has a bad `n`-sum: an `n`-element index subset `I`
whose sum is `0 (mod n)` but not `0 (mod n^2)`. -/
def HasBadNSum (n : ℕ) {k r : ℕ} (a : Fin k → Fin r → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.card = n ∧
    (∀ j : Fin r, (n : ℤ) ∣ ∑ i ∈ I, a i j) ∧
    ¬ (∀ j : Fin r, ((n : ℤ) ^ 2) ∣ ∑ i ∈ I, a i j)

/-- A sequence `a : Fin k → Fin r → ℤ` is a Sun `s_r(n)` avoider: every vector is
nonzero mod `n` and `a` has no bad `n`-sum. -/
def IsSunAvoider (n : ℕ) {k r : ℕ} (a : Fin k → Fin r → ℤ) : Prop :=
  (∀ i : Fin k, IsNonzeroMod n (a i)) ∧ ¬ HasBadNSum n a

/-- A sequence `a : Fin k → Fin r → ℤ` is a Sun `t_r(n)` coprime avoider: every coordinate
is coprime to `n` and `a` has no bad `n`-sum. -/
def IsCoprimeSunAvoider (n : ℕ) {k r : ℕ} (a : Fin k → Fin r → ℤ) : Prop :=
  (∀ i : Fin k, IsCoprimeVec n (a i)) ∧ ¬ HasBadNSum n a

/-- Length `k` forces a bad `n`-sum among sequences of vectors nonzero mod `n`. -/
def ForcesBadNSum (r n k : ℕ) : Prop :=
  ∀ a : Fin k → Fin r → ℤ, (∀ i : Fin k, IsNonzeroMod n (a i)) → HasBadNSum n a

/-- Length `k` forces a bad `n`-sum among sequences with all coordinates coprime to `n`. -/
def ForcesCoprimeBadNSum (r n k : ℕ) : Prop :=
  ∀ a : Fin k → Fin r → ℤ, (∀ i : Fin k, IsCoprimeVec n (a i)) → HasBadNSum n a

/-- Exact threshold `s_r(n)`: least `k` forcing a bad `n`-sum for vectors nonzero mod `n`. -/
noncomputable def sThreshold (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ForcesBadNSum r n k}

/-- Exact threshold `t_r(n)`: least `k` forcing a bad `n`-sum for coordinatewise-coprime vectors. -/
noncomputable def tThreshold (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ForcesCoprimeBadNSum r n k}

/-- A family `a : Fin k → Fin r → ℤ` has a bad nonempty sum (for `w_r(n)`):
a nonempty index subset `I` whose sum is `0 (mod n)` but not `0 (mod n^2)`. -/
def HasBadNonemptySum (n : ℕ) {k r : ℕ} (a : Fin k → Fin r → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧
    (∀ j : Fin r, (n : ℤ) ∣ ∑ i ∈ I, a i j) ∧
    ¬ (∀ j : Fin r, ((n : ℤ) ^ 2) ∣ ∑ i ∈ I, a i j)

/-- A sequence `a : Fin k → Fin r → ℤ` is a Sun `w_r(n)` weak avoider. -/
def IsSunWeakAvoider (n : ℕ) {k r : ℕ} (a : Fin k → Fin r → ℤ) : Prop :=
  (∀ i : Fin k, IsNonzeroMod n (a i)) ∧ ¬ HasBadNonemptySum n a

/-- Length `k` forces a bad nonempty sum among sequences of vectors nonzero mod `n`. -/
def ForcesBadNonemptySum (r n k : ℕ) : Prop :=
  ∀ a : Fin k → Fin r → ℤ, (∀ i : Fin k, IsNonzeroMod n (a i)) → HasBadNonemptySum n a

/-- Exact threshold `w_r(n)`: least `k` forcing a bad nonempty sum. -/
noncomputable def wThreshold (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ForcesBadNonemptySum r n k}

/-! ### 2. Pigeonhole Nonemptiness & Threshold Infrastructure -/

private lemma isNonzeroMod_of_isCoprimeVec {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {v : Fin r → ℤ} (hv : IsCoprimeVec n v) : IsNonzeroMod n v := by
  intro hdiv
  let j0 : Fin r := ⟨0, hr⟩
  have h1 : IsCoprime (v j0) (n : ℤ) := hv j0
  have h2 : (n : ℤ) ∣ v j0 := hdiv j0
  rcases h1 with ⟨u, w, huw⟩
  have hdvd1 : (n : ℤ) ∣ 1 := by
    rw [← huw]
    exact dvd_add (dvd_mul_of_dvd_right h2 u) (dvd_mul_left (n : ℤ) w)
  have hle := Int.le_of_dvd (by decide) hdvd1
  omega

/-- Unconditional Pigeonhole bound: `k = n * (n^2)^r` forces a bad `n`-sum via a repeated
residue class modulo `n^2`. -/
theorem pigeonhole_forcesBadNSum (r n : ℕ) (hn : 2 ≤ n) :
    ForcesBadNSum r n (n * (n ^ 2) ^ r) := by
  intro a ha
  let k := n * (n ^ 2) ^ r
  have hnpos : 0 < n := by omega
  have hnsq_pos : 0 < n ^ 2 := pow_pos hnpos 2
  have : NeZero (n ^ 2) := ⟨Nat.ne_of_gt hnsq_pos⟩
  let f : Fin k → (Fin r → ZMod (n ^ 2)) := fun i j => (a i j : ZMod (n ^ 2))
  have hcard_target : Fintype.card (Fin r → ZMod (n ^ 2)) = (n ^ 2) ^ r := by
    simp [ZMod.card]
  have hex : ∃ y : Fin r → ZMod (n ^ 2),
      n ≤ (Finset.univ.filter (fun i : Fin k => f i = y)).card := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod (n ^ 2))),
        (Finset.univ.filter (fun i : Fin k => f i = y)).card ≤
        ∑ _y ∈ (Finset.univ : Finset (Fin r → ZMod (n ^ 2))), (n - 1) := by
      refine Finset.sum_le_sum ?_
      intro y _
      exact Nat.lt_succ_iff.mp (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hno y)
    have hpart : (Finset.univ : Finset (Fin k)).card =
        ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod (n ^ 2))),
          (Finset.univ.filter (fun i : Fin k => f i = y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))
    rw [Finset.card_fin] at hpart
    rw [← hpart, Finset.sum_const, Finset.card_univ, hcard_target, smul_eq_mul] at hsum_le
    have hpos_pow : 0 < (n ^ 2) ^ r := pow_pos hnsq_pos r
    have hk_eq : k = (n ^ 2) ^ r * (n - 1) + (n ^ 2) ^ r := by
      calc
        k = n * (n ^ 2) ^ r := rfl
        _ = ((n - 1) + 1) * (n ^ 2) ^ r := by rw [Nat.sub_add_cancel (by omega)]
        _ = (n ^ 2) ^ r * (n - 1) + (n ^ 2) ^ r := by ring
    omega
  rcases hex with ⟨y, hy⟩
  rcases Finset.exists_subset_card_eq hy with ⟨I, hIsub, hIcard⟩
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  rcases hI_nonempty with ⟨i0, hi0⟩
  have heq_mod : ∀ i ∈ I, ∀ j : Fin r, (n : ℤ) ^ 2 ∣ (a i j - a i0 j) := by
    intro i hi j
    have hi_f : f i = y := (Finset.mem_filter.mp (hIsub hi)).2
    have hi0_f : f i0 = y := (Finset.mem_filter.mp (hIsub hi0)).2
    have hmod : (a i j : ZMod (n ^ 2)) = (a i0 j : ZMod (n ^ 2)) :=
      congrFun (hi_f.trans hi0_f.symm) j
    rw [← sub_eq_zero, ← Int.cast_sub] at hmod
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (a i j - a i0 j) (n ^ 2)).mp hmod
    simpa [Nat.cast_pow] using hdvd
  have hsum_mod_sq : ∀ j : Fin r, (n : ℤ) ^ 2 ∣ ((∑ i ∈ I, a i j) - (n : ℤ) * a i0 j) := by
    intro j
    have hdiff : (∑ i ∈ I, a i j) - (n : ℤ) * a i0 j = ∑ i ∈ I, (a i j - a i0 j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hIcard, nsmul_eq_mul]
    rw [hdiff]
    exact Finset.dvd_sum (fun i hi => heq_mod i hi j)
  refine ⟨I, hIcard, ?_, ?_⟩
  · intro j
    have hd1 : (n : ℤ) ∣ ((∑ i ∈ I, a i j) - (n : ℤ) * a i0 j) :=
      dvd_trans (dvd_pow_self (n : ℤ) (by decide : 2 ≠ 0)) (hsum_mod_sq j)
    have hd2 : (n : ℤ) ∣ (n : ℤ) * a i0 j := dvd_mul_right (n : ℤ) (a i0 j)
    have hadd := dvd_add hd1 hd2
    simpa [sub_add_cancel] using hadd
  · intro hall_sq
    have hi0_nz : IsNonzeroMod n (a i0) := ha i0
    apply hi0_nz
    intro j
    have hsq_j : (n : ℤ) ^ 2 ∣ ∑ i ∈ I, a i j := hall_sq j
    have hsq_mul : (n : ℤ) ^ 2 ∣ (n : ℤ) * a i0 j := by
      have hsub := dvd_sub hsq_j (hsum_mod_sq j)
      simpa [sub_sub_cancel] using hsub
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    rcases hsq_mul with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : (n : ℤ) * a i0 j = (n : ℤ) * ((n : ℤ) * m) := by
      calc
        (n : ℤ) * a i0 j = (n : ℤ) ^ 2 * m := hm
        _ = (n : ℤ) * ((n : ℤ) * m) := by ring
    exact mul_left_cancel₀ hn_ne hm'

theorem forcesBadNSum_nonempty (r n : ℕ) (hn : 2 ≤ n) :
    {k : ℕ | ForcesBadNSum r n k}.Nonempty :=
  ⟨n * (n ^ 2) ^ r, pigeonhole_forcesBadNSum r n hn⟩

theorem forcesCoprimeBadNSum_nonempty (r n : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    {k : ℕ | ForcesCoprimeBadNSum r n k}.Nonempty := by
  refine ⟨n * (n ^ 2) ^ r, ?_⟩
  intro a ha
  exact pigeonhole_forcesBadNSum r n hn a (fun i => isNonzeroMod_of_isCoprimeVec hr hn (ha i))

theorem forcesBadNonemptySum_nonempty (r n : ℕ) (hn : 2 ≤ n) :
    {k : ℕ | ForcesBadNonemptySum r n k}.Nonempty := by
  refine ⟨n * (n ^ 2) ^ r, ?_⟩
  intro a ha
  rcases pigeonhole_forcesBadNSum r n hn a ha with ⟨I, hIcard, h1, h2⟩
  exact ⟨I, Finset.card_pos.mp (by omega), h1, h2⟩

private lemma castLE_injective {m k : ℕ} (hm : m ≤ k) :
    Function.Injective (Fin.castLE hm) :=
  fun _ _ h => Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val h)

private lemma not_forcesBadNSum_of_avoider {r n k m : ℕ} (hm : m ≤ k)
    {a : Fin k → Fin r → ℤ} (ha : IsSunAvoider n a) : ¬ ForcesBadNSum r n m := by
  intro hforce
  let b : Fin m → Fin r → ℤ := fun i => a (Fin.castLE hm i)
  have hb_nz : ∀ i : Fin m, IsNonzeroMod n (b i) := fun i => ha.1 (Fin.castLE hm i)
  rcases hforce b hb_nz with ⟨I, hIcard, hdiv, hndiv⟩
  apply ha.2
  let I' : Finset (Fin k) := I.image (Fin.castLE hm)
  have hI'_card : I'.card = n := by
    rw [Finset.card_image_of_injective _ (castLE_injective hm), hIcard]
  have hsum_eq : ∀ j : Fin r, ∑ i ∈ I', a i j = ∑ i ∈ I, b i j := by
    intro j
    rw [Finset.sum_image (fun x _ y _ h => castLE_injective hm h)]
  refine ⟨I', hI'_card, ?_, ?_⟩
  · intro j
    rw [hsum_eq j]
    exact hdiv j
  · intro h
    apply hndiv
    intro j
    rw [← hsum_eq j]
    exact h j

theorem sThreshold_ge_of_avoider {r n k : ℕ} (hn : 2 ≤ n)
    {a : Fin k → Fin r → ℤ} (ha : IsSunAvoider n a) :
    k + 1 ≤ sThreshold r n := by
  apply le_csInf (forcesBadNSum_nonempty r n hn)
  intro m hm
  by_contra hlt
  have hle : m ≤ k := by omega
  exact not_forcesBadNSum_of_avoider hle ha hm

private lemma not_forcesCoprimeBadNSum_of_avoider {r n k m : ℕ} (hm : m ≤ k)
    {a : Fin k → Fin r → ℤ} (ha : IsCoprimeSunAvoider n a) :
    ¬ ForcesCoprimeBadNSum r n m := by
  intro hforce
  let b : Fin m → Fin r → ℤ := fun i => a (Fin.castLE hm i)
  have hb_cop : ∀ i : Fin m, IsCoprimeVec n (b i) := fun i => ha.1 (Fin.castLE hm i)
  rcases hforce b hb_cop with ⟨I, hIcard, hdiv, hndiv⟩
  apply ha.2
  let I' : Finset (Fin k) := I.image (Fin.castLE hm)
  have hI'_card : I'.card = n := by
    rw [Finset.card_image_of_injective _ (castLE_injective hm), hIcard]
  have hsum_eq : ∀ j : Fin r, ∑ i ∈ I', a i j = ∑ i ∈ I, b i j := by
    intro j
    rw [Finset.sum_image (fun x _ y _ h => castLE_injective hm h)]
  refine ⟨I', hI'_card, ?_, ?_⟩
  · intro j
    rw [hsum_eq j]
    exact hdiv j
  · intro h
    apply hndiv
    intro j
    rw [← hsum_eq j]
    exact h j

theorem tThreshold_ge_of_avoider {r n k : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {a : Fin k → Fin r → ℤ} (ha : IsCoprimeSunAvoider n a) :
    k + 1 ≤ tThreshold r n := by
  apply le_csInf (forcesCoprimeBadNSum_nonempty r n hr hn)
  intro m hm
  by_contra hlt
  have hle : m ≤ k := by omega
  exact not_forcesCoprimeBadNSum_of_avoider hle ha hm

private lemma not_forcesBadNonemptySum_of_avoider {r n k m : ℕ} (hm : m ≤ k)
    {a : Fin k → Fin r → ℤ} (ha : IsSunWeakAvoider n a) :
    ¬ ForcesBadNonemptySum r n m := by
  intro hforce
  let b : Fin m → Fin r → ℤ := fun i => a (Fin.castLE hm i)
  have hb_nz : ∀ i : Fin m, IsNonzeroMod n (b i) := fun i => ha.1 (Fin.castLE hm i)
  rcases hforce b hb_nz with ⟨I, hIne, hdiv, hndiv⟩
  apply ha.2
  let I' : Finset (Fin k) := I.image (Fin.castLE hm)
  have hsum_eq : ∀ j : Fin r, ∑ i ∈ I', a i j = ∑ i ∈ I, b i j := by
    intro j
    rw [Finset.sum_image (fun x _ y _ h => castLE_injective hm h)]
  refine ⟨I', hIne.image _, ?_, ?_⟩
  · intro j
    rw [hsum_eq j]
    exact hdiv j
  · intro h
    apply hndiv
    intro j
    rw [← hsum_eq j]
    exact h j

theorem wThreshold_ge_of_avoider {r n k : ℕ} (hn : 2 ≤ n)
    {a : Fin k → Fin r → ℤ} (ha : IsSunWeakAvoider n a) :
    k + 1 ≤ wThreshold r n := by
  apply le_csInf (forcesBadNonemptySum_nonempty r n hn)
  intro m hm
  by_contra hlt
  have hle : m ≤ k := by omega
  exact not_forcesBadNonemptySum_of_avoider hle ha hm

/-! ### 3. Theorem 1: Hypercube Sign-Consistency Lower Bound for `s_r(n)` -/

/-- Index type for the hypercube avoider: sign `Bool`, nonzero `{0, 1}^r` vector,
and multiplicity index `Fin (n - 1)`. -/
abbrev HypercubeIdx (r n : ℕ) : Type :=
  Bool × {b : Fin r → Bool // b ≠ fun _ => false} × Fin (n - 1)

private def signVal (s : Bool) : ℤ :=
  if s then 1 else -1

private def boolVal (b : Bool) : ℤ :=
  if b then 1 else 0

/-- The vector in `{-1, 0, 1}^r \ {0}` associated to a hypercube index. -/
def hypercubeVec {r n : ℕ} (x : HypercubeIdx r n) : Fin r → ℤ :=
  fun j => signVal x.1 * boolVal (x.2.1.1 j)

private lemma hypercubeVec_bounds {r n : ℕ} (x : HypercubeIdx r n) (j : Fin r) :
    -1 ≤ hypercubeVec x j ∧ hypercubeVec x j ≤ 1 := by
  rcases x with ⟨s, b, _⟩
  cases s <;> cases h : b.1 j <;> simp [hypercubeVec, signVal, boolVal, h]

private lemma hypercubeVec_nonzero {r n : ℕ} (hn : 2 ≤ n) (x : HypercubeIdx r n) :
    IsNonzeroMod n (hypercubeVec x) := by
  intro hdiv
  have hne : ∃ j : Fin r, x.2.1.1 j ≠ false := Function.ne_iff.mp x.2.1.2
  rcases hne with ⟨j, hj⟩
  have htrue : x.2.1.1 j = true := Bool.eq_true_of_not_eq_false hj
  have hj_div : (n : ℤ) ∣ hypercubeVec x j := hdiv j
  have hval : hypercubeVec x j = 1 ∨ hypercubeVec x j = -1 := by
    cases hs : x.1 <;> simp [hypercubeVec, signVal, boolVal, htrue, hs]
  rcases hval with h1 | h1 <;> rw [h1] at hj_div
  · have := Int.le_of_dvd (by decide) hj_div
    omega
  · have := Int.le_of_dvd (by decide) hj_div.neg_right
    omega

private lemma hypercubeVec_all_pos_contradiction {r n : ℕ} (hn : 2 ≤ n)
    (I : Finset (HypercubeIdx r n)) (hIcard : I.card = n)
    (hdiv : ∀ j : Fin r, (n : ℤ) ∣ ∑ x ∈ I, hypercubeVec x j)
    (j0 : Fin r) (hsum_j0 : ∑ x ∈ I, hypercubeVec x j0 = (n : ℤ)) : False := by
  have hsum_one : ∑ x ∈ I, (1 : ℤ) = (n : ℤ) := by
    rw [Finset.sum_const, hIcard, nsmul_eq_mul, mul_one]
  have hdiff_zero : ∑ x ∈ I, (1 - hypercubeVec x j0) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_one, hsum_j0, sub_self]
  have hnonneg : ∀ x ∈ I, 0 ≤ 1 - hypercubeVec x j0 := fun x _ => by
    have := (hypercubeVec_bounds x j0).2
    omega
  have hall_one : ∀ x ∈ I, hypercubeVec x j0 = 1 := by
    intro x hx
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero x hx
    omega
  have hall_sign : ∀ x ∈ I, x.1 = true := by
    intro x hx
    have hx1 := hall_one x hx
    cases hs : x.1 <;> cases hb : x.2.1.1 j0 <;>
      simp [hypercubeVec, signVal, boolVal, hs, hb] at hx1 ⊢
  have hcoord_const : ∀ m : Fin r, ∀ x ∈ I, ∀ y ∈ I, x.2.1.1 m = y.2.1.1 m := by
    intro m x hx y hy
    have hbounds : ∀ z ∈ I, 0 ≤ hypercubeVec z m ∧ hypercubeVec z m ≤ 1 := by
      intro z hz
      have hzs := hall_sign z hz
      cases hb : z.2.1.1 m <;> simp [hypercubeVec, signVal, boolVal, hzs, hb]
    have hsum_ge : 0 ≤ ∑ z ∈ I, hypercubeVec z m :=
      Finset.sum_nonneg (fun z hz => (hbounds z hz).1)
    have hsum_le : ∑ z ∈ I, hypercubeVec z m ≤ (n : ℤ) := by
      calc
        ∑ z ∈ I, hypercubeVec z m ≤ ∑ _z ∈ I, (1 : ℤ) :=
          Finset.sum_le_sum (fun z hz => (hbounds z hz).2)
        _ = (n : ℤ) := hsum_one
    rcases hdiv m with ⟨q, hq⟩
    have hq_range : q = 0 ∨ q = 1 := by
      have hn0 : (0 : ℤ) < (n : ℤ) := by omega
      have hq0 : 0 ≤ q := by nlinarith
      have hq1 : q ≤ 1 := by nlinarith
      omega
    rcases hq_range with rfl | rfl
    · simp only [mul_zero] at hq
      have hz0 : ∀ z ∈ I, hypercubeVec z m = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => (hbounds z hz).1)).mp hq
      have hxm : x.2.1.1 m = false := by
        have h := hz0 x hx
        have hxs := hall_sign x hx
        cases hb : x.2.1.1 m <;> simp [hypercubeVec, signVal, boolVal, hxs, hb] at h ⊢
      have hym : y.2.1.1 m = false := by
        have h := hz0 y hy
        have hys := hall_sign y hy
        cases hb : y.2.1.1 m <;> simp [hypercubeVec, signVal, boolVal, hys, hb] at h ⊢
      exact hxm.trans hym.symm
    · simp only [mul_one] at hq
      have hdiff_m : ∑ z ∈ I, (1 - hypercubeVec z m) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_one, hq, sub_self]
      have hz1 : ∀ z ∈ I, hypercubeVec z m = 1 := by
        intro z hz
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun w hw => by have := (hbounds w hw).2; omega)).mp hdiff_m z hz
        omega
      have hxm : x.2.1.1 m = true := by
        have h := hz1 x hx
        have hxs := hall_sign x hx
        cases hb : x.2.1.1 m <;> simp [hypercubeVec, signVal, boolVal, hxs, hb] at h ⊢
      have hym : y.2.1.1 m = true := by
        have h := hz1 y hy
        have hys := hall_sign y hy
        cases hb : y.2.1.1 m <;> simp [hypercubeVec, signVal, boolVal, hys, hb] at h ⊢
      exact hxm.trans hym.symm
  have hI_le : I.card ≤ (Finset.univ : Finset (Fin (n - 1))).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2.2) (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have hs : x.1 = y.1 := (hall_sign x hx).trans (hall_sign y hy).symm
    have hb : x.2.1 = y.2.1 := by
      apply Subtype.ext
      funext m
      exact hcoord_const m x hx y hy
    rcases x with ⟨sx, bx, mx⟩
    rcases y with ⟨sy, by_, my⟩
    simp only at hs hb hxy
    subst hs
    subst hb
    subst hxy
    rfl
  rw [Finset.card_fin] at hI_le
  omega

private def negHypercubeIdx {r n : ℕ} (x : HypercubeIdx r n) : HypercubeIdx r n :=
  (!x.1, x.2)

private lemma negHypercubeIdx_injective (r n : ℕ) :
    Function.Injective (negHypercubeIdx (r := r) (n := n)) := by
  intro x y h
  rcases x with ⟨sx, bx, mx⟩
  rcases y with ⟨sy, by_, my⟩
  simp only [negHypercubeIdx, Prod.mk.injEq] at h
  rcases h with ⟨hs, h2⟩
  have hsb : sx = sy := by cases sx <;> cases sy <;> simp at hs <;> rfl
  rcases h2 with ⟨hb, hm⟩
  subst hsb
  subst hb
  subst hm
  rfl

private lemma hypercubeVec_neg {r n : ℕ} (x : HypercubeIdx r n) (j : Fin r) :
    hypercubeVec (negHypercubeIdx x) j = - hypercubeVec x j := by
  cases hs : x.1 <;> cases hb : x.2.1.1 j <;>
    simp [hypercubeVec, negHypercubeIdx, signVal, boolVal, hs, hb]

/-- Key hypercube lemma: every `n`-element subset of `HypercubeIdx r n` summing to `0 (mod n)`
actually sums to `0` in `ℤ^r`. -/
theorem hypercubeVec_sum_eq_zero {r n : ℕ} (hn : 2 ≤ n)
    (I : Finset (HypercubeIdx r n)) (hIcard : I.card = n)
    (hdiv : ∀ j : Fin r, (n : ℤ) ∣ ∑ x ∈ I, hypercubeVec x j) :
    ∀ j : Fin r, ∑ x ∈ I, hypercubeVec x j = 0 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨j0, hj0⟩
  have hsum_neg_n : -(n : ℤ) ≤ ∑ x ∈ I, hypercubeVec x j0 := by
    calc
      -(n : ℤ) = ∑ _x ∈ I, (-1 : ℤ) := by
        rw [Finset.sum_const, hIcard, nsmul_eq_mul]
        ring
      _ ≤ ∑ x ∈ I, hypercubeVec x j0 :=
        Finset.sum_le_sum (fun x _ => (hypercubeVec_bounds x j0).1)
  have hsum_pos_n : ∑ x ∈ I, hypercubeVec x j0 ≤ (n : ℤ) := by
    calc
      ∑ x ∈ I, hypercubeVec x j0 ≤ ∑ _x ∈ I, (1 : ℤ) :=
        Finset.sum_le_sum (fun x _ => (hypercubeVec_bounds x j0).2)
      _ = (n : ℤ) := by
        rw [Finset.sum_const, hIcard, nsmul_eq_mul, mul_one]
  rcases hdiv j0 with ⟨q, hq⟩
  have hq_vals : q = 1 ∨ q = -1 := by
    have hn0 : (0 : ℤ) < (n : ℤ) := by omega
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hj0 hq
    have hq_lo : -1 ≤ q := by nlinarith
    have hq_hi : q ≤ 1 := by nlinarith
    omega
  rcases hq_vals with rfl | rfl
  · simp only [mul_one] at hq
    exact hypercubeVec_all_pos_contradiction hn I hIcard hdiv j0 hq
  · let I' := I.image (negHypercubeIdx (r := r) (n := n))
    have hI'_card : I'.card = n := by
      rw [Finset.card_image_of_injective _ (negHypercubeIdx_injective r n), hIcard]
    have hI'_sum : ∀ j : Fin r, ∑ x ∈ I', hypercubeVec x j = - ∑ x ∈ I, hypercubeVec x j := by
      intro j
      rw [Finset.sum_image (fun x _ y _ h => negHypercubeIdx_injective r n h)]
      simp_rw [hypercubeVec_neg]
      rw [Finset.sum_neg_distrib]
    have hI'_div : ∀ j : Fin r, (n : ℤ) ∣ ∑ x ∈ I', hypercubeVec x j := by
      intro j
      rw [hI'_sum j]
      exact (hdiv j).neg_right
    have hI'_j0 : ∑ x ∈ I', hypercubeVec x j0 = (n : ℤ) := by
      rw [hI'_sum j0, hq]
      ring
    exact hypercubeVec_all_pos_contradiction hn I' hI'_card hI'_div j0 hI'_j0

/-- Cardinality of `HypercubeIdx r n`. -/
theorem hypercubeIdx_card (r n : ℕ) :
    Fintype.card (HypercubeIdx r n) = 2 * (2 ^ r - 1) * (n - 1) := by
  have hsub : Fintype.card {b : Fin r → Bool // b ≠ fun _ => false} = 2 ^ r - 1 := by
    have h := Fintype.card_subtype_compl (fun b : Fin r → Bool => b = fun _ => false)
    have hcard_fun : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
    have hsingle : Fintype.card {b : Fin r → Bool // b = fun _ => false} = 1 :=
      Fintype.card_unique
    rw [hcard_fun, hsingle] at h
    exact h
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, hsub, Fintype.card_fin]
  ring

private noncomputable def hypercubeEquiv (r n : ℕ) :
    Fin (2 * (2 ^ r - 1) * (n - 1)) ≃ HypercubeIdx r n :=
  (Fin.castOrderIso (hypercubeIdx_card r n).symm).toEquiv.trans
    (Fintype.equivFin (HypercubeIdx r n)).symm

/-- Explicit hypercube avoider sequence of length `2 * (2 ^ r - 1) * (n - 1)`. -/
noncomputable def hypercubeAvoider (r n : ℕ) :
    Fin (2 * (2 ^ r - 1) * (n - 1)) → Fin r → ℤ :=
  fun i => hypercubeVec (hypercubeEquiv r n i)

/-- The explicit hypercube sequence is a valid `s_r(n)` avoider for all `r ≥ 1, n ≥ 2`. -/
theorem hypercubeAvoider_isSunAvoider (r n : ℕ) (_hr : 1 ≤ r) (hn : 2 ≤ n) :
    IsSunAvoider n (hypercubeAvoider r n) := by
  refine ⟨fun i => hypercubeVec_nonzero hn (hypercubeEquiv r n i), ?_⟩
  rintro ⟨I, hIcard, hdiv, hndiv⟩
  let e := hypercubeEquiv r n
  let I' : Finset (HypercubeIdx r n) := I.image e
  have hI'_card : I'.card = n := by
    rw [Finset.card_image_of_injective _ e.injective, hIcard]
  have hsum_eq : ∀ j : Fin r, ∑ x ∈ I', hypercubeVec x j = ∑ i ∈ I, hypercubeAvoider r n i j := by
    intro j
    rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
    rfl
  have hI'_div : ∀ j : Fin r, (n : ℤ) ∣ ∑ x ∈ I', hypercubeVec x j := by
    intro j
    rw [hsum_eq j]
    exact hdiv j
  have hzero := hypercubeVec_sum_eq_zero hn I' hI'_card hI'_div
  apply hndiv
  intro j
  rw [← hsum_eq j, hzero j]
  exact dvd_zero _

/-- **Theorem 1** (Existence of `2(2^r - 1)(n - 1)`-element hypercube avoider). -/
theorem hypercube_avoider_exists (r n : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ∃ a : Fin (2 * (2 ^ r - 1) * (n - 1)) → Fin r → ℤ, IsSunAvoider n a :=
  ⟨hypercubeAvoider r n, hypercubeAvoider_isSunAvoider r n hr hn⟩

/-- **Theorem 1** (Hypercube Sign-Consistency Lower Bound):
`s_r(n) ≥ 2 * (2 ^ r - 1) * (n - 1) + 1` for all `r ≥ 1, n ≥ 2`. -/
theorem sr_lower_bound (r n : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    2 * (2 ^ r - 1) * (n - 1) + 1 ≤ sThreshold r n :=
  sThreshold_ge_of_avoider hn (hypercubeAvoider_isSunAvoider r n hr hn)

/-! ### 4. Corollary 1: Complete Disproof of Conjecture 1.2 for `s_2(n)` -/

/-- **Corollary 1**: `s_2(n) ≥ 6 * n - 5` for all `n ≥ 2`. -/
theorem s2_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    6 * n - 5 ≤ sThreshold 2 n := by
  have h := sr_lower_bound 2 n (by decide) hn
  have heq : 2 * (2 ^ 2 - 1) * (n - 1) + 1 = 6 * n - 5 := by omega
  rwa [← heq]

/-- **Corollary 1** (Complete disproof of Sun's Conjecture 1.2 for `s_2(n)`):
For every `n ≥ 4`, `s_2(n) > 4n + 1 > 4n - 3`. -/
theorem disproof_sun_conj12_s2 (n : ℕ) (hn : 4 ≤ n) :
    4 * n - 3 < 4 * n + 1 ∧ 4 * n + 1 < sThreshold 2 n ∧
      sThreshold 2 n ≠ 4 * n + 1 ∧ sThreshold 2 n ≠ 4 * n - 3 := by
  have hs := s2_lower_bound n (by omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ### 5. Corollary 2: Exponential Improvement over `2nr + 1` and `s_3(3) ≥ 29` -/

private lemma two_mul_pow_sub_one_gt_three_mul (r : ℕ) (hr : 3 ≤ r) :
    3 * r < 2 * (2 ^ r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

/-- **Corollary 2**: `2(2^r - 1)(n - 1) + 1 > 2nr + 1` whenever `r ≥ 3, n ≥ 3` or
`r = 2, n ≥ 4`, giving an exponential improvement over Sun's Theorem 1.3(ii). -/
theorem hypercube_beats_2nr_plus_1 (r n : ℕ)
    (h : (3 ≤ r ∧ 3 ≤ n) ∨ (r = 2 ∧ 4 ≤ n)) :
    2 * n * r + 1 < 2 * (2 ^ r - 1) * (n - 1) + 1 ∧
      2 * n * r + 1 < sThreshold r n := by
  rcases h with ⟨hr, hn⟩ | ⟨rfl, hn⟩
  · have h_r : 3 * r < 2 * (2 ^ r - 1) := two_mul_pow_sub_one_gt_three_mul r hr
    have h_n : 2 * n ≤ 3 * (n - 1) := by omega
    have h_mul : 3 * (n * r) < 3 * ((2 ^ r - 1) * (n - 1)) := by
      calc
        3 * (n * r) = n * (3 * r) := by ring
        _ < n * (2 * (2 ^ r - 1)) := Nat.mul_lt_mul_of_pos_left h_r (by omega)
        _ = (2 * n) * (2 ^ r - 1) := by ring
        _ ≤ (3 * (n - 1)) * (2 ^ r - 1) := Nat.mul_le_mul_right _ h_n
        _ = 3 * ((2 ^ r - 1) * (n - 1)) := by ring
    have h_lt : n * r < (2 ^ r - 1) * (n - 1) := by omega
    have h_lhs : 2 * n * r + 1 = 2 * (n * r) + 1 := by ring
    have h_rhs : 2 * (2 ^ r - 1) * (n - 1) + 1 = 2 * ((2 ^ r - 1) * (n - 1)) + 1 := by ring
    have h_strict : 2 * n * r + 1 < 2 * (2 ^ r - 1) * (n - 1) + 1 := by
      rw [h_lhs, h_rhs]
      omega
    have h_sr := sr_lower_bound r n (by omega) (by omega)
    exact ⟨h_strict, lt_of_lt_of_le h_strict h_sr⟩
  · have h_strict : 2 * n * 2 + 1 < 2 * (2 ^ 2 - 1) * (n - 1) + 1 := by
      have hpow : 2 ^ 2 = 4 := by decide
      rw [hpow]
      omega
    have h_sr := sr_lower_bound 2 n (by decide) (by omega)
    exact ⟨h_strict, lt_of_lt_of_le h_strict h_sr⟩

/-- **Corollary 2** (Sharpening `s_3(3) > 25`): `s_3(3) ≥ 29`. -/
theorem s3_3_ge_29 : 29 ≤ sThreshold 3 3 := by
  have h := sr_lower_bound 3 3 (by decide) (by decide)
  norm_num at h
  exact h

/-! ### 6. Theorem 2: Unimodular Transfer for `t_2(n)` when `gcd(n, 6) = 1` -/

/-- Unimodular linear map `A = [[1, 1], [1, 2]]` in `SL_2(ℤ)`. -/
def unimodularMap (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun j => if j = 0 then v 0 + v 1 else v 0 + 2 * v 1

private lemma unimodularMap_sum {α : Type*} (I : Finset α) (f : α → Fin 2 → ℤ) :
    (∑ i ∈ I, unimodularMap (f i) 0) = (∑ i ∈ I, f i 0) + (∑ i ∈ I, f i 1) ∧
    (∑ i ∈ I, unimodularMap (f i) 1) = (∑ i ∈ I, f i 0) + 2 * (∑ i ∈ I, f i 1) := by
  constructor
  · simp [unimodularMap, Finset.sum_add_distrib]
  · simp [unimodularMap, Finset.sum_add_distrib, Finset.mul_sum]

private lemma hypercubeVec2_unimodular_range {n : ℕ} (x : HypercubeIdx 2 n) (j : Fin 2) :
    unimodularMap (hypercubeVec x) j ∈ ({-3, -2, -1, 1, 2, 3} : Finset ℤ) := by
  have hne : x.2.1.1 0 = true ∨ x.2.1.1 1 = true := by
    by_contra h
    push Not at h
    apply x.2.1.2
    funext i
    fin_cases i <;> simp [Bool.eq_false_iff.mpr h.1, Bool.eq_false_iff.mpr h.2]
  cases hs : x.1 <;> cases hb0 : x.2.1.1 0 <;> cases hb1 : x.2.1.1 1 <;> fin_cases j <;>
    simp [hb0, hb1] at hne <;>
    simp [unimodularMap, hypercubeVec, signVal, boolVal, hs, hb0, hb1]

private lemma isCoprime_of_mem_pm123 {n : ℕ} (hcop : Nat.Coprime n 6) {c : ℤ}
    (hc : c ∈ ({-3, -2, -1, 1, 2, 3} : Finset ℤ)) : IsCoprime c (n : ℤ) := by
  have h2 : Nat.Coprime n 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
  have h3 : Nat.Coprime n 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 6)
  have h1 : IsCoprime (1 : ℤ) (n : ℤ) := isCoprime_one_left
  have hm1 : IsCoprime (-1 : ℤ) (n : ℤ) := h1.neg_left
  have hi2 : IsCoprime (2 : ℤ) (n : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using h2.symm)
  have hm2 : IsCoprime (-2 : ℤ) (n : ℤ) := hi2.neg_left
  have hi3 : IsCoprime (3 : ℤ) (n : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using h3.symm)
  have hm3 : IsCoprime (-3 : ℤ) (n : ℤ) := hi3.neg_left
  fin_cases hc <;> assumption

private lemma unimodular_length_eq (n : ℕ) (hn : 1 ≤ n) :
    6 * n - 6 = 2 * (2 ^ 2 - 1) * (n - 1) := by
  omega

/-- Explicit `6n - 6`-element coprime avoider `T_2(n) = A(S_2(n))` for `t_2(n)`. -/
noncomputable def unimodularAvoider (n : ℕ) : Fin (6 * n - 6) → Fin 2 → ℤ :=
  fun i =>
    if hn : 1 ≤ n then
      unimodularMap (hypercubeAvoider 2 n (Fin.cast (unimodular_length_eq n hn) i))
    else
      fun _ => 1

/-- `T_2(n)` is a valid coprime `t_2(n)` avoider for all `n ≥ 2` with `Nat.Coprime n 6`. -/
theorem unimodularAvoider_isCoprimeSunAvoider (n : ℕ) (hn : 2 ≤ n) (hcop : Nat.Coprime n 6) :
    IsCoprimeSunAvoider n (unimodularAvoider n) := by
  have hn1 : 1 ≤ n := by omega
  have hlen : 6 * n - 6 = 2 * (2 ^ 2 - 1) * (n - 1) := unimodular_length_eq n hn1
  have hT_eq : ∀ i : Fin (6 * n - 6),
      unimodularAvoider n i =
        unimodularMap (hypercubeAvoider 2 n (Fin.cast hlen i)) := by
    intro i
    simp [unimodularAvoider, hn1]
  refine ⟨?_, ?_⟩
  · intro i j
    rw [hT_eq i]
    exact isCoprime_of_mem_pm123 hcop
      (hypercubeVec2_unimodular_range (hypercubeEquiv 2 n (Fin.cast hlen i)) j)
  · rintro ⟨I, hIcard, hdiv, hndiv⟩
    let I0 : Finset (Fin (2 * (2 ^ 2 - 1) * (n - 1))) :=
      I.image (Fin.cast hlen)
    have hI0_card : I0.card = n := by
      rw [Finset.card_image_of_injective _ (Fin.cast_injective _), hIcard]
    have hsum_T : ∀ j : Fin 2,
        ∑ i ∈ I, unimodularAvoider n i j =
          ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) j := by
      intro j
      rw [Finset.sum_image (fun x _ y _ h => Fin.cast_injective _ h)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hT_eq i]
    have hlin := unimodularMap_sum I0 (hypercubeAvoider 2 n)
    have hv0 : ∑ i ∈ I0, hypercubeAvoider 2 n i 0 =
        2 * (∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 0) -
        ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 1 := by
      rw [hlin.1, hlin.2]
      ring
    have hv1 : ∑ i ∈ I0, hypercubeAvoider 2 n i 1 =
        -(∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 0) +
        ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 1 := by
      rw [hlin.1, hlin.2]
      ring
    have hd0 : (n : ℤ) ∣ ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 0 := by
      rw [← hsum_T 0]
      exact hdiv 0
    have hd1 : (n : ℤ) ∣ ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 1 := by
      rw [← hsum_T 1]
      exact hdiv 1
    have hS_div0 : (n : ℤ) ∣ ∑ i ∈ I0, hypercubeAvoider 2 n i 0 := by
      rw [hv0]
      exact dvd_sub (dvd_mul_of_dvd_right hd0 2) hd1
    have hS_div1 : (n : ℤ) ∣ ∑ i ∈ I0, hypercubeAvoider 2 n i 1 := by
      rw [hv1]
      exact dvd_add hd0.neg_right hd1
    have hS_div : ∀ j : Fin 2, (n : ℤ) ∣ ∑ i ∈ I0, hypercubeAvoider 2 n i j := by
      intro j
      fin_cases j
      · exact hS_div0
      · exact hS_div1
    have hS_avoider := hypercubeAvoider_isSunAvoider 2 n (by decide) hn
    have hS_sq : ∀ j : Fin 2, ((n : ℤ) ^ 2) ∣ ∑ i ∈ I0, hypercubeAvoider 2 n i j := by
      by_contra hnot
      exact hS_avoider.2 ⟨I0, hI0_card, hS_div, hnot⟩
    have hT_sq0 : ((n : ℤ) ^ 2) ∣ ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 0 := by
      rw [hlin.1]
      exact dvd_add (hS_sq 0) (hS_sq 1)
    have hT_sq1 : ((n : ℤ) ^ 2) ∣ ∑ i ∈ I0, unimodularMap (hypercubeAvoider 2 n i) 1 := by
      rw [hlin.2]
      exact dvd_add (hS_sq 0) (dvd_mul_of_dvd_right (hS_sq 1) 2)
    apply hndiv
    intro j
    rw [hsum_T j]
    fin_cases j
    · exact hT_sq0
    · exact hT_sq1

/-- **Theorem 2**: `t_2(n) ≥ 6 * n - 5` for all `n ≥ 5` with `Nat.Coprime n 6`. -/
theorem unimodular_transfer_t2 (n : ℕ) (hn : 5 ≤ n) (hcop : Nat.Coprime n 6) :
    6 * n - 5 ≤ tThreshold 2 n := by
  have h := tThreshold_ge_of_avoider (by decide : 1 ≤ 2) (by omega : 2 ≤ n)
    (unimodularAvoider_isCoprimeSunAvoider n (by omega) hcop)
  have heq : 6 * n - 6 + 1 = 6 * n - 5 := by omega
  rwa [← heq]

/-- **Theorem 2** (Disproof of `t_2(n) = 4n + 1` for `gcd(n, 6) = 1, n ≥ 5`). -/
theorem disproof_sun_conj12_t2 (n : ℕ) (hn : 5 ≤ n) (hcop : Nat.Coprime n 6) :
    4 * n + 1 < tThreshold 2 n ∧ tThreshold 2 n ≠ 4 * n + 1 := by
  have ht := unimodular_transfer_t2 n hn hcop
  exact ⟨by omega, by omega⟩

/-- **Theorem 2** (Prime corollary: `t_2(p) > 4p + 1` for every prime `p ≥ 5`). -/
theorem disproof_sun_conj12_t2_prime (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    4 * p + 1 < tThreshold 2 p ∧ tThreshold 2 p ≠ 4 * p + 1 := by
  have hcop : Nat.Coprime p 6 := by
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have hp_dvd : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 6 := by
      have hpos : 0 < 6 := by decide
      have hple : p ≤ 6 := Nat.le_of_dvd hpos hdvd
      interval_cases p <;> simp_all
    rcases hp_dvd with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact absurd hp (by decide)
  exact disproof_sun_conj12_t2 p hp5 hcop

/-! ### 7. Proposition 3: Affine Linear System over `ZMod n` for Avoiders -/

/-- The family `ℐ₀` of `n`-element index subsets whose residue representatives sum to `0 (mod n)`. -/
def zeroSumIdxSet (n k r : ℕ) (rep : Fin k → Fin r → ℤ) : Set (Finset (Fin k)) :=
  {I : Finset (Fin k) | I.card = n ∧ ∀ d : Fin r, (n : ℤ) ∣ ∑ i ∈ I, rep i d}

/-- Exact equivalence for a fixed quotient lift `q`: `rep + n * q` avoids all bad `n`-sums
if and only if `∑_{i ∈ I} q_{i,d} ≡ -((∑_{i ∈ I} rep_{i,d}) / n) (mod n)` for all `I ∈ ℐ₀, d`. -/
theorem lift_avoids_bad_n_sums_iff {n k r : ℕ} (hn : 1 ≤ n)
    (rep q : Fin k → Fin r → ℤ) :
    ¬ HasBadNSum n (fun i d => rep i d + (n : ℤ) * q i d) ↔
      ∀ I ∈ zeroSumIdxSet n k r rep, ∀ d : Fin r,
        ∑ i ∈ I, (q i d : ZMod n) = -(((∑ i ∈ I, rep i d) / (n : ℤ)) : ZMod n) := by
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  have hsum_split : ∀ (I : Finset (Fin k)) (d : Fin r),
      ∑ i ∈ I, (rep i d + (n : ℤ) * q i d) =
        (∑ i ∈ I, rep i d) + (n : ℤ) * (∑ i ∈ I, q i d) := by
    intro I d
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hdiv_equiv : ∀ (I : Finset (Fin k)) (d : Fin r),
      (n : ℤ) ∣ ∑ i ∈ I, (rep i d + (n : ℤ) * q i d) ↔
        (n : ℤ) ∣ ∑ i ∈ I, rep i d := by
    intro I d
    rw [hsum_split I d]
    exact Int.dvd_add_left (dvd_mul_right _ _)
  have hsq_equiv : ∀ (I : Finset (Fin k)) (d : Fin r),
      (n : ℤ) ∣ ∑ i ∈ I, rep i d →
        (((n : ℤ) ^ 2) ∣ ∑ i ∈ I, (rep i d + (n : ℤ) * q i d) ↔
          ∑ i ∈ I, (q i d : ZMod n) = -(((∑ i ∈ I, rep i d) / (n : ℤ)) : ZMod n)) := by
    intro I d hdvd
    let c : ℤ := (∑ i ∈ I, rep i d) / (n : ℤ)
    have hc : ∑ i ∈ I, rep i d = (n : ℤ) * c := (Int.mul_ediv_cancel' hdvd).symm
    have hmul : ∑ i ∈ I, (rep i d + (n : ℤ) * q i d) =
        (n : ℤ) * (c + ∑ i ∈ I, q i d) := by
      rw [hsum_split I d, hc]
      ring
    rw [hmul, sq]
    have hdvd_iff : (n : ℤ) * (n : ℤ) ∣ (n : ℤ) * (c + ∑ i ∈ I, q i d) ↔
        (n : ℤ) ∣ c + ∑ i ∈ I, q i d :=
      Int.mul_dvd_mul_iff_left hn_ne
    rw [hdvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_add, Int.cast_sum, add_comm, add_eq_zero_iff_eq_neg]
  constructor
  · intro hno I ⟨hIcard, hIdiv⟩ d
    by_contra hne
    apply hno
    refine ⟨I, hIcard, fun d' => (hdiv_equiv I d').mpr (hIdiv d'), ?_⟩
    intro hall
    exact hne ((hsq_equiv I d (hIdiv d)).mp (hall d))
  · intro hsys ⟨I, hIcard, hdiv, hndiv⟩
    have hIdiv : ∀ d : Fin r, (n : ℤ) ∣ ∑ i ∈ I, rep i d :=
      fun d => (hdiv_equiv I d).mp (hdiv d)
    apply hndiv
    intro d
    exact (hsq_equiv I d (hIdiv d)).mpr (hsys I ⟨hIcard, hIdiv⟩ d)

/-- **Proposition 3**: A nonzero residue tuple `(r_1, ..., r_k)` admits a lift
`a_i = r_i + n * q_i` forming a Sun `s_r(n)` avoider if and only if for every coordinate
`d : Fin r`, the affine linear system `∑_{i ∈ I} q_{i,d} ≡ -c_I^{(d)} (mod n)`
is consistent over `ZMod n`. -/
theorem affine_lift_iff_linear_system {n k r : ℕ} (hn : 1 ≤ n)
    (rep : Fin k → Fin r → ℤ) (hrep_nz : ∀ i : Fin k, IsNonzeroMod n (rep i)) :
    (∃ q : Fin k → Fin r → ℤ, IsSunAvoider n (fun i d => rep i d + (n : ℤ) * q i d)) ↔
      ∀ d : Fin r, ∃ qd : Fin k → ZMod n,
        ∀ I ∈ zeroSumIdxSet n k r rep,
          ∑ i ∈ I, qd i = -(((∑ i ∈ I, rep i d) / (n : ℤ)) : ZMod n) := by
  have ha_nz : ∀ q : Fin k → Fin r → ℤ, ∀ i : Fin k,
      IsNonzeroMod n (fun d => rep i d + (n : ℤ) * q i d) := by
    intro q i hdiv
    apply hrep_nz i
    intro d
    exact (Int.dvd_add_left (dvd_mul_right (n : ℤ) (q i d))).mp (hdiv d)
  constructor
  · rintro ⟨q, _, hno⟩ d
    refine ⟨fun i => (q i d : ZMod n), fun I hI => ?_⟩
    exact (lift_avoids_bad_n_sums_iff hn rep q).mp hno I hI d
  · intro hcons
    have : NeZero n := ⟨by omega⟩
    choose qd hqd using hcons
    let q : Fin k → Fin r → ℤ := fun i d => ((qd d i).val : ℤ)
    refine ⟨q, ha_nz q, ?_⟩
    refine (lift_avoids_bad_n_sums_iff hn rep q).mpr ?_
    intro I hI d
    have hcast : ∀ i : Fin k, (q i d : ZMod n) = qd d i := by
      intro i
      simp only [q, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp_rw [hcast]
    exact hqd d I hI

/-! ### 8. Small Certificate: `w_2(2) ≥ 5` -/

/-- Explicit 4-vector avoider `{(1,0), (-1,0), (0,1), (0,-1)}` for `w_2(2)`. -/
def w2Avoider : Fin 4 → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![-1, 0]
  | 2 => ![0, 1]
  | 3 => ![0, -1]

private lemma w2Avoider_bool_check :
    ∀ b0 b1 b2 b3 : Bool,
      (b0 || b1 || b2 || b3) = true →
      let s0 : ℤ := (if b0 then 1 else 0) + (if b1 then -1 else 0)
      let s1 : ℤ := (if b2 then 1 else 0) + (if b3 then -1 else 0)
      (2 : ℤ) ∣ s0 → (2 : ℤ) ∣ s1 → (4 : ℤ) ∣ s0 ∧ (4 : ℤ) ∣ s1 := by
  decide

/-- Exhaustive finite verification that `w2Avoider` avoids all bad nonempty sums mod 2/4. -/
theorem w2Avoider_isSunWeakAvoider : IsSunWeakAvoider 2 w2Avoider := by
  refine ⟨?_, ?_⟩
  · intro i
    unfold IsNonzeroMod
    fin_cases i <;> decide
  · rintro ⟨I, hIne, hdiv, hndiv⟩
    have hsum0 : ∑ i ∈ I, w2Avoider i 0 =
        (if (0 : Fin 4) ∈ I then 1 else 0) + (if (1 : Fin 4) ∈ I then -1 else 0) := by
      have hite := Finset.sum_ite_mem Finset.univ I (fun i => w2Avoider i 0)
      rw [Finset.univ_inter] at hite
      rw [← hite, Fin.sum_univ_four]
      simp [w2Avoider]
    have hsum1 : ∑ i ∈ I, w2Avoider i 1 =
        (if (2 : Fin 4) ∈ I then 1 else 0) + (if (3 : Fin 4) ∈ I then -1 else 0) := by
      have hite := Finset.sum_ite_mem Finset.univ I (fun i => w2Avoider i 1)
      rw [Finset.univ_inter] at hite
      rw [← hite, Fin.sum_univ_four]
      simp [w2Avoider]
    have hne_bool : (decide ((0 : Fin 4) ∈ I) || decide ((1 : Fin 4) ∈ I) ||
        decide ((2 : Fin 4) ∈ I) || decide ((3 : Fin 4) ∈ I)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hIne with ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    have hchk := w2Avoider_bool_check
      (decide ((0 : Fin 4) ∈ I)) (decide ((1 : Fin 4) ∈ I))
      (decide ((2 : Fin 4) ∈ I)) (decide ((3 : Fin 4) ∈ I)) hne_bool
      (by simpa [hsum0] using hdiv 0)
      (by simpa [hsum1] using hdiv 1)
    apply hndiv
    intro j
    fin_cases j
    · simpa [hsum0] using hchk.1
    · simpa [hsum1] using hchk.2

/-- **Small certificate**: `w_2(2) ≥ 5`. -/
theorem w2_2_ge_5 : 5 ≤ wThreshold 2 2 :=
  wThreshold_ge_of_avoider (by decide) w2Avoider_isSunWeakAvoider

end SunZeroSum2D
