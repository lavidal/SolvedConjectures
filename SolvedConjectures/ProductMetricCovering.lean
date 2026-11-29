import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

/-!
# Disproof of Cieliebak–Cieliebak's Product Metric Covering Conjecture and General `(2, 2)` Bound

This module formalizes:
1. `cov_two_two_ge_four`: For **all** metric spaces `(X, d_X)`, `(Y, d_Y)` and any `r : ℝ`,
   if `2 ≤ cov X r` and `2 ≤ cov Y r`, then `4 ≤ cov (SumProd X Y) r`.
   This answers the question in Section 3 of Kai & Milan Cieliebak,
   *Covering numbers of metric spaces* (`arXiv:2611.15599`, 11 Nov 2026), generalizing
   their Lemma 3.5 from `ℤ/4ℤ` to arbitrary metric spaces.
2. `not_cieliebak_covering_conjecture`: Disproof of Conjecture 1.1 of `arXiv:2611.15599`
   via the minimal `4 × 7` circle-subset counterexample (`X4 ⊂ ℝ/12ℤ`, `Y7 ⊂ ℝ/23ℤ`,
   `r = 5`), where `cov X4 5 = 2`, `cov Y7 5 = 3`, and `cov (SumProd X4 Y7) 5 ≤ 5 < 6`.
-/

namespace ProductMetricCovering

open scoped ENat

/-- The covering number `cov(X, d, r)` in `ℕ∞`: the infimum of `s.card` over all finite
subsets `s : Finset X` whose closed `r`-balls cover `X`. -/
noncomputable def cov (X : Type*) [PseudoMetricSpace X] (r : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : ∀ x : X, ∃ c ∈ s, dist x c ≤ r), (s.card : ℕ∞)

lemma cov_le_card {X : Type*} [PseudoMetricSpace X] {r : ℝ} {s : Finset X}
    (hs : ∀ x : X, ∃ c ∈ s, dist x c ≤ r) : cov X r ≤ (s.card : ℕ∞) :=
  iInf₂_le s hs

lemma exists_not_covered_of_lt_cov {X : Type*} [PseudoMetricSpace X] {r : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) < cov X r) (s : Finset X) (hs : s.card ≤ k) :
    ∃ x : X, ∀ c ∈ s, r < dist x c := by
  by_contra h
  push Not at h
  have hcov : cov X r ≤ (s.card : ℕ∞) := cov_le_card h
  have hle : (s.card : ℕ∞) ≤ (k : ℕ∞) := Nat.cast_le.mpr hs
  exact not_lt_of_ge (le_trans hcov hle) hk

/-- Type synonym for `X × Y` equipped with the `ℓ₁`-sum metric
`d₁((x₁, y₁), (x₂, y₂)) = dX(x₁, x₂) + dY(y₁, y₂)`. -/
@[ext]
structure SumProd (X Y : Type*) where
  fst : X
  snd : Y
deriving DecidableEq

section SumProdMetric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

instance : TopologicalSpace (SumProd X Y) :=
  TopologicalSpace.induced (fun p : SumProd X Y => (p.fst, p.snd)) inferInstance

private def sumDist (p q : SumProd X Y) : ℝ :=
  dist p.fst q.fst + dist p.snd q.snd

private lemma sumDist_self (p : SumProd X Y) : sumDist p p = 0 := by
  simp [sumDist]

private lemma sumDist_comm (p q : SumProd X Y) : sumDist p q = sumDist q p := by
  simp only [sumDist, dist_comm]

private lemma sumDist_triangle (p q z : SumProd X Y) :
    sumDist p z ≤ sumDist p q + sumDist q z := by
  simp only [sumDist]
  linarith [dist_triangle p.fst q.fst z.fst, dist_triangle p.snd q.snd z.snd]

private lemma sumDist_eq_zero {p q : SumProd X Y} (h : sumDist p q = 0) : p = q := by
  simp only [sumDist] at h
  have h1 : dist p.fst q.fst = 0 := by
    linarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.snd) (y := q.snd)]
  have h2 : dist p.snd q.snd = 0 := by
    linarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.snd) (y := q.snd)]
  ext
  · exact dist_eq_zero.mp h1
  · exact dist_eq_zero.mp h2

private lemma sumDist_isOpen_iff (s : Set (SumProd X Y)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q, sumDist p q < ε → q ∈ s := by
  let toProd : SumProd X Y → X × Y := fun p => (p.fst, p.snd)
  let ofProd : X × Y → SumProd X Y := fun pq => ⟨pq.1, pq.2⟩
  constructor
  · intro hs p hp
    rw [isOpen_induced_iff] at hs
    rcases hs with ⟨t, ht_open, rfl⟩
    rw [Metric.isOpen_iff] at ht_open
    rcases ht_open (toProd p) hp with ⟨ε, hε, hball⟩
    refine ⟨ε, hε, fun q hq => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hq' : dist q.fst p.fst + dist q.snd p.snd < ε := by
      simpa [sumDist, dist_comm] using hq
    constructor <;> linarith [dist_nonneg (x := q.fst) (y := p.fst), dist_nonneg (x := q.snd) (y := p.snd)]
  · intro h
    rw [isOpen_induced_iff]
    refine ⟨ofProd ⁻¹' s, Metric.isOpen_iff.mpr ?_, ?_⟩
    · intro pq hpq
      rcases h (ofProd pq) hpq with ⟨ε, hε, hball⟩
      refine ⟨ε / 2, half_pos hε, fun pq' hpq' => ?_⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpq'
      change dist pq.1 pq'.1 + dist pq.2 pq'.2 < ε
      rw [dist_comm pq.1 pq'.1, dist_comm pq.2 pq'.2]
      linarith [hpq'.1, hpq'.2]
    · ext p
      simp [ofProd]

noncomputable instance : MetricSpace (SumProd X Y) :=
  MetricSpace.ofDistTopology sumDist
    sumDist_self sumDist_comm sumDist_triangle sumDist_isOpen_iff (fun _ _ h => sumDist_eq_zero h)

@[simp]
lemma sumProd_dist_def (p q : SumProd X Y) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := rfl

end SumProdMetric

/-! ## Theorem A: General `(2, 2) → ≥ 4` Bound -/

section TheoremA

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma exists_far_point {Z : Type*} [MetricSpace Z] {r : ℝ} (hcov : 2 ≤ cov Z r)
    (c : Z) : ∃ z : Z, r < dist z c := by
  have hlt : (1 : ℕ∞) < cov Z r := lt_of_lt_of_le (by decide) hcov
  obtain ⟨z, hz⟩ := exists_not_covered_of_lt_cov hlt {c} (by simp)
  exact ⟨z, hz c (Finset.mem_singleton_self c)⟩

private lemma nonempty_of_two_le_cov {Z : Type*} [MetricSpace Z] {r : ℝ} (hcov : 2 ≤ cov Z r) :
    Nonempty Z := by
  by_contra h
  have hemp : ∀ z : Z, ∃ c ∈ (∅ : Finset Z), dist z c ≤ r := fun z => (h ⟨z⟩).elim
  have h0 : cov Z r ≤ 0 := by simpa using cov_le_card hemp
  exact absurd (le_trans hcov h0) (by decide)

/-- Generalization of Lemma 3.5 of `arXiv:2611.15599`: for **all** metric spaces `X, Y` and
all `r : ℝ`, if `cov X r ≥ 2` and `cov Y r ≥ 2`, then `cov (X × Y, d₁) r ≥ 4`. -/
theorem cov_two_two_ge_four (r : ℝ) (hX : 2 ≤ cov X r) (hY : 2 ≤ cov Y r) :
    4 ≤ cov (SumProd X Y) r := by
  refine le_iInf₂ fun s hs => ?_
  by_contra hlt
  have hcard : s.card ≤ 3 := by
    have hlt' : (s.card : ℕ∞) < (4 : ℕ∞) := not_le.mp hlt
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
  obtain ⟨x₀⟩ := nonempty_of_two_le_cov hX
  obtain ⟨y₀⟩ := nonempty_of_two_le_cov hY
  have hs_ne : s.Nonempty := by
    obtain ⟨c, hc, _⟩ := hs ⟨x₀, y₀⟩
    exact ⟨c, hc⟩
  have hlen_pos : 0 < s.toList.length := by
    rw [Finset.length_toList]
    exact hs_ne.card_pos
  have hlen_le : s.toList.length ≤ 3 := by
    rw [Finset.length_toList]
    exact hcard
  let f : Fin 3 → SumProd X Y := fun i => s.toList[i.val % s.toList.length]'(Nat.mod_lt _ hlen_pos)
  have hcov_f : ∀ p : SumProd X Y, ∃ i : Fin 3, dist p (f i) ≤ r := by
    intro p
    obtain ⟨c, hc, hdc⟩ := hs p
    have hc_mem : c ∈ s.toList := Finset.mem_toList.mpr hc
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    have hk3 : k < 3 := lt_of_lt_of_le hk_lt hlen_le
    refine ⟨⟨k, hk3⟩, ?_⟩
    have hmod : k % s.toList.length = k := Nat.mod_eq_of_lt hk_lt
    change dist p (s.toList[k % s.toList.length]'(Nat.mod_lt _ hlen_pos)) ≤ r
    simp_rw [hmod]
    exact hdc
  -- For each i ∈ Fin 3, pick antipodes a i ∈ X and b i ∈ Y
  have ha : ∀ i : Fin 3, ∃ a : X, r < dist a (f i).fst := fun i => exists_far_point hX (f i).fst
  have hb : ∀ i : Fin 3, ∃ b : Y, r < dist b (f i).snd := fun i => exists_far_point hY (f i).snd
  choose a ha_far using ha
  choose b hb_far using hb
  let red (i j : Fin 3) : Prop := dist (f i).snd (f j).snd < dist (f i).fst (f j).fst
  let blue (i j : Fin 3) : Prop := dist (f i).fst (f j).fst < dist (f i).snd (f j).snd
  have hred_symm : ∀ i j, red i j → red j i := fun i j h => by
    simpa [red, dist_comm] using h
  have hblue_symm : ∀ i j, blue i j → blue j i := fun i j h => by
    simpa [blue, dist_comm] using h
  have hdisj : ∀ i j, ¬ (red i j ∧ blue i j) := fun i j ⟨hr, hb'⟩ => lt_asymm hr hb'
  have h_ex_red : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ red i j := by
    intro i
    obtain ⟨j, hj⟩ := hcov_f ⟨a i, (f i).snd⟩
    simp only [sumProd_dist_def] at hj
    have hne : j ≠ i := by
      intro hij
      subst hij
      have h0 : dist (f j).snd (f j).snd = 0 := dist_self _
      linarith [ha_far j]
    refine ⟨j, hne, ?_⟩
    have htri : dist (a i) (f i).fst ≤ dist (a i) (f j).fst + dist (f j).fst (f i).fst :=
      dist_triangle _ _ _
    rw [dist_comm (f j).fst (f i).fst] at htri
    linarith [ha_far i]
  have h_ex_blue : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ blue i j := by
    intro i
    obtain ⟨j, hj⟩ := hcov_f ⟨(f i).fst, b i⟩
    simp only [sumProd_dist_def] at hj
    have hne : j ≠ i := by
      intro hij
      subst hij
      have h0 : dist (f j).fst (f j).fst = 0 := dist_self _
      linarith [hb_far j]
    refine ⟨j, hne, ?_⟩
    have htri : dist (b i) (f i).snd ≤ dist (b i) (f j).snd + dist (f j).snd (f i).snd :=
      dist_triangle _ _ _
    rw [dist_comm (f j).snd (f i).snd] at htri
    linarith [hb_far i]
  obtain ⟨q0, hq0_ne, hq0⟩ := h_ex_red 0
  obtain ⟨p0, hp0_ne, hp0⟩ := h_ex_blue 0
  obtain ⟨q1, hq1_ne, hq1⟩ := h_ex_red 1
  obtain ⟨p1, hp1_ne, hp1⟩ := h_ex_blue 1
  obtain ⟨q2, hq2_ne, hq2⟩ := h_ex_red 2
  obtain ⟨p2, hp2_ne, hp2⟩ := h_ex_blue 2
  fin_cases q0 <;> fin_cases p0 <;> fin_cases q1 <;> fin_cases p1 <;> fin_cases q2 <;> fin_cases p2
  all_goals
    try exact absurd rfl hq0_ne
    try exact absurd rfl hp0_ne
    try exact absurd rfl hq1_ne
    try exact absurd rfl hp1_ne
    try exact absurd rfl hq2_ne
    try exact absurd rfl hp2_ne
    try exact hdisj 0 1 ⟨hq0, hp0⟩
    try exact hdisj 0 2 ⟨hq0, hp0⟩
    try exact hdisj 1 0 ⟨hq1, hp1⟩
    try exact hdisj 1 2 ⟨hq1, hp1⟩
    try exact hdisj 2 0 ⟨hq2, hp2⟩
    try exact hdisj 2 1 ⟨hq2, hp2⟩
    try exact hdisj 0 1 ⟨hq0, hblue_symm 1 0 hp1⟩
    try exact hdisj 0 1 ⟨hred_symm 1 0 hq1, hp0⟩
    try exact hdisj 0 2 ⟨hq0, hblue_symm 2 0 hp2⟩
    try exact hdisj 0 2 ⟨hred_symm 2 0 hq2, hp0⟩
    try exact hdisj 1 2 ⟨hq1, hblue_symm 2 1 hp2⟩
    try exact hdisj 1 2 ⟨hred_symm 2 1 hq2, hp1⟩

end TheoremA

/-! ## Theorem B: Minimal `4 × 7` Disproof of Conjecture 1.1 (`arXiv:2611.15599`) -/

section Counterexample

private def circleDistNat (L a b : ℕ) : ℕ :=
  let d := if a ≤ b then b - a else a - b
  min d (L - d)

private def x4Coords : Fin 4 → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 8

private def y7Coords : Fin 7 → ℕ
  | 0 => 3
  | 1 => 14
  | 2 => 8
  | 3 => 20
  | 4 => 15
  | 5 => 9
  | 6 => 0

private def dX4Nat (i j : Fin 4) : ℕ :=
  circleDistNat 12 (x4Coords i) (x4Coords j)

private def dY7Nat (i j : Fin 7) : ℕ :=
  circleDistNat 23 (y7Coords i) (y7Coords j)

private lemma dX4Nat_self (i : Fin 4) : dX4Nat i i = 0 := by
  fin_cases i <;> decide

private lemma dX4Nat_comm (i j : Fin 4) : dX4Nat i j = dX4Nat j i := by
  fin_cases i <;> fin_cases j <;> decide

private lemma dX4Nat_triangle (i j k : Fin 4) : dX4Nat i k ≤ dX4Nat i j + dX4Nat j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma dX4Nat_eq_zero {i j : Fin 4} (h : dX4Nat i j = 0) : i = j := by
  revert h
  fin_cases i <;> fin_cases j <;> decide

private lemma dY7Nat_self (i : Fin 7) : dY7Nat i i = 0 := by
  fin_cases i <;> decide

private lemma dY7Nat_comm (i j : Fin 7) : dY7Nat i j = dY7Nat j i := by
  fin_cases i <;> fin_cases j <;> decide

private lemma dY7Nat_triangle (i j k : Fin 7) : dY7Nat i k ≤ dY7Nat i j + dY7Nat j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma dY7Nat_eq_zero {i j : Fin 7} (h : dY7Nat i j = 0) : i = j := by
  revert h
  fin_cases i <;> fin_cases j <;> decide

/-- `X4 = {0, 2, 6, 8} ⊂ ℝ/12ℤ` as a `MetricSpace`. -/
@[ext]
structure X4 where
  val : Fin 4
deriving DecidableEq

instance : Nonempty X4 := ⟨⟨0⟩⟩

/-- `Y7 = {0, 3, 8, 9, 14, 15, 20} ⊂ ℝ/23ℤ` as a `MetricSpace`. -/
@[ext]
structure Y7 where
  val : Fin 7
deriving DecidableEq

instance : Nonempty Y7 := ⟨⟨0⟩⟩

instance : TopologicalSpace X4 := ⊥
instance : DiscreteTopology X4 := ⟨rfl⟩
instance : TopologicalSpace Y7 := ⊥
instance : DiscreteTopology Y7 := ⟨rfl⟩

noncomputable instance : MetricSpace X4 :=
  MetricSpace.ofDistTopology (fun a b => (dX4Nat a.val b.val : ℝ))
    (fun a => by simp [dX4Nat_self])
    (fun a b => by simp [dX4Nat_comm])
    (fun a b c => by exact_mod_cast dX4Nat_triangle a.val b.val c.val)
    (fun s => by
      simp only [isOpen_discrete, true_iff]
      intro a _
      refine ⟨1, one_pos, fun b hb => ?_⟩
      have h0 : dX4Nat a.val b.val = 0 := by
        have hlt : (dX4Nat a.val b.val : ℝ) < 1 := hb
        exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)
      obtain rfl : a = b := X4.ext (dX4Nat_eq_zero h0)
      assumption)
    (fun a b h => by
      have h0 : dX4Nat a.val b.val = 0 := by exact_mod_cast h
      exact X4.ext (dX4Nat_eq_zero h0))

noncomputable instance : MetricSpace Y7 :=
  MetricSpace.ofDistTopology (fun a b => (dY7Nat a.val b.val : ℝ))
    (fun a => by simp [dY7Nat_self])
    (fun a b => by simp [dY7Nat_comm])
    (fun a b c => by exact_mod_cast dY7Nat_triangle a.val b.val c.val)
    (fun s => by
      simp only [isOpen_discrete, true_iff]
      intro a _
      refine ⟨1, one_pos, fun b hb => ?_⟩
      have h0 : dY7Nat a.val b.val = 0 := by
        have hlt : (dY7Nat a.val b.val : ℝ) < 1 := hb
        exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)
      obtain rfl : a = b := Y7.ext (dY7Nat_eq_zero h0)
      assumption)
    (fun a b h => by
      have h0 : dY7Nat a.val b.val = 0 := by exact_mod_cast h
      exact Y7.ext (dY7Nat_eq_zero h0))

lemma x4_dist_eq (a b : X4) : dist a b = (dX4Nat a.val b.val : ℝ) := rfl
lemma y7_dist_eq (a b : Y7) : dist a b = (dY7Nat a.val b.val : ℝ) := rfl

lemma cov_X4_eq_two : cov X4 5 = 2 := by
  apply le_antisymm
  · refine le_trans (cov_le_card (s := {⟨0⟩, ⟨1⟩}) ?_) (by decide)
    intro x
    have hnat : ∃ c ∈ ({0, 1} : Finset (Fin 4)), dX4Nat x.val c ≤ 5 := by
      rcases x with ⟨i⟩; fin_cases i <;> decide
    rcases hnat with ⟨c, hc, hdc⟩
    refine ⟨⟨c⟩, ?_, ?_⟩
    · fin_cases c <;> simp_all
    · rw [x4_dist_eq]; exact_mod_cast hdc
  · refine le_iInf₂ fun s hs => ?_
    by_contra hlt
    have hcard : s.card ≤ 1 := by
      have hlt' : (s.card : ℕ∞) < (2 : ℕ∞) := not_le.mp hlt
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
    obtain ⟨c₀, hc₀⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
    have hall : ∀ i : Fin 4, dX4Nat i c₀.val ≤ 5 := by
      intro i
      obtain ⟨c, hc, hdc⟩ := hs ⟨i⟩
      have heq : c = c₀ := Finset.mem_singleton.mp (hc₀ hc)
      subst heq
      rw [x4_dist_eq] at hdc
      exact_mod_cast hdc
    rcases c₀ with ⟨j⟩
    have : ∃ i : Fin 4, 5 < dX4Nat i j := by fin_cases j <;> decide
    rcases this with ⟨i, hi⟩
    exact absurd (hall i) (not_le_of_gt hi)

lemma cov_Y7_eq_three : cov Y7 5 = 3 := by
  apply le_antisymm
  · refine le_trans (cov_le_card (s := {⟨0⟩, ⟨1⟩, ⟨3⟩}) ?_) (by decide)
    intro y
    have hnat : ∃ c ∈ ({0, 1, 3} : Finset (Fin 7)), dY7Nat y.val c ≤ 5 := by
      rcases y with ⟨i⟩; fin_cases i <;> decide
    rcases hnat with ⟨c, hc, hdc⟩
    refine ⟨⟨c⟩, ?_, ?_⟩
    · fin_cases c <;> simp_all
    · rw [y7_dist_eq]; exact_mod_cast hdc
  · refine le_iInf₂ fun s hs => ?_
    by_contra hlt
    have hcard : s.card ≤ 2 := by
      have hlt' : (s.card : ℕ∞) < (3 : ℕ∞) := not_le.mp hlt
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
    have hs_ne : s.Nonempty := by
      obtain ⟨c, hc, _⟩ := hs ⟨0⟩
      exact ⟨c, hc⟩
    have hlen_pos : 0 < s.toList.length := by rw [Finset.length_toList]; exact hs_ne.card_pos
    have hlen_le : s.toList.length ≤ 2 := by rw [Finset.length_toList]; exact hcard
    let c₀ : Y7 := s.toList[0]'(hlen_pos)
    let c₁ : Y7 := s.toList[1 % s.toList.length]'(Nat.mod_lt _ hlen_pos)
    have hmem : ∀ c ∈ s, c = c₀ ∨ c = c₁ := by
      intro c hc
      obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
      have hk2 : k < 2 := lt_of_lt_of_le hk_lt hlen_le
      interval_cases k
      · left; rfl
      · right
        have hmod : 1 % s.toList.length = 1 := Nat.mod_eq_of_lt hk_lt
        dsimp only [c₁]
        simp_rw [hmod]
    have hall : ∀ i : Fin 7, dY7Nat i c₀.val ≤ 5 ∨ dY7Nat i c₁.val ≤ 5 := by
      intro i
      obtain ⟨c, hc, hdc⟩ := hs ⟨i⟩
      rcases hmem c hc with rfl | rfl
      · left; rw [y7_dist_eq] at hdc; exact_mod_cast hdc
      · right; rw [y7_dist_eq] at hdc; exact_mod_cast hdc
    rcases c₀ with ⟨j₀⟩
    rcases c₁ with ⟨j₁⟩
    have : ∃ i : Fin 7, 5 < dY7Nat i j₀ ∧ 5 < dY7Nat i j₁ := by
      fin_cases j₀ <;> fin_cases j₁ <;> decide
    rcases this with ⟨i, hi₀, hi₁⟩
    rcases hall i with h | h
    · exact absurd h (not_le_of_gt hi₀)
    · exact absurd h (not_le_of_gt hi₁)

lemma cov_X4_Y7_le_five : cov (SumProd X4 Y7) 5 ≤ 5 := by
  let S : Finset (SumProd X4 Y7) :=
    {⟨⟨0⟩, ⟨0⟩⟩, ⟨⟨0⟩, ⟨1⟩⟩, ⟨⟨2⟩, ⟨2⟩⟩, ⟨⟨3⟩, ⟨3⟩⟩, ⟨⟨1⟩, ⟨4⟩⟩}
  have hcard : S.card ≤ 5 := by decide
  refine le_trans (cov_le_card (s := S) ?_) (Nat.cast_le.mpr hcard)
  intro ⟨⟨x⟩, ⟨y⟩⟩
  have hnat : ∃ p ∈ ([((0 : Fin 4), (0 : Fin 7)), (0, 1), (2, 2), (3, 3), (1, 4)]),
      dX4Nat x p.1 + dY7Nat y p.2 ≤ 5 := by
    fin_cases x <;> fin_cases y <;> decide
  rcases hnat with ⟨⟨cx, cy⟩, hp, hdist⟩
  refine ⟨⟨⟨cx⟩, ⟨cy⟩⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S]
  · change (dX4Nat x cx : ℝ) + (dY7Nat y cy : ℝ) ≤ 5
    exact_mod_cast hdist

/-- **Disproof of Conjecture 1.1 of `arXiv:2611.15599`:**
There exist finite metric spaces `X, Y` and `r > 0` such that
`cov (X × Y, d₁) r < cov X r * cov Y r`. -/
theorem not_cieliebak_covering_conjecture :
    ¬ (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (r : ℝ),
      0 < r → cov X r * cov Y r ≤ cov (SumProd X Y) r) := by
  intro h
  have h5 := h X4 Y7 5 (by norm_num)
  rw [cov_X4_eq_two, cov_Y7_eq_three] at h5
  have hle := le_trans h5 cov_X4_Y7_le_five
  exact absurd hle (by decide)

end Counterexample

end ProductMetricCovering
