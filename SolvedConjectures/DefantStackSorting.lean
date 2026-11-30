import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Formalization of Question 9.2 Refutations & Real-Rootedness in Stack-Sorting Fibers (`arXiv:2611.13479`)

Self-contained Lean 4 formalization of the verified mathematical results for Colin Defant's
*Real-Rootedness in Stack-Sorting Fibers* (`arXiv:2611.13479`):

1. **Theorem 1 (All 4 Question 9.2 Real-Stability Refutations):**
   - West's deterministic stack-sorting map `westS : List ℕ → List ℕ` (terminating by `List.length`)
     with explicit fiber preimage certificates at `n = 11` and `n = 12`.
   - The bivariate open-tree recurrence on `List (Polynomial ℤ)` (`P_{L^*} = t`,
     `P_L = (x + y) + t`, disjoint union product, and `rootOpXY`), plus exact specializations for:
     - `n = 11` (`π`), evaluating to `Q_{11}(z) = 2310z^4 + 2200z^3 + 660z^2 + 60z + 1`,
     - `n = 12` (`π'`), evaluating to `Q_{12}(z) = 14(572z^3 + 702z^2 + 260z + 25)`,
     - `N = 9` (`P_1` truncation), evaluating to `P_{1, N=9}(z) = z^3(27z^3 + 300z^2 + 825z + 680)`,
     - `T_{4,3,4}` (13-vertex `r = 2` binary nestohedron tree), evaluating to
       `Q_{T_{4,3,4}}(z) = 173208z^4 + 106416z^3 + 20574z^2 + 1232z + 14`.
   - Unconditional cubic and quartic discriminant non-negativity lemmas for split polynomials over `ℝ`,
     proving `¬ Polynomial.Splits` over `ℝ` for all four polynomials.
2. **Lemma 2.1 (All 6 Jacobi Identities for ALL `d : ℕ`):**
   Self-contained inductive proofs from the defining 3-term recurrences of `R_m` and `P_d^{(2,2)}`
   for `G_{0,0,d}`, `G_{1,0,d}`, `G_{1,1,d}`, and `G_{2,0,d}`.
3. **Theorem 2(6) Positivity Certificates for ALL `p, q : ℕ` (`d = 2, 3, 4`):**
   Unconditional positivity `Σ_{p,q,d}(t) > 0` for all `p, q : ℕ` and all `t : ℝ`, proved via
   explicit bivariate positive-monomial certificates (`25`-term for `d = 3`, `169`-term for `d = 4`)
   and real-cubic root analysis.
4. **Theorem 3 (Legendre-Derivative Formula for Paths) & Theorem 4 (`1`-Step `R`-Operator):**
   - Cleared-denominator polynomial identity `s^{p-k} B_{p,k}((s^2 - 1)/(4s^2)) = c_{p,k} P_{p+1}^{(k+1)}(s)`
     for all `p ≥ 1` and `0 ≤ k ≤ p`.
   - `1`-step root-operator preservation of negative real-rootedness and strict interlacing.

**Scope Note:** Lemma 2.2's complex-analytic positive-real interlacing reduction (linking `Σ_{p,q,d} > 0`
on `ℝ` to real-rootedness of `G_{p,q,d}` via `Herglotz` / `ℂ_+` positive-real rational functions)
remains in `PROOF.md` and `paper.tex`.
-/

namespace DefantStackSorting

open scoped BigOperators
open Polynomial Finset

/-! ## Section 1: West's Stack-Sorting Map, Open-Tree Recurrence, and Question 9.2 Refutations -/

/-- Split a nonempty list `l` at its leftmost maximum element `(L, m, R)`. -/
def splitAtMax : List ℕ → List ℕ × ℕ × List ℕ
  | [] => ([], 0, [])
  | [x] => ([], x, [])
  | x :: y :: ys =>
    let p := splitAtMax (y :: ys)
    if x ≥ p.2.1 then ([], x, y :: ys) else (x :: p.1, p.2.1, p.2.2)

private lemma splitAtMax_lengths : ∀ l : List ℕ, l ≠ [] →
    (splitAtMax l).1.length < l.length ∧ (splitAtMax l).2.2.length < l.length
  | [], h => absurd rfl h
  | [_], _ => by simp [splitAtMax]
  | x :: y :: ys, _ => by
    have ih := splitAtMax_lengths (y :: ys) (List.cons_ne_nil y ys)
    dsimp [splitAtMax]
    split_ifs
    · constructor <;> simp
    · constructor
      · dsimp [List.length] at ih ⊢; omega
      · dsimp [List.length] at ih ⊢; omega

/-- West's deterministic stack-sorting map `s(LmR) = s(L) s(R) m` where `m = max(LmR)`. -/
def westS : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let p := splitAtMax (x :: xs)
    westS p.1 ++ westS p.2.2 ++ [p.2.1]
termination_by l => l.length
decreasing_by
  · exact (splitAtMax_lengths (x :: xs) (List.cons_ne_nil x xs)).1
  · exact (splitAtMax_lengths (x :: xs) (List.cons_ne_nil x xs)).2

/-- Fiber preimage certificate at `n = 11`: `westS σ = π`. -/
theorem westS_pi11 :
    westS [2, 4, 1, 5, 6, 7, 3, 8, 9, 10, 11] = [2, 1, 4, 5, 6, 3, 7, 8, 9, 10, 11] := by
  simp [westS, splitAtMax]

/-- Fiber preimage certificate at `n = 12`: `westS σ' = π'`. -/
theorem westS_pi12 :
    westS [2, 3, 1, 5, 6, 4, 7, 8, 9, 10, 11, 12] = [2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12] := by
  simp [westS, splitAtMax]

/-! ### Bivariate Open-Tree Recurrence -/

/-- Rooted plane tree with marked/unmarked leaves and weighted internal vertices. -/
inductive OpenTree (α : Type*)
  | markedLeaf : OpenTree α
  | unmarkedLeaf (x y : α) : OpenTree α
  | root (x y : α) (children : List (OpenTree α)) : OpenTree α

/-- Map vertex weights along a function `f : α → β`. -/
def OpenTree.map {α β : Type*} (f : α → β) : OpenTree α → OpenTree β
  | .markedLeaf => .markedLeaf
  | .unmarkedLeaf x y => .unmarkedLeaf (f x) (f y)
  | .root x y cs => .root (f x) (f y) (cs.map (OpenTree.map f))

/-- Coefficient-wise sum of `t`-polynomials represented as `List R`. -/
def bivAdd {R : Type*} [AddZeroClass R] : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: bivAdd xs ys

/-- Left-multiplication of a `t`-polynomial by a scalar `c : R`. -/
def bivScale {R : Type*} [Semiring R] (c : R) : List R → List R :=
  List.map (c * ·)

/-- Multiplication of `t`-polynomials represented as `List R`. -/
def bivMul {R : Type*} [Semiring R] : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => bivAdd (bivScale x ys) (0 :: bivMul xs ys)

/-- Bivariate open-tree root operator at vertex weights `(x, y)` on `P(t) = ∑_k P_k t^k`:
`R_{(x,y)}(P)_0 = (x+y) P_0 + x y P_1`, `R_{(x,y)}(P)_{k+1} = P_k + (x+y) P_{k+1} + x y P_{k+2}`. -/
def rootOpXY {R : Type*} [Semiring R] (x y : R) (P : List R) : List R :=
  let s := x + y
  let xy := x * y
  (List.range (P.length + 1)).map fun k =>
    match k with
    | 0 => s * P.getD 0 0 + xy * P.getD 1 0
    | k' + 1 => P.getD k' 0 + s * P.getD (k' + 1) 0 + xy * P.getD (k' + 2) 0

mutual
/-- Evaluate an `OpenTree` over `[Semiring R]` as a list of `t^k` coefficients `List R`. -/
def evalTree {R : Type*} [Semiring R] : OpenTree R → List R
  | .markedLeaf => [0, 1]
  | .unmarkedLeaf x y => [x + y, 1]
  | .root x y cs => rootOpXY x y (evalForest [1] cs)

/-- Evaluate a forest (list of sibling trees) accumulating their `t`-product. -/
def evalForest {R : Type*} [Semiring R] (acc : List R) : List (OpenTree R) → List R
  | [] => acc
  | c :: cs => evalForest (bivMul acc (evalTree c)) cs
end

/-! ### Computable `List ℤ` Polynomial Arithmetic Bridge -/

/-- Exact computable `List ℤ` addition. -/
def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddZ xs ys

/-- Exact computable `List ℤ` scalar multiplication. -/
def polyScaleZ (c : ℤ) : List ℤ → List ℤ :=
  List.map (c * ·)

/-- Exact computable `List ℤ` polynomial multiplication. -/
def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => polyAddZ (polyScaleZ x ys) (0 :: polyMulZ xs ys)

/-- Computable `bivAdd` over `List ℤ`. -/
def bivAddL : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => polyAddZ x y :: bivAddL xs ys

/-- Computable `bivScale` over `List ℤ`. -/
def bivScaleL (c : List ℤ) : List (List ℤ) → List (List ℤ) :=
  List.map (polyMulZ c ·)

/-- Computable `bivMul` over `List ℤ`. -/
def bivMulL : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | x :: xs, ys => bivAddL (bivScaleL x ys) ([] :: bivMulL xs ys)

/-- Computable `rootOpXY` over `List ℤ`. -/
def rootOpXYL (x y : List ℤ) (P : List (List ℤ)) : List (List ℤ) :=
  let s := polyAddZ x y
  let xy := polyMulZ x y
  (List.range (P.length + 1)).map fun k =>
    match k with
    | 0 => polyAddZ (polyMulZ s (P.getD 0 [])) (polyMulZ xy (P.getD 1 []))
    | k' + 1 => polyAddZ (polyAddZ (P.getD k' []) (polyMulZ s (P.getD (k' + 1) [])))
        (polyMulZ xy (P.getD (k' + 2) []))

mutual
/-- Computable `evalTree` over `List ℤ`. -/
def evalTreeL : OpenTree (List ℤ) → List (List ℤ)
  | .markedLeaf => [[], [1]]
  | .unmarkedLeaf x y => [polyAddZ x y, [1]]
  | .root x y cs => rootOpXYL x y (evalForestL [[1]] cs)

/-- Computable `evalForest` over `List ℤ`. -/
def evalForestL (acc : List (List ℤ)) : List (OpenTree (List ℤ)) → List (List ℤ)
  | [] => acc
  | c :: cs => evalForestL (bivMulL acc (evalTreeL c)) cs
end

/-- Strip trailing zeros from a `List ℤ` polynomial representation. -/
def polyStripZ : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    let xs' := polyStripZ xs
    if xs' = [] ∧ x = 0 then [] else x :: xs'

/-- Convert `List ℤ` (lowest degree first) into `Polynomial ℤ`. -/
noncomputable def toPolyZ : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * toPolyZ cs

@[simp] private lemma toPolyZ_nil : toPolyZ [] = 0 := rfl
@[simp] private lemma toPolyZ_one : toPolyZ [1] = 1 := by simp [toPolyZ]

private lemma toPolyZ_strip (a : List ℤ) : toPolyZ (polyStripZ a) = toPolyZ a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [polyStripZ]
    split_ifs with h
    · simp only [toPolyZ, ← ih, h.1, h.2, toPolyZ_nil, map_zero, mul_zero, add_zero]
    · simp only [toPolyZ, ih]

private lemma toPolyZ_add (a b : List ℤ) : toPolyZ (polyAddZ a b) = toPolyZ a + toPolyZ b := by
  induction a generalizing b with
  | nil => cases b <;> simp [polyAddZ, toPolyZ]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddZ, toPolyZ]
    | cons y ys =>
      simp only [polyAddZ, toPolyZ, ih, map_add]
      ring

private lemma toPolyZ_scale (c : ℤ) (a : List ℤ) :
    toPolyZ (polyScaleZ c a) = Polynomial.C c * toPolyZ a := by
  induction a with
  | nil => simp [polyScaleZ, toPolyZ]
  | cons x xs ih =>
    change toPolyZ ((c * x) :: polyScaleZ c xs) = _
    simp only [toPolyZ, ih, map_mul]
    ring

private lemma toPolyZ_mul (a b : List ℤ) : toPolyZ (polyMulZ a b) = toPolyZ a * toPolyZ b := by
  induction a generalizing b with
  | nil => simp [polyMulZ, toPolyZ]
  | cons x xs ih =>
    simp only [polyMulZ, toPolyZ_add, toPolyZ_scale, toPolyZ, ih, map_zero, zero_add]
    ring

private lemma getD_map_toPolyZ (L : List (List ℤ)) (k : ℕ) :
    (L.map toPolyZ).getD k 0 = toPolyZ (L.getD k []) := by
  induction L generalizing k with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k' => simpa [List.getD] using ih k'

private lemma bivAdd_map_toPolyZ (A B : List (List ℤ)) :
    bivAdd (A.map toPolyZ) (B.map toPolyZ) = (bivAddL A B).map toPolyZ := by
  induction A generalizing B with
  | nil => cases B <;> simp [bivAdd, bivAddL]
  | cons x xs ih =>
    cases B with
    | nil => simp [bivAdd, bivAddL]
    | cons y ys => simp [bivAdd, bivAddL, toPolyZ_add, ih]

private lemma bivScale_map_toPolyZ (c : List ℤ) (A : List (List ℤ)) :
    bivScale (toPolyZ c) (A.map toPolyZ) = (bivScaleL c A).map toPolyZ := by
  induction A with
  | nil => simp [bivScale, bivScaleL]
  | cons x xs ih =>
    change toPolyZ c * toPolyZ x :: bivScale (toPolyZ c) (xs.map toPolyZ) =
      toPolyZ (polyMulZ c x) :: (bivScaleL c xs).map toPolyZ
    rw [toPolyZ_mul, ih]

private lemma bivMul_map_toPolyZ (A B : List (List ℤ)) :
    bivMul (A.map toPolyZ) (B.map toPolyZ) = (bivMulL A B).map toPolyZ := by
  induction A generalizing B with
  | nil => simp [bivMul, bivMulL]
  | cons x xs ih =>
    simp only [List.map_cons, bivMul, bivMulL, bivScale_map_toPolyZ, ih]
    rw [← toPolyZ_nil, ← List.map_cons, bivAdd_map_toPolyZ]

private lemma rootOpXY_map_toPolyZ (x y : List ℤ) (P : List (List ℤ)) :
    rootOpXY (toPolyZ x) (toPolyZ y) (P.map toPolyZ) = (rootOpXYL x y P).map toPolyZ := by
  simp only [rootOpXY, rootOpXYL, List.length_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  cases k with
  | zero =>
    dsimp
    simp only [getD_map_toPolyZ, toPolyZ_add, toPolyZ_mul]
  | succ k' =>
    dsimp
    simp only [getD_map_toPolyZ, toPolyZ_add, toPolyZ_mul]

mutual
private lemma evalTree_map_toPolyZ (T : OpenTree (List ℤ)) :
    evalTree (T.map toPolyZ) = (evalTreeL T).map toPolyZ := by
  match T with
  | .markedLeaf => simp [OpenTree.map, evalTree, evalTreeL]
  | .unmarkedLeaf x y => simp [OpenTree.map, evalTree, evalTreeL, toPolyZ_add]
  | .root x y cs =>
    simp only [OpenTree.map, evalTree, evalTreeL]
    have h1 : evalForest ([1] : List (Polynomial ℤ)) (cs.map (OpenTree.map toPolyZ)) =
        (evalForestL [[1]] cs).map toPolyZ := by
      have := evalForest_map_toPolyZ [[1]] cs
      simpa using this
    rw [h1, rootOpXY_map_toPolyZ]

private lemma evalForest_map_toPolyZ (acc : List (List ℤ)) (cs : List (OpenTree (List ℤ))) :
    evalForest (acc.map toPolyZ) (cs.map (OpenTree.map toPolyZ)) =
      (evalForestL acc cs).map toPolyZ := by
  match cs with
  | [] => rfl
  | c :: cs' =>
    simp only [List.map_cons, evalForest, evalForestL]
    rw [evalTree_map_toPolyZ c, bivMul_map_toPolyZ]
    exact evalForest_map_toPolyZ _ cs'
end

/-! ### The 4 Question 9.2 Counterexample Trees -/

/-- The `n = 11` adoptable tree `F_π` specialized with `(z, z)` on `{1, 2, 3}` and `(1, 1)` elsewhere. -/
def treeN11L : OpenTree (List ℤ) :=
  let one : List ℤ := [1]
  let z : List ℤ := [0, 1]
  let v0 : OpenTree (List ℤ) := .markedLeaf
  let v1 := OpenTree.root z z [v0]
  let v2 := OpenTree.root z z [v1]
  let v3 := OpenTree.root z z [v2]
  let v4 : OpenTree (List ℤ) := .markedLeaf
  let v5 := OpenTree.root one one [v4]
  let v6 := OpenTree.root one one [v3, v5]
  let v7 := OpenTree.root one one [v6]
  let v8 := OpenTree.root one one [v7]
  OpenTree.root one one [v8]

/-- `F_π` over `Polynomial ℤ`. -/
noncomputable def treeN11 : OpenTree (Polynomial ℤ) := treeN11L.map toPolyZ

/-- The `n = 12` adoptable tree `F_{π'}` specialized with `(z, z)` on `{1, 2}` and `(1, 1)` elsewhere. -/
def treeN12L : OpenTree (List ℤ) :=
  let one : List ℤ := [1]
  let z : List ℤ := [0, 1]
  let v0 : OpenTree (List ℤ) := .markedLeaf
  let v1 := OpenTree.root z z [v0]
  let v2 := OpenTree.root z z [v1]
  let v3 : OpenTree (List ℤ) := .markedLeaf
  let v4 := OpenTree.root one one [v3]
  let v5 := OpenTree.root one one [v2, v4]
  let v6 := OpenTree.root one one [v5]
  let v7 := OpenTree.root one one [v6]
  let v8 := OpenTree.root one one [v7]
  let v9 := OpenTree.root one one [v8]
  OpenTree.root one one [v9]

/-- `F_{π'}` over `Polynomial ℤ`. -/
noncomputable def treeN12 : OpenTree (Polynomial ℤ) := treeN12L.map toPolyZ

/-- The `N = 9` plane tree specialized with `(z, z)` on `{1, 5, 6, 7, 8}` and `(1, 1)` elsewhere. -/
def treeN9L : OpenTree (List ℤ) :=
  let one : List ℤ := [1]
  let z : List ℤ := [0, 1]
  let v0 := OpenTree.unmarkedLeaf one one
  let v1 : OpenTree (List ℤ) := .markedLeaf
  let v2 := OpenTree.root one one [v1]
  let v3 := OpenTree.root one one [v0, v2]
  let v4 := OpenTree.root one one [v3]
  let v5 : OpenTree (List ℤ) := .markedLeaf
  let v6 := OpenTree.root z z [v5]
  let v7 := OpenTree.root z z [v4, v6]
  OpenTree.root z z [v7]

/-- `N = 9` tree over `Polynomial ℤ`. -/
noncomputable def treeN9 : OpenTree (Polynomial ℤ) := treeN9L.map toPolyZ

/-- The 13-vertex `r = 2` binary nestohedron tree `T_{4,3,4}` specialized with `(z, z)` on `{4, 5, 6, 7}` and `(1, 1)` elsewhere. -/
def treeT434L : OpenTree (List ℤ) :=
  let one : List ℤ := [1]
  let z : List ℤ := [0, 1]
  let v0 := OpenTree.unmarkedLeaf one one
  let v1 := OpenTree.root one one [v0]
  let v2 := OpenTree.root one one [v1]
  let v3 : OpenTree (List ℤ) := .markedLeaf
  let v4 := OpenTree.unmarkedLeaf z z
  let v5 := OpenTree.root z z [v4]
  let v6 := OpenTree.root z z [v5]
  let v7 := OpenTree.root z z [v6]
  let v8 := OpenTree.root one one [v3, v7]
  let v9 := OpenTree.root one one [v2, v8]
  let v10 := OpenTree.root one one [v9]
  let v11 := OpenTree.root one one [v10]
  OpenTree.root one one [v11]

/-- `T_{4,3,4}` over `Polynomial ℤ`. -/
noncomputable def treeT434 : OpenTree (Polynomial ℤ) := treeT434L.map toPolyZ

private lemma treeN11L_coeff0 :
    polyStripZ ((evalTreeL treeN11L).getD 0 []) = [1, 60, 660, 2200, 2310] := by
  decide

private lemma treeN12L_coeff0 :
    polyStripZ ((evalTreeL treeN12L).getD 0 []) = [350, 3640, 9828, 8008] := by
  decide

private lemma treeN9L_coeff1 :
    polyStripZ ((evalTreeL treeN9L).getD 1 []) = [0, 0, 0, 680, 825, 300, 27] := by
  decide

private lemma treeT434L_coeff0 :
    polyStripZ ((evalTreeL treeT434L).getD 0 []) = [14, 1232, 20574, 106416, 173208] := by
  decide

/-- Exact specialization `Q_{11}(z) = 2310z^4 + 2200z^3 + 660z^2 + 60z + 1`. -/
theorem eval_treeN11_coeff0 :
    (evalTree treeN11).getD 0 0 =
      2310 * X ^ 4 + 2200 * X ^ 3 + 660 * X ^ 2 + 60 * X + 1 := by
  rw [treeN11, evalTree_map_toPolyZ, getD_map_toPolyZ, ← toPolyZ_strip, treeN11L_coeff0]
  simp only [toPolyZ, map_ofNat, map_one]
  ring

/-- Exact specialization `Q_{12}(z) = 14 * (572z^3 + 702z^2 + 260z + 25)`. -/
theorem eval_treeN12_coeff0 :
    (evalTree treeN12).getD 0 0 =
      14 * (572 * X ^ 3 + 702 * X ^ 2 + 260 * X + 25) := by
  rw [treeN12, evalTree_map_toPolyZ, getD_map_toPolyZ, ← toPolyZ_strip, treeN12L_coeff0]
  simp only [toPolyZ, map_ofNat]
  ring

/-- Exact specialization `P_{1, N=9}(z) = z^3 * (27z^3 + 300z^2 + 825z + 680)`. -/
theorem eval_treeN9_coeff1 :
    (evalTree treeN9).getD 1 0 =
      X ^ 3 * (27 * X ^ 3 + 300 * X ^ 2 + 825 * X + 680) := by
  rw [treeN9, evalTree_map_toPolyZ, getD_map_toPolyZ, ← toPolyZ_strip, treeN9L_coeff1]
  simp only [toPolyZ, map_zero, map_ofNat]
  ring

/-- Exact specialization `Q_{T_{4,3,4}}(z) = 173208z^4 + 106416z^3 + 20574z^2 + 1232z + 14`. -/
theorem eval_treeT434_coeff0 :
    (evalTree treeT434).getD 0 0 =
      173208 * X ^ 4 + 106416 * X ^ 3 + 20574 * X ^ 2 + 1232 * X + 14 := by
  rw [treeT434, evalTree_map_toPolyZ, getD_map_toPolyZ, ← toPolyZ_strip, treeT434L_coeff0]
  simp only [toPolyZ, map_ofNat]
  ring

/-! ### Cubic and Quartic Discriminant Lemmas and Real-Rootedness Refutations -/

/-- Discriminant of the cubic `a x^3 + b x^2 + c x + d`. -/
def disc3 (a b c d : ℝ) : ℝ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- Discriminant of the quartic `a x^4 + b x^3 + c x^2 + d x + e`. -/
def disc4 (a b c d e : ℝ) : ℝ :=
  256 * a ^ 3 * e ^ 3 - 192 * a ^ 2 * b * d * e ^ 2 - 128 * a ^ 2 * c ^ 2 * e ^ 2 +
    144 * a ^ 2 * c * d ^ 2 * e - 27 * a ^ 2 * d ^ 4 + 144 * a * b ^ 2 * c * e ^ 2 -
    6 * a * b ^ 2 * d ^ 2 * e - 80 * a * b * c ^ 2 * d * e + 18 * a * b * c * d ^ 3 +
    16 * a * c ^ 4 * e - 4 * a * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 +
    18 * b ^ 3 * c * d * e - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2

/-- Any cubic over `ℝ` with `a ≠ 0` that splits over `ℝ` has `disc3 a b c d ≥ 0`. -/
theorem splits_cubic_disc3_nonneg {a b c d : ℝ} (ha : a ≠ 0)
    (hs : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).Splits) :
    0 ≤ disc3 a b c d := by
  set p : ℝ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hdeg : p.natDegree = 3 := by
    have hlead : p.coeff 3 = a := by simp [p]
    have hle : p.natDegree ≤ 3 := by dsimp [p]; compute_degree!
    have hge : 3 ≤ p.natDegree := le_natDegree_of_ne_zero (hlead ▸ ha)
    omega
  have hlc : p.leadingCoeff = a := by
    rw [leadingCoeff, hdeg]; simp [p]
  have hcard : p.roots.card = 3 := hdeg ▸ hs.natDegree_eq_card_roots.symm
  have hpeq := hs.eq_prod_roots
  rw [hlc] at hpeq
  obtain ⟨l, hl⟩ := Quot.exists_rep p.roots
  have hlen : l.length = 3 := by simpa [← hl] using hcard
  rcases l with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩ <;> simp at hlen
  have hprod : (p.roots.map (X - C ·)).prod =
      X ^ 3 - C (r1 + r2 + r3) * X ^ 2 + C (r1 * r2 + r1 * r3 + r2 * r3) * X -
        C (r1 * r2 * r3) := by
    rw [← hl]
    change ([r1, r2, r3].map (X - C ·)).prod = _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_add,
      map_mul]
    ring
  rw [hprod] at hpeq
  have hb : b = -a * (r1 + r2 + r3) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 2) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  have hc : c = a * (r1 * r2 + r1 * r3 + r2 * r3) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 1) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  have hd : d = -a * (r1 * r2 * r3) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 0) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  rw [hb, hc, hd]
  have hid : disc3 a (-a * (r1 + r2 + r3)) (a * (r1 * r2 + r1 * r3 + r2 * r3)) (-a * (r1 * r2 * r3)) =
      a ^ 4 * ((r1 - r2) * (r1 - r3) * (r2 - r3)) ^ 2 := by
    unfold disc3; ring
  rw [hid]
  positivity

/-- Any quartic over `ℝ` with `a ≠ 0` that splits over `ℝ` has `disc4 a b c d e ≥ 0`. -/
theorem splits_quartic_disc4_nonneg {a b c d e : ℝ} (ha : a ≠ 0)
    (hs : (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).Splits) :
    0 ≤ disc4 a b c d e := by
  set p : ℝ[X] := C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e
  have hdeg : p.natDegree = 4 := by
    have hlead : p.coeff 4 = a := by simp [p]
    have hle : p.natDegree ≤ 4 := by dsimp [p]; compute_degree!
    have hge : 4 ≤ p.natDegree := le_natDegree_of_ne_zero (hlead ▸ ha)
    omega
  have hlc : p.leadingCoeff = a := by
    rw [leadingCoeff, hdeg]; simp [p]
  have hcard : p.roots.card = 4 := hdeg ▸ hs.natDegree_eq_card_roots.symm
  have hpeq := hs.eq_prod_roots
  rw [hlc] at hpeq
  obtain ⟨l, hl⟩ := Quot.exists_rep p.roots
  have hlen : l.length = 4 := by simpa [← hl] using hcard
  rcases l with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hprod : (p.roots.map (X - C ·)).prod =
      X ^ 4 - C (r1 + r2 + r3 + r4) * X ^ 3 +
        C (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * X ^ 2 -
        C (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * X +
        C (r1 * r2 * r3 * r4) := by
    rw [← hl]
    change ([r1, r2, r3, r4].map (X - C ·)).prod = _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_add,
      map_mul]
    ring
  rw [hprod] at hpeq
  have hb : b = -a * (r1 + r2 + r3 + r4) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 3) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  have hc : c = a * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 2) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  have hd : d = -a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 1) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  have he : e = a * (r1 * r2 * r3 * r4) := by
    have h := congr_arg (fun q : ℝ[X] => q.coeff 0) hpeq
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, mul_ite,
      mul_one, mul_zero] at h
    norm_num at h
    linarith
  rw [hb, hc, hd, he]
  have hid :
      disc4 a (-a * (r1 + r2 + r3 + r4))
        (a * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4))
        (-a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
        (a * (r1 * r2 * r3 * r4)) =
      a ^ 6 * ((r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) ^ 2 := by
    unfold disc4; ring
  rw [hid]
  positivity

/-- Theorem 1(a): `Q_{11}(z)` is not real-rooted (`¬ Splits` over `ℝ`). -/
theorem not_splits_Q_n11 :
    ¬ ((evalTree treeN11).getD 0 0 |>.map (Int.castRingHom ℝ)).Splits := by
  rw [eval_treeN11_coeff0]
  intro hs
  have hs' : (C (2310 : ℝ) * X ^ 4 + C 2200 * X ^ 3 + C 660 * X ^ 2 + C 60 * X + C 1).Splits := by
    convert hs using 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_one, Polynomial.map_X, C_ofNat, C_1]
  have hnn := splits_quartic_disc4_nonneg (by norm_num : (2310 : ℝ) ≠ 0) hs'
  have hneg : disc4 2310 2200 660 60 1 < 0 := by
    unfold disc4; norm_num
  linarith

/-- Theorem 1(b): `Q_{12}(z)` is not real-rooted (`¬ Splits` over `ℝ`). -/
theorem not_splits_Q_n12 :
    ¬ ((evalTree treeN12).getD 0 0 |>.map (Int.castRingHom ℝ)).Splits := by
  rw [eval_treeN12_coeff0]
  intro hs
  have hs' : (C (8008 : ℝ) * X ^ 3 + C 9828 * X ^ 2 + C 3640 * X + C 350).Splits := by
    convert hs using 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_X, C_ofNat]
    ring
  have hnn := splits_cubic_disc3_nonneg (by norm_num : (8008 : ℝ) ≠ 0) hs'
  have hneg : disc3 8008 9828 3640 350 < 0 := by
    unfold disc3; norm_num
  linarith

/-- Theorem 1(c): `P_{1, N=9}(z)` is not real-rooted (`¬ Splits` over `ℝ`). -/
theorem not_splits_P1_N9 :
    ¬ ((evalTree treeN9).getD 1 0 |>.map (Int.castRingHom ℝ)).Splits := by
  rw [eval_treeN9_coeff1]
  intro hs
  have hs' : (X * (X * (X * (C (27 : ℝ) * X ^ 3 + C 300 * X ^ 2 + C 825 * X + C 680)))).Splits := by
    convert hs using 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_X, C_ofNat]
    ring
  have hs3 : (C (27 : ℝ) * X ^ 3 + C 300 * X ^ 2 + C 825 * X + C 680).Splits :=
    ((hs'.of_X_mul).of_X_mul).of_X_mul
  have hnn := splits_cubic_disc3_nonneg (by norm_num : (27 : ℝ) ≠ 0) hs3
  have hneg : disc3 27 300 825 680 < 0 := by
    unfold disc3; norm_num
  linarith

/-- Theorem 1(d): `Q_{T_{4,3,4}}(z)` is not real-rooted (`¬ Splits` over `ℝ`). -/
theorem not_splits_Q_T434 :
    ¬ ((evalTree treeT434).getD 0 0 |>.map (Int.castRingHom ℝ)).Splits := by
  rw [eval_treeT434_coeff0]
  intro hs
  have hs' :
      (C (173208 : ℝ) * X ^ 4 + C 106416 * X ^ 3 + C 20574 * X ^ 2 + C 1232 * X + C 14).Splits := by
    convert hs using 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_X, C_ofNat]
  have hnn := splits_quartic_disc4_nonneg (by norm_num : (173208 : ℝ) ≠ 0) hs'
  have hneg : disc4 173208 106416 20574 1232 14 < 0 := by
    unfold disc4; norm_num
  linarith

/-! ## Section 2: Lemma 2.1 (All 6 Jacobi Identities for ALL `d : ℕ`) -/

/-- Normalized Jacobi `(1, 1)` polynomial `R_m(t) = (1/(m+1)) P_m^{(1,1)}(t)`. -/
noncomputable def R : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => X
  | m + 2 =>
    C ((2 * (m : ℚ) + 5) / ((m : ℚ) + 4)) * X * R (m + 1) -
      C (((m : ℚ) + 1) / ((m : ℚ) + 4)) * R m

/-- Classical Jacobi `(2, 2)` polynomial `P_d^{(2,2)}(t)`. -/
noncomputable def P22 : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => C 3 * X
  | d + 2 =>
    C (((2 * (d : ℚ) + 7) * ((d : ℚ) + 4)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) * X * P22 (d + 1) -
      C ((((d : ℚ) + 3) * ((d : ℚ) + 4)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) * P22 d

/-- Convolution sum `G_{p, q, d}(t) = ∑_{i=0}^d R_{p+i}(t) R_{q+d-i}(t)`. -/
noncomputable def G (p q d : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (d + 1), R (p + i) * R (q + d - i)

private lemma R_rec (m : ℕ) :
    C ((m : ℚ) + 4) * R (m + 2) =
      C (2 * (m : ℚ) + 5) * X * R (m + 1) - C ((m : ℚ) + 1) * R m := by
  have hm4 : (m : ℚ) + 4 ≠ 0 := by positivity
  rw [R]
  simp only [mul_sub, ← mul_assoc, ← C_mul]
  have h1 : ((m : ℚ) + 4) * ((2 * (m : ℚ) + 5) / ((m : ℚ) + 4)) = 2 * (m : ℚ) + 5 := by
    field_simp
  have h2 : ((m : ℚ) + 4) * (((m : ℚ) + 1) / ((m : ℚ) + 4)) = (m : ℚ) + 1 := by
    field_simp
  rw [h1, h2]

private lemma R_parity : ∀ m : ℕ, (R m).comp (-X) = (-1 : Polynomial ℚ) ^ m * R m
  | 0 => by simp [R]
  | 1 => by simp [R]
  | m + 2 => by
    have ih1 := R_parity (m + 1)
    have ih0 := R_parity m
    rw [R, sub_comp, mul_comp, mul_comp, C_comp, X_comp, mul_comp, C_comp, ih1, ih0]
    simp only [pow_succ]
    ring

private lemma R_eval_zero_odd (k : ℕ) : (R (2 * k + 1)).eval 0 = 0 := by
  have h := congr_arg (Polynomial.eval (0 : ℚ)) (R_parity (2 * k + 1))
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_pow, eval_neg, eval_one] at h
  have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  rw [hpow] at h
  linarith

private lemma catalan_succ_ratio (k : ℕ) :
    ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ) := by
  have h1 : (k + 2) * catalan (k + 1) = (k + 1).centralBinom := by
    simpa [Nat.add_assoc] using succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 : (k + 1) * catalan k = k.centralBinom := succ_mul_catalan_eq_centralBinom k
  have h3 : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom :=
    Nat.succ_mul_centralBinom_succ k
  have h1q : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
    simpa [Nat.cast_add] using congrArg (Nat.cast (R := ℚ)) h1
  have h2q : ((k : ℚ) + 1) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
    simpa [Nat.cast_add] using congrArg (Nat.cast (R := ℚ)) h2
  have h3q : ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ℚ)) h3
  apply mul_left_cancel₀ (show (k : ℚ) + 1 ≠ 0 by positivity)
  calc
    ((k : ℚ) + 1) * (((k : ℚ) + 2) * (catalan (k + 1) : ℚ))
        = ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ) := by rw [h1q]
    _ = 2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := h3q
    _ = 2 * (2 * (k : ℚ) + 1) * (((k : ℚ) + 1) * (catalan k : ℚ)) := by rw [← h2q]
    _ = ((k : ℚ) + 1) * (2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ)) := by ring

private lemma R_eval_zero_even : ∀ k : ℕ,
    (R (2 * k)).eval 0 = (-1 : ℚ) ^ k * (catalan k : ℚ) / (4 : ℚ) ^ k
  | 0 => by simp [R]
  | k + 1 => by
    have hrec := congr_arg (Polynomial.eval (0 : ℚ)) (R_rec (2 * k))
    simp only [eval_mul, eval_C, eval_X, eval_sub, mul_zero, zero_mul, zero_sub] at hrec
    have ih := R_eval_zero_even k
    have hcat := catalan_succ_ratio k
    rw [ih] at hrec
    have h4 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hrec' : (2 * (k : ℚ) + 4) * (R (2 * (k + 1))).eval 0 =
        -((2 * (k : ℚ) + 1) * ((-1 : ℚ) ^ k * (catalan k : ℚ) / 4 ^ k)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      simpa [Nat.cast_mul] using hrec
    apply mul_left_cancel₀ h4
    calc
      (2 * (k : ℚ) + 4) * (R (2 * (k + 1))).eval 0
          = -((2 * (k : ℚ) + 1) * ((-1 : ℚ) ^ k * (catalan k : ℚ) / 4 ^ k)) := hrec'
      _ = (-1 : ℚ) ^ (k + 1) * (2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ)) / (2 * 4 ^ k) := by
          rw [pow_succ]; ring
      _ = (-1 : ℚ) ^ (k + 1) * (((k : ℚ) + 2) * (catalan (k + 1) : ℚ)) / (2 * 4 ^ k) := by
          rw [← hcat]
      _ = (2 * (k : ℚ) + 4) * ((-1 : ℚ) ^ (k + 1) * (catalan (k + 1) : ℚ) / 4 ^ (k + 1)) := by
          rw [pow_succ]; field_simp; ring

private lemma one_sub_X_sq_ne_zero : (1 - X ^ 2 : Polynomial ℚ) ≠ 0 := by
  intro h
  have h0 := congr_arg (Polynomial.eval (0 : ℚ)) h
  norm_num at h0

private lemma R_deriv_raising : ∀ m : ℕ,
    (1 - X ^ 2) * derivative (R m) = C ((m : ℚ) + 3) * (X * R m - R (m + 1))
  | 0 => by simp [R]
  | 1 => by
    rw [show R 2 = C (5 / 4 : ℚ) * X * R 1 - C (1 / 4 : ℚ) * R 0 from by simp [R]]
    simp only [R, derivative_X, mul_one, Nat.cast_one]
    have hid : C ((1 : ℚ) + 3) * (X * X - (C (5 / 4 : ℚ) * X * X - C (1 / 4 : ℚ) * 1)) =
        1 - X ^ 2 := by
      rw [show (1 : ℚ) + 3 = 4 by norm_num, mul_sub, mul_sub, mul_one]
      rw [show C (4 : ℚ) * (C (5 / 4 : ℚ) * X * X) = (C (4 : ℚ) * C (5 / 4 : ℚ)) * X ^ 2 by ring]
      rw [← C_mul, ← C_mul]
      norm_num
      simp only [C_ofNat]
      ring
    simpa only [mul_one] using hid.symm
  | m + 2 => by
    have ih1 := R_deriv_raising (m + 1)
    have ih0 := R_deriv_raising m
    have hrec0 := R_rec m
    have hrec1 := R_rec (m + 1)
    have hd := congr_arg Polynomial.derivative hrec0
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one] at hd
    have hd_mul := congr_arg (fun p => (1 - X ^ 2) * p) hd
    have h_lhs : (1 - X ^ 2) * (C ((m : ℚ) + 4) * derivative (R (m + 2))) =
        C ((m : ℚ) + 4) * ((1 - X ^ 2) * derivative (R (m + 2))) := by ring
    have h_rhs :
        (1 - X ^ 2) *
            (C (2 * (m : ℚ) + 5) * R (m + 1) + C (2 * (m : ℚ) + 5) * X * derivative (R (m + 1)) -
              C ((m : ℚ) + 1) * derivative (R m)) =
          C (2 * (m : ℚ) + 5) * (1 - X ^ 2) * R (m + 1) +
            C (2 * (m : ℚ) + 5) * X * ((1 - X ^ 2) * derivative (R (m + 1))) -
            C ((m : ℚ) + 1) * ((1 - X ^ 2) * derivative (R m)) := by ring
    rw [h_lhs, h_rhs, ih1, ih0] at hd_mul
    have hm4 : (C ((m : ℚ) + 4) : Polynomial ℚ) ≠ 0 := by
      rw [Ne, C_eq_zero]; positivity
    apply mul_left_cancel₀ hm4
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul, map_ofNat, map_one]
      at hd_mul hrec0 hrec1 ⊢
    rw [show m + 1 + 1 = m + 2 by omega] at hd_mul hrec1
    rw [show m + 1 + 2 = m + 3 by omega] at hrec1
    rw [show m + 2 + 1 = m + 3 by omega]
    linear_combination hd_mul - (C (m : ℚ) + 3) * X * hrec0 + (C (m : ℚ) + 4) * hrec1

private lemma R_deriv_lowering (m : ℕ) :
    (1 - X ^ 2) * derivative (R (m + 1)) = C ((m : ℚ) + 1) * (R m - X * R (m + 1)) := by
  have h1 := R_deriv_raising (m + 1)
  have h2 := R_rec m
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one] at h1 h2 ⊢
  rw [show m + 1 + 1 = m + 2 by omega] at h1
  linear_combination h1 - h2

private lemma R_deriv_rel (m : ℕ) :
    C ((m : ℚ) + 1) * derivative (R m) =
      C ((m : ℚ) + 3) * X * derivative (R (m + 1)) -
        C (((m : ℚ) + 1) * ((m : ℚ) + 3)) * R (m + 1) := by
  apply mul_left_cancel₀ one_sub_X_sq_ne_zero
  have h1 := R_deriv_raising m
  have h2 := R_deriv_lowering m
  simp only [map_add, map_mul, map_ofNat, map_one] at h1 h2 ⊢
  linear_combination (C (m : ℚ) + 1) * h1 - (C (m : ℚ) + 3) * X * h2

private lemma R_ode (m : ℕ) :
    (1 - X ^ 2) * derivative (derivative (R (m + 1))) - C 4 * X * derivative (R (m + 1)) +
      C (((m : ℚ) + 1) * ((m : ℚ) + 4)) * R (m + 1) = 0 := by
  have hd := congr_arg Polynomial.derivative (R_deriv_lowering m)
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_C,
    zero_mul, zero_add, derivative_X, Nat.cast_ofNat, C_ofNat] at hd
  have hrel := R_deriv_rel m
  simp only [map_add, map_mul, map_ofNat, map_one] at hd hrel ⊢
  linear_combination hd + hrel

private lemma G_00_deriv_lowering (d : ℕ) :
    (1 - X ^ 2) * derivative (G 0 0 (d + 1)) =
      C ((d : ℚ) + 2) * G 0 0 d - C ((d : ℚ) + 1) * X * G 0 0 (d + 1) := by
  unfold G
  simp only [zero_add, derivative_sum, Finset.mul_sum, derivative_mul]
  have hsplit :
      (∑ i ∈ Finset.range (d + 2),
          (1 - X ^ 2) * (derivative (R i) * R (d + 1 - i) + R i * derivative (R (d + 1 - i)))) =
        (∑ i ∈ Finset.range (d + 2), ((1 - X ^ 2) * derivative (R i)) * R (d + 1 - i)) +
        (∑ i ∈ Finset.range (d + 2), R i * ((1 - X ^ 2) * derivative (R (d + 1 - i)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have href :
      (∑ i ∈ Finset.range (d + 2), R i * ((1 - X ^ 2) * derivative (R (d + 1 - i)))) =
        ∑ i ∈ Finset.range (d + 2), ((1 - X ^ 2) * derivative (R i)) * R (d + 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i => ((1 - X ^ 2) * derivative (R i)) * R (d + 1 - i)) (d + 2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hsub : d + 1 - (d + 1 - i) = i := by omega
    have hsub2 : d + 2 - 1 - i = d + 1 - i := by omega
    rw [hsub2, hsub, mul_comm]
  rw [hsplit, href, ← two_mul]
  have hterm :
      (∑ i ∈ Finset.range (d + 2), ((1 - X ^ 2) * derivative (R i)) * R (d + 1 - i)) =
        (∑ i ∈ Finset.range (d + 1), C ((i : ℚ) + 1) * R i * R (d - i)) -
        X * ∑ i ∈ Finset.range (d + 2), C (i : ℚ) * R i * R (d + 1 - i) := by
    have hrw :
        (∑ i ∈ Finset.range (d + 2), ((1 - X ^ 2) * derivative (R i)) * R (d + 1 - i)) =
          ∑ i ∈ Finset.range (d + 2),
            (if i = 0 then (0 : Polynomial ℚ) else C (i : ℚ) * R (i - 1) * R (d + 1 - i)) -
            X * ∑ i ∈ Finset.range (d + 2), C (i : ℚ) * R i * R (d + 1 - i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i with
      | zero => simp [R]
      | succ i' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        rw [R_deriv_lowering i']
        push_cast
        ring
    rw [hrw]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : d + 1 - (i + 1) = d - i := by omega
    rw [hsub]
    push_cast
    ring
  have hsym1 :
      (2 : Polynomial ℚ) * ∑ i ∈ Finset.range (d + 1), C ((i : ℚ) + 1) * R i * R (d - i) =
        C ((d : ℚ) + 2) * ∑ i ∈ Finset.range (d + 1), R i * R (d - i) := by
    have hrev := Finset.sum_range_reflect (fun i => C ((i : ℚ) + 1) * R i * R (d - i)) (d + 1)
    have h2 :
        (2 : Polynomial ℚ) * ∑ i ∈ Finset.range (d + 1), C ((i : ℚ) + 1) * R i * R (d - i) =
          (∑ i ∈ Finset.range (d + 1), C ((i : ℚ) + 1) * R i * R (d - i)) +
          ∑ i ∈ Finset.range (d + 1), C (((d + 1 - 1 - i : ℕ) : ℚ) + 1) * R (d + 1 - 1 - i) * R (d - (d + 1 - 1 - i)) := by
      conv_lhs => rw [two_mul]
      congr 1
      exact hrev.symm
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hs1 : d + 1 - 1 - i = d - i := by omega
    have hs2 : d - (d - i) = i := by omega
    rw [hs1, hs2]
    have hq : ((d - i : ℕ) : ℚ) = (d : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
    rw [hq]
    simp only [map_add, map_sub, map_one, C_ofNat]
    ring
  have hsym2 :
      (2 : Polynomial ℚ) * ∑ i ∈ Finset.range (d + 2), C (i : ℚ) * R i * R (d + 1 - i) =
        C ((d : ℚ) + 1) * ∑ i ∈ Finset.range (d + 2), R i * R (d + 1 - i) := by
    have hrev := Finset.sum_range_reflect (fun i => C (i : ℚ) * R i * R (d + 1 - i)) (d + 2)
    have h2 :
        (2 : Polynomial ℚ) * ∑ i ∈ Finset.range (d + 2), C (i : ℚ) * R i * R (d + 1 - i) =
          (∑ i ∈ Finset.range (d + 2), C (i : ℚ) * R i * R (d + 1 - i)) +
          ∑ i ∈ Finset.range (d + 2), C ((d + 2 - 1 - i : ℕ) : ℚ) * R (d + 2 - 1 - i) * R (d + 1 - (d + 2 - 1 - i)) := by
      conv_lhs => rw [two_mul]
      congr 1
      exact hrev.symm
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hs1 : d + 2 - 1 - i = d + 1 - i := by omega
    have hs2 : d + 1 - (d + 1 - i) = i := by omega
    rw [hs1, hs2]
    have hq : ((d + 1 - i : ℕ) : ℚ) = (d : ℚ) + 1 - (i : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hq]
    simp only [map_add, map_sub, map_one]
    ring
  rw [hterm, mul_sub, hsym1, mul_left_comm (2 : Polynomial ℚ) X, hsym2]
  simp only [Finset.mul_sum]
  rw [show d + 1 + 1 = d + 2 by omega]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def H_deriv (d : ℕ) : Polynomial ℚ :=
  C (4 / ((d : ℚ) + 4)) * derivative (R (d + 1))

private lemma H_deriv_lowering (d : ℕ) :
    (1 - X ^ 2) * derivative (H_deriv (d + 1)) =
      C ((d : ℚ) + 2) * H_deriv d - C ((d : ℚ) + 1) * X * H_deriv (d + 1) := by
  unfold H_deriv
  have hode := R_ode (d + 1)
  have hrel := R_deriv_rel (d + 1)
  have hd4 : (d : ℚ) + 4 ≠ 0 := by positivity
  have hd5 : (d : ℚ) + 5 ≠ 0 := by positivity
  apply mul_left_cancel₀ (show (C (((d : ℚ) + 4) * ((d : ℚ) + 5)) : Polynomial ℚ) ≠ 0 by
    rw [Ne, C_eq_zero]; positivity)
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  have hc4 : C (((d : ℚ) + 4) * ((d : ℚ) + 5)) * C (4 / ((d : ℚ) + 4)) =
      C (4 * ((d : ℚ) + 5)) := by
    rw [← C_mul]; congr 1; field_simp
  have hc5 : C (((d : ℚ) + 4) * ((d : ℚ) + 5)) * C (4 / (((d + 1 : ℕ) : ℚ) + 4)) =
      C (4 * ((d : ℚ) + 4)) := by
    rw [← C_mul]; congr 1; push_cast; field_simp; ring
  have hL : C (((d : ℚ) + 4) * ((d : ℚ) + 5)) *
      ((1 - X ^ 2) * (C (4 / (((d + 1 : ℕ) : ℚ) + 4)) * derivative (derivative (R (d + 1 + 1))))) =
      (4 * (C (d : ℚ) + 4)) * ((1 - X ^ 2) * derivative (derivative (R (d + 2)))) := by
    rw [show d + 1 + 1 = d + 2 by omega]
    calc
      C (((d : ℚ) + 4) * ((d : ℚ) + 5)) *
          ((1 - X ^ 2) * (C (4 / (((d + 1 : ℕ) : ℚ) + 4)) * derivative (derivative (R (d + 2)))))
          = (C (((d : ℚ) + 4) * ((d : ℚ) + 5)) * C (4 / (((d + 1 : ℕ) : ℚ) + 4))) *
              ((1 - X ^ 2) * derivative (derivative (R (d + 2)))) := by ring
      _ = C (4 * ((d : ℚ) + 4)) * ((1 - X ^ 2) * derivative (derivative (R (d + 2)))) := by rw [hc5]
      _ = (4 * (C (d : ℚ) + 4)) * ((1 - X ^ 2) * derivative (derivative (R (d + 2)))) := by
          simp only [map_add, map_mul, map_ofNat]
  have hR1 : C (((d : ℚ) + 4) * ((d : ℚ) + 5)) *
      (C ((d : ℚ) + 2) * (C (4 / ((d : ℚ) + 4)) * derivative (R (d + 1)))) =
      (4 * (C (d : ℚ) + 5)) * ((C (d : ℚ) + 2) * derivative (R (d + 1))) := by
    calc
      C (((d : ℚ) + 4) * ((d : ℚ) + 5)) *
          (C ((d : ℚ) + 2) * (C (4 / ((d : ℚ) + 4)) * derivative (R (d + 1))))
          = (C (((d : ℚ) + 4) * ((d : ℚ) + 5)) * C (4 / ((d : ℚ) + 4))) *
              (C ((d : ℚ) + 2) * derivative (R (d + 1))) := by ring
      _ = C (4 * ((d : ℚ) + 5)) * (C ((d : ℚ) + 2) * derivative (R (d + 1))) := by rw [hc4]
      _ = (4 * (C (d : ℚ) + 5)) * ((C (d : ℚ) + 2) * derivative (R (d + 1))) := by
          simp only [map_add, map_mul, map_ofNat]
  have hR2 : C (((d : ℚ) + 4) * ((d : ℚ) + 5)) *
      (C ((d : ℚ) + 1) * X * (C (4 / (((d + 1 : ℕ) : ℚ) + 4)) * derivative (R (d + 1 + 1)))) =
      (4 * (C (d : ℚ) + 4)) * ((C (d : ℚ) + 1) * X * derivative (R (d + 2))) := by
    rw [show d + 1 + 1 = d + 2 by omega]
    calc
      C (((d : ℚ) + 4) * ((d : ℚ) + 5)) *
          (C ((d : ℚ) + 1) * X * (C (4 / (((d + 1 : ℕ) : ℚ) + 4)) * derivative (R (d + 2))))
          = (C (((d : ℚ) + 4) * ((d : ℚ) + 5)) * C (4 / (((d + 1 : ℕ) : ℚ) + 4))) *
              (C ((d : ℚ) + 1) * X * derivative (R (d + 2))) := by ring
      _ = C (4 * ((d : ℚ) + 4)) * (C ((d : ℚ) + 1) * X * derivative (R (d + 2))) := by rw [hc5]
      _ = (4 * (C (d : ℚ) + 4)) * ((C (d : ℚ) + 1) * X * derivative (R (d + 2))) := by
          simp only [map_add, map_mul, map_ofNat, map_one]
  rw [hL, mul_sub, hR1, hR2]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
    at hode hrel
  rw [show d + 1 + 1 = d + 2 by omega] at hode hrel
  set d2R := derivative (derivative (R (d + 2)))
  set d1R := derivative (R (d + 2))
  set R2 := R (d + 2)
  set d1Rp := derivative (R (d + 1))
  linear_combination (4 * (C (d : ℚ) + 4)) * hode - (4 * (C (d : ℚ) + 5)) * hrel

private lemma G_00_eval_zero_eq_H : ∀ d : ℕ, (G 0 0 d).eval 0 = (H_deriv d).eval 0
  | d => by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      have hG : (G 0 0 (2 * k)).eval 0 =
          ∑ i ∈ Finset.range (k + 1), (R (2 * i)).eval 0 * (R (2 * (k - i))).eval 0 := by
        unfold G
        simp only [zero_add, eval_finsetSum, eval_mul]
        have hsum_even : ∀ n : ℕ,
            (∑ i ∈ Finset.range (2 * n + 1), (R i).eval 0 * (R (2 * k - i)).eval 0) =
              ∑ j ∈ Finset.range (n + 1), (R (2 * j)).eval 0 * (R (2 * k - 2 * j)).eval 0 := by
          intro n
          induction n with
          | zero => simp
          | succ n' ihn =>
            rw [show 2 * (n' + 1) + 1 = (2 * n' + 1) + 2 by omega]
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ihn]
            rw [Finset.sum_range_succ (fun j => (R (2 * j)).eval 0 * (R (2 * k - 2 * j)).eval 0) (n' + 1)]
            rw [R_eval_zero_odd n', zero_mul, add_zero, show 2 * n' + 2 = 2 * (n' + 1) by omega]
        change (∑ x ∈ Finset.range (2 * k + 1), (R x).eval 0 * (R (2 * k - x)).eval 0) = _
        rw [hsum_even k]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        rw [show 2 * k - 2 * j = 2 * (k - j) by omega]
      have hG2 : (G 0 0 (2 * k)).eval 0 =
          (-1 : ℚ) ^ k * (catalan (k + 1) : ℚ) / (4 : ℚ) ^ k := by
        rw [hG]
        have hsum :
            (∑ i ∈ Finset.range (k + 1), (R (2 * i)).eval 0 * (R (2 * (k - i))).eval 0) =
              ((-1 : ℚ) ^ k / (4 : ℚ) ^ k) *
                ∑ i ∈ Finset.range (k + 1), (catalan i : ℚ) * (catalan (k - i) : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_range] at hi
          rw [R_eval_zero_even i, R_eval_zero_even (k - i)]
          have hpow1 : (-1 : ℚ) ^ i * (-1 : ℚ) ^ (k - i) = (-1 : ℚ) ^ k := by
            rw [← pow_add, show i + (k - i) = k by omega]
          have hpow4 : (4 : ℚ) ^ i * (4 : ℚ) ^ (k - i) = (4 : ℚ) ^ k := by
            rw [← pow_add, show i + (k - i) = k by omega]
          calc
            ((-1 : ℚ) ^ i * (catalan i : ℚ) / 4 ^ i) *
                ((-1 : ℚ) ^ (k - i) * (catalan (k - i) : ℚ) / 4 ^ (k - i))
                = ((-1 : ℚ) ^ i * (-1 : ℚ) ^ (k - i)) / ((4 : ℚ) ^ i * (4 : ℚ) ^ (k - i)) *
                    ((catalan i : ℚ) * (catalan (k - i) : ℚ)) := by ring
            _ = (-1 : ℚ) ^ k / 4 ^ k * ((catalan i : ℚ) * (catalan (k - i) : ℚ)) := by
                rw [hpow1, hpow4]
        rw [hsum]
        have hcat : (∑ i ∈ Finset.range (k + 1), (catalan i : ℚ) * (catalan (k - i) : ℚ)) =
            (catalan (k + 1) : ℚ) := by
          have hc := catalan_succ k
          rw [Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (k - i)) (k + 1)] at hc
          exact_mod_cast hc.symm
        rw [hcat]
        ring
      have hH : (H_deriv (2 * k)).eval 0 =
          (-1 : ℚ) ^ k * (catalan (k + 1) : ℚ) / (4 : ℚ) ^ k := by
        unfold H_deriv
        have hlow := congr_arg (Polynomial.eval (0 : ℚ)) (R_deriv_lowering (2 * k))
        simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at hlow
        norm_num at hlow
        rw [R_eval_zero_even k] at hlow
        push_cast at hlow ⊢
        rw [eval_mul, eval_C, hlow]
        have hcat := catalan_succ_ratio k
        have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
        have hk4 : 2 * (k : ℚ) + 4 ≠ 0 := by positivity
        calc
          4 / (2 * (k : ℚ) + 4) *
              ((2 * (k : ℚ) + 1) * ((-1 : ℚ) ^ k * (catalan k : ℚ) / 4 ^ k))
              = (2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ)) * (-1 : ℚ) ^ k /
                  (((k : ℚ) + 2) * 4 ^ k) := by field_simp; ring
          _ = (((k : ℚ) + 2) * (catalan (k + 1) : ℚ)) * (-1 : ℚ) ^ k /
                  (((k : ℚ) + 2) * 4 ^ k) := by rw [← hcat]
          _ = (-1 : ℚ) ^ k * (catalan (k + 1) : ℚ) / 4 ^ k := by field_simp
      rw [hG2, hH]
    · have hG : (G 0 0 (2 * k + 1)).eval 0 = 0 := by
        unfold G
        simp only [zero_add, eval_finsetSum, eval_mul]
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [← two_mul]
          have hsub : 2 * k + 1 - 2 * j = 2 * (k - j) + 1 := by omega
          rw [hsub, R_eval_zero_odd, mul_zero]
        · rw [R_eval_zero_odd, zero_mul]
      have hH : (H_deriv (2 * k + 1)).eval 0 = 0 := by
        unfold H_deriv
        have hlow := congr_arg (Polynomial.eval (0 : ℚ)) (R_deriv_lowering (2 * k + 1))
        simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at hlow
        norm_num at hlow
        rw [R_eval_zero_odd, mul_zero] at hlow
        simp [eval_mul, eval_C, hlow]
      rw [hG, hH]

private lemma eq_zero_of_ode_and_eval_zero {d : ℕ} {Δ : Polynomial ℚ}
    (hode : (1 - X ^ 2) * derivative Δ = -C ((d : ℚ) + 1) * X * Δ)
    (heval : Δ.eval 0 = 0) : Δ = 0 := by
  ext n
  rw [coeff_zero]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_eval_zero] using heval
    | succ m =>
      have hcoeff := congr_arg (fun p : Polynomial ℚ => p.coeff m) hode
      have hl : ((1 - X ^ 2) * derivative Δ).coeff m =
          ((m : ℚ) + 1) * Δ.coeff (m + 1) -
            (if 2 ≤ m then ((m : ℚ) - 1) * Δ.coeff (m - 1) else 0) := by
        rw [sub_mul, one_mul, coeff_sub, coeff_derivative]
        congr 1
        · ring
        · rw [show X ^ 2 * derivative Δ = derivative Δ * X ^ 2 by ring, coeff_mul_X_pow']
          split_ifs with hm
          · rw [coeff_derivative]
            have hm1 : m - 2 + 1 = m - 1 := by omega
            rw [hm1]
            have hcast : ((m - 2 : ℕ) : ℚ) + 1 = (m : ℚ) - 1 := by
              rw [Nat.cast_sub hm]; norm_num; ring
            rw [hcast, mul_comm]
          · rfl
      have hr : (-C ((d : ℚ) + 1) * X * Δ).coeff m =
          if 1 ≤ m then -((d : ℚ) + 1) * Δ.coeff (m - 1) else 0 := by
        rw [show -C ((d : ℚ) + 1) * X * Δ = C (-((d : ℚ) + 1)) * (Δ * X) by
          simp only [map_neg]; ring]
        rw [coeff_C_mul]
        cases m with
        | zero => simp
        | succ m' => simp [coeff_mul_X]
      rw [hl, hr] at hcoeff
      have hprev : Δ.coeff (m - 1) = 0 := ih (m - 1) (by omega)
      have hm1_pos : (m : ℚ) + 1 ≠ 0 := by positivity
      split_ifs at hcoeff <;>
        · simp only [hprev, mul_zero, sub_zero] at hcoeff
          exact (mul_eq_zero.mp hcoeff).resolve_left hm1_pos

/-- **Lemma 2.1(1a):** `G_{0, 0, d}(t) = (4 / (d + 4)) R'_{d+1}(t)` for all `d : ℕ`. -/
theorem lemma2_1_part1a : ∀ d : ℕ, G 0 0 d = C (4 / ((d : ℚ) + 4)) * derivative (R (d + 1))
  | 0 => by simp [G, R]
  | d + 1 => by
    change G 0 0 (d + 1) = H_deriv (d + 1)
    have ih := lemma2_1_part1a d
    change G 0 0 d = H_deriv d at ih
    have hG := G_00_deriv_lowering d
    have hH := H_deriv_lowering d
    have hdiff : (1 - X ^ 2) * derivative (G 0 0 (d + 1) - H_deriv (d + 1)) =
        -C ((d : ℚ) + 1) * X * (G 0 0 (d + 1) - H_deriv (d + 1)) := by
      rw [derivative_sub, mul_sub, hG, hH, ih]
      ring
    have hev : (G 0 0 (d + 1) - H_deriv (d + 1)).eval 0 = 0 := by
      rw [eval_sub, G_00_eval_zero_eq_H (d + 1), sub_self]
    exact sub_eq_zero.mp (eq_zero_of_ode_and_eval_zero hdiff hev)

/-- **Lemma 2.1(3):** `R_{d+1}(t) = (1/(d+1)) t G_{0,0,d}(t) - (1/(4(d+1))) (1 - t^2) G'_{0,0,d}(t)`. -/
theorem lemma2_1_part3 (d : ℕ) :
    R (d + 1) = C (1 / ((d : ℚ) + 1)) * X * G 0 0 d -
      C (1 / (4 * ((d : ℚ) + 1))) * (1 - X ^ 2) * derivative (G 0 0 d) := by
  rw [lemma2_1_part1a d]
  have hode := R_ode d
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
  have hd4 : (d : ℚ) + 4 ≠ 0 := by positivity
  apply mul_left_cancel₀ (show (C (((d : ℚ) + 1) * ((d : ℚ) + 4)) : Polynomial ℚ) ≠ 0 by
    rw [Ne, C_eq_zero]; positivity)
  have h1 : C (((d : ℚ) + 1) * ((d : ℚ) + 4)) * (C (1 / ((d : ℚ) + 1)) * X * (C (4 / ((d : ℚ) + 4)) * derivative (R (d + 1)))) =
      C 4 * X * derivative (R (d + 1)) := by
    have hc : C (((d : ℚ) + 1) * ((d : ℚ) + 4)) * C (1 / ((d : ℚ) + 1)) * C (4 / ((d : ℚ) + 4)) = C 4 := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    linear_combination X * derivative (R (d + 1)) * hc
  have h2 : C (((d : ℚ) + 1) * ((d : ℚ) + 4)) *
      (C (1 / (4 * ((d : ℚ) + 1))) * (1 - X ^ 2) * (C (4 / ((d : ℚ) + 4)) * derivative (derivative (R (d + 1))))) =
      (1 - X ^ 2) * derivative (derivative (R (d + 1))) := by
    have hc : C (((d : ℚ) + 1) * ((d : ℚ) + 4)) * C (1 / (4 * ((d : ℚ) + 1))) * C (4 / ((d : ℚ) + 4)) = 1 := by
      rw [← C_mul, ← C_mul, ← C_1]; congr 1; field_simp
    linear_combination (1 - X ^ 2) * derivative (derivative (R (d + 1))) * hc
  rw [mul_sub, h1, h2]
  linear_combination hode

private lemma R_succ_eq_H_diff (d : ℕ) :
    R (d + 1) = C (((d : ℚ) + 5) / (4 * ((d : ℚ) + 2))) * H_deriv (d + 1) -
      C (1 / 4 : ℚ) * X * H_deriv d := by
  apply mul_left_cancel₀ one_sub_X_sq_ne_zero
  unfold H_deriv
  have hlow := R_deriv_lowering (d + 1)
  have hrai := R_deriv_raising (d + 1)
  have hd2 : (d : ℚ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℚ) + 4 ≠ 0 := by positivity
  have hd5 : (d : ℚ) + 5 ≠ 0 := by positivity
  have hL : (1 - X ^ 2) * (C (((d : ℚ) + 5) / (4 * ((d : ℚ) + 2))) *
      (C (4 / (((d + 1 : ℕ) : ℚ) + 4)) * derivative (R (d + 1 + 1)))) =
      C (1 / ((d : ℚ) + 2)) * ((1 - X ^ 2) * derivative (R (d + 2))) := by
    have hc : C (((d : ℚ) + 5) / (4 * ((d : ℚ) + 2))) * C (4 / (((d + 1 : ℕ) : ℚ) + 4)) =
        C (1 / ((d : ℚ) + 2)) := by
      rw [← C_mul]; congr 1; push_cast; field_simp; ring
    rw [show d + 1 + 1 = d + 2 by omega]
    linear_combination (1 - X ^ 2) * derivative (R (d + 2)) * hc
  have hR : (1 - X ^ 2) * (C (1 / 4 : ℚ) * X * (C (4 / ((d : ℚ) + 4)) * derivative (R (d + 1)))) =
      C (1 / ((d : ℚ) + 4)) * X * ((1 - X ^ 2) * derivative (R (d + 1))) := by
    have hc : C (1 / 4 : ℚ) * C (4 / ((d : ℚ) + 4)) = C (1 / ((d : ℚ) + 4)) := by
      rw [← C_mul]; congr 1; field_simp
    linear_combination (1 - X ^ 2) * X * derivative (R (d + 1)) * hc
  rw [mul_sub, hL, hR]
  have hlow2 : (1 - X ^ 2) * derivative (R (d + 2)) = C ((d : ℚ) + 2) * (R (d + 1) - X * R (d + 2)) := by
    rw [show d + 2 = d + 1 + 1 by omega]
    rw [hlow]
    congr 2; push_cast; ring
  have hrai2 : (1 - X ^ 2) * derivative (R (d + 1)) = C ((d : ℚ) + 4) * (X * R (d + 1) - R (d + 2)) := by
    rw [hrai]
    congr 2; push_cast; ring
  rw [hlow2, hrai2]
  have hq1 : C (1 / ((d : ℚ) + 2)) * C ((d : ℚ) + 2) = (1 : Polynomial ℚ) := by
    rw [← C_mul, ← C_1]; congr 1; field_simp
  have hq2 : C (1 / ((d : ℚ) + 4)) * C ((d : ℚ) + 4) = (1 : Polynomial ℚ) := by
    rw [← C_mul, ← C_1]; congr 1; field_simp
  linear_combination -(R (d + 1) - X * R (d + 2)) * hq1 + X * (X * R (d + 1) - R (d + 2)) * hq2

/-- **Lemma 2.1(2):**
`G_{0, 0, d+1}(t) = ((d+2)/(d+1)) t G_{0,0,d}(t) - ((d+2)/((d+1)(d+5))) (1 - t^2) G'_{0,0,d}(t)`. -/
theorem lemma2_1_part2 (d : ℕ) :
    G 0 0 (d + 1) =
      C (((d : ℚ) + 2) / ((d : ℚ) + 1)) * X * G 0 0 d -
        C (((d : ℚ) + 2) / (((d : ℚ) + 1) * ((d : ℚ) + 5))) * (1 - X ^ 2) * derivative (G 0 0 d) := by
  have h1 := lemma2_1_part1a d
  have h2 := lemma2_1_part1a (d + 1)
  change G 0 0 d = H_deriv d at h1
  change G 0 0 (d + 1) = H_deriv (d + 1) at h2
  have hR := R_succ_eq_H_diff d
  have h3 := lemma2_1_part3 d
  rw [h1] at h3
  rw [h1, h2]
  have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
  have hd2 : (d : ℚ) + 2 ≠ 0 := by positivity
  have hd5 : (d : ℚ) + 5 ≠ 0 := by positivity
  apply mul_left_cancel₀ (show (C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) : Polynomial ℚ) ≠ 0 by
    rw [Ne, C_eq_zero]; positivity)
  have hcA : (C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) : Polynomial ℚ) *
      C (((d : ℚ) + 5) / (4 * ((d : ℚ) + 2))) =
      C (((d : ℚ) + 1) * ((d : ℚ) + 5) * ((d : ℚ) + 5) / ((d : ℚ) + 2)) := by
    rw [← C_mul]; congr 1; field_simp
  have hcB : (C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) : Polynomial ℚ) *
      C (((d : ℚ) + 2) / ((d : ℚ) + 1)) =
      C (4 * ((d : ℚ) + 2) * ((d : ℚ) + 5)) := by
    rw [← C_mul]; congr 1; field_simp
  have hcC : (C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) : Polynomial ℚ) *
      C (((d : ℚ) + 2) / (((d : ℚ) + 1) * ((d : ℚ) + 5))) =
      C (4 * ((d : ℚ) + 2)) := by
    rw [← C_mul]; congr 1; field_simp
  have heq : C (((d : ℚ) + 5) / (4 * ((d : ℚ) + 2))) * H_deriv (d + 1) =
      C (1 / ((d : ℚ) + 1) + 1 / 4) * X * H_deriv d -
        C (1 / (4 * ((d : ℚ) + 1))) * (1 - X ^ 2) * derivative (H_deriv d) := by
    rw [C_add]
    linear_combination h3 - hR
  have heq2 := congr_arg (fun p => C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) * p) heq
  have hcL : C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) *
      (C (((d : ℚ) + 5) / (4 * ((d : ℚ) + 2))) * H_deriv (d + 1)) =
      C ((((d : ℚ) + 1) * ((d : ℚ) + 5) * ((d : ℚ) + 5)) / ((d : ℚ) + 2)) * H_deriv (d + 1) := by
    rw [← mul_assoc, hcA]
  have hcR1 : C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) * (C (1 / ((d : ℚ) + 1) + 1 / 4) * X * H_deriv d) =
      C (((d : ℚ) + 5) * ((d : ℚ) + 5)) * X * H_deriv d := by
    have hq : C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) * C (1 / ((d : ℚ) + 1) + 1 / 4) =
        C (((d : ℚ) + 5) * ((d : ℚ) + 5)) := by
      rw [← C_mul]; congr 1; field_simp; ring
    linear_combination X * H_deriv d * hq
  have hcR2 : C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) *
      (C (1 / (4 * ((d : ℚ) + 1))) * (1 - X ^ 2) * derivative (H_deriv d)) =
      C ((d : ℚ) + 5) * (1 - X ^ 2) * derivative (H_deriv d) := by
    have hq : C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) * C (1 / (4 * ((d : ℚ) + 1))) =
        C ((d : ℚ) + 5) := by
      rw [← C_mul]; congr 1; field_simp
    linear_combination (1 - X ^ 2) * derivative (H_deriv d) * hq
  rw [hcL, mul_sub, hcR1, hcR2] at heq2
  have hstep : C ((((d : ℚ) + 1) * ((d : ℚ) + 5)) / ((d : ℚ) + 2)) * H_deriv (d + 1) =
      C ((d : ℚ) + 5) * X * H_deriv d - (1 - X ^ 2) * derivative (H_deriv d) := by
    apply mul_left_cancel₀ (show (C ((d : ℚ) + 5) : Polynomial ℚ) ≠ 0 by
      rw [Ne, C_eq_zero]; positivity)
    have hq1 : C ((d : ℚ) + 5) * C ((((d : ℚ) + 1) * ((d : ℚ) + 5)) / ((d : ℚ) + 2)) =
        C ((((d : ℚ) + 1) * ((d : ℚ) + 5) * ((d : ℚ) + 5)) / ((d : ℚ) + 2)) := by
      rw [← C_mul]; congr 1; ring
    have hq2 : C ((d : ℚ) + 5) * (C ((d : ℚ) + 5) * X * H_deriv d - (1 - X ^ 2) * derivative (H_deriv d)) =
        C (((d : ℚ) + 5) * ((d : ℚ) + 5)) * X * H_deriv d -
          C ((d : ℚ) + 5) * (1 - X ^ 2) * derivative (H_deriv d) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← C_mul]
      ring
    rw [hq2, ← mul_assoc, hq1]
    exact heq2
  have hstep2 := congr_arg (fun p => C (4 * ((d : ℚ) + 2)) * p) hstep
  have hL4 : C (4 * ((d : ℚ) + 2)) * C ((((d : ℚ) + 1) * ((d : ℚ) + 5)) / ((d : ℚ) + 2)) =
      C (4 * (((d : ℚ) + 1) * ((d : ℚ) + 5))) := by
    rw [← C_mul]; congr 1; field_simp
  have hR4 : C (4 * ((d : ℚ) + 2)) * (C ((d : ℚ) + 5) * X * H_deriv d - (1 - X ^ 2) * derivative (H_deriv d)) =
      C (4 * ((d : ℚ) + 2) * ((d : ℚ) + 5)) * X * H_deriv d -
        C (4 * ((d : ℚ) + 2)) * (1 - X ^ 2) * derivative (H_deriv d) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← C_mul]
    ring
  rw [← mul_assoc, hL4, hR4] at hstep2
  linear_combination hstep2 - X * H_deriv d * hcB + (1 - X ^ 2) * derivative (H_deriv d) * hcC

/-- **Lemma 2.1(1b):** `G_{0, 0, d}(t) = (2 / (d + 2)) P_d^{(2, 2)}(t)` for all `d : ℕ`. -/
theorem lemma2_1_part1b : ∀ d : ℕ, G 0 0 d = C (2 / ((d : ℚ) + 2)) * P22 d
  | 0 => by simp [G, R, P22]
  | 1 => by
    unfold G
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, Nat.sub_self, Nat.sub_zero, show R 0 = 1 from rfl, show R 1 = X from rfl,
      P22]
    rw [show ((1 : ℕ) : ℚ) + 2 = 3 by norm_num]
    rw [← mul_assoc (C (2 / 3 : ℚ)) (C (3 : ℚ)) X, ← C_mul]
    norm_num
    simp only [C_ofNat]
    ring
  | d + 2 => by
    have ih1 := lemma2_1_part1b (d + 1)
    have ih0 := lemma2_1_part1b d
    have hlow := G_00_deriv_lowering d
    have hrai := lemma2_1_part2 (d + 1)
    have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
    have hd2 : (d : ℚ) + 2 ≠ 0 := by positivity
    have hd3 : (d : ℚ) + 3 ≠ 0 := by positivity
    have hd4 : (d : ℚ) + 4 ≠ 0 := by positivity
    have hd6 : (d : ℚ) + 6 ≠ 0 := by positivity
    have hGrec :
        G 0 0 (d + 2) =
          C (((2 * (d : ℚ) + 7) * ((d : ℚ) + 3)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) * X *
              G 0 0 (d + 1) -
            C (((d : ℚ) + 3) / ((d : ℚ) + 6)) * G 0 0 d := by
      apply mul_left_cancel₀ (show (C (((d : ℚ) + 2) * ((d : ℚ) + 6)) : Polynomial ℚ) ≠ 0 by
        rw [Ne, C_eq_zero]; positivity)
      have hrai' : C (((d : ℚ) + 2) * ((d : ℚ) + 6)) * G 0 0 (d + 2) =
          C (((d : ℚ) + 3) * ((d : ℚ) + 6)) * X * G 0 0 (d + 1) -
            C ((d : ℚ) + 3) * ((1 - X ^ 2) * derivative (G 0 0 (d + 1))) := by
        have hq1 : C (((d : ℚ) + 2) * ((d : ℚ) + 6)) * C (((d : ℚ) + 3) / ((d : ℚ) + 2)) =
            C (((d : ℚ) + 3) * ((d : ℚ) + 6)) := by
          rw [← C_mul]; congr 1; field_simp
        have hq2 : C (((d : ℚ) + 2) * ((d : ℚ) + 6)) *
            C (((d : ℚ) + 3) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) =
            C ((d : ℚ) + 3) := by
          rw [← C_mul]; congr 1; field_simp
        have hrai2 : G 0 0 (d + 2) = C (((d : ℚ) + 3) / ((d : ℚ) + 2)) * X * G 0 0 (d + 1) -
            C (((d : ℚ) + 3) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) * (1 - X ^ 2) *
              derivative (G 0 0 (d + 1)) := by
          rw [show d + 2 = d + 1 + 1 by omega, hrai]
          congr 2 <;> [congr 2; congr 2] <;> push_cast <;> ring
        linear_combination C (((d : ℚ) + 2) * ((d : ℚ) + 6)) * hrai2 +
          X * G 0 0 (d + 1) * hq1 - (1 - X ^ 2) * derivative (G 0 0 (d + 1)) * hq2
      rw [hrai', hlow]
      have hc1 : C (((d : ℚ) + 2) * ((d : ℚ) + 6)) *
          C (((2 * (d : ℚ) + 7) * ((d : ℚ) + 3)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) =
          C ((2 * (d : ℚ) + 7) * ((d : ℚ) + 3)) := by
        rw [← C_mul]; congr 1; field_simp
      have hc2 : C (((d : ℚ) + 2) * ((d : ℚ) + 6)) * C (((d : ℚ) + 3) / ((d : ℚ) + 6)) =
          C (((d : ℚ) + 2) * ((d : ℚ) + 3)) := by
        rw [← C_mul]; congr 1; field_simp
      have hpoly1 : C (((d : ℚ) + 3) * ((d : ℚ) + 6)) + C ((d : ℚ) + 3) * C ((d : ℚ) + 1) =
          C ((2 * (d : ℚ) + 7) * ((d : ℚ) + 3)) := by
        simp only [← C_mul, ← C_add]; congr 1; ring
      have hpoly2 : C ((d : ℚ) + 3) * C ((d : ℚ) + 2) = C (((d : ℚ) + 2) * ((d : ℚ) + 3)) := by
        rw [← C_mul]; congr 1; ring
      linear_combination -X * G 0 0 (d + 1) * hc1 + G 0 0 d * hc2 +
        X * G 0 0 (d + 1) * hpoly1 - G 0 0 d * hpoly2
    rw [hGrec, ih1, ih0, P22]
    have hcA : C (2 / ((d : ℚ) + 4)) *
        C (((2 * (d : ℚ) + 7) * ((d : ℚ) + 4)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) =
        C (((2 * (d : ℚ) + 7) * ((d : ℚ) + 3)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) *
          C (2 / ((d : ℚ) + 3)) := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    have hcB : C (2 / ((d : ℚ) + 4)) *
        C ((((d : ℚ) + 3) * ((d : ℚ) + 4)) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) =
        C (((d : ℚ) + 3) / ((d : ℚ) + 6)) * C (2 / ((d : ℚ) + 2)) := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    have hc2_eq : C (2 / (((d + 2 : ℕ) : ℚ) + 2)) = C (2 / ((d : ℚ) + 4)) := by
      congr 1; push_cast; ring
    have hc1_eq : C (2 / (((d + 1 : ℕ) : ℚ) + 2)) = C (2 / ((d : ℚ) + 3)) := by
      congr 1; push_cast; ring
    rw [hc2_eq, hc1_eq]
    linear_combination X * P22 (d + 1) * hcA.symm - P22 d * hcB.symm

/-- **Lemma 2.1(4):**
`G_{1, 0, d}(t) = t G_{0, 0, d}(t) - (3 / (4(d + 5))) (1 - t^2) G'_{0, 0, d}(t)`. -/
theorem lemma2_1_part4 (d : ℕ) :
    G 1 0 d = X * G 0 0 d - C (3 / (4 * ((d : ℚ) + 5))) * (1 - X ^ 2) * derivative (G 0 0 d) := by
  have hshift : G 1 0 d = G 0 0 (d + 1) - R (d + 1) := by
    unfold G
    conv_rhs => rw [Finset.sum_range_succ']
    have hsum : (∑ i ∈ Finset.range (d + 1), R (0 + (i + 1)) * R (0 + (d + 1) - (i + 1))) =
        ∑ i ∈ Finset.range (d + 1), R (1 + i) * R (0 + d - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 0 + (i + 1) = 1 + i by omega, show 0 + (d + 1) - (i + 1) = 0 + d - i by omega]
    rw [hsum, show R (0 + 0) * R (0 + (d + 1) - 0) = R (d + 1) by simp [R]]
    ring
  rw [hshift, lemma2_1_part2 d, lemma2_1_part3 d]
  have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
  have hd5 : (d : ℚ) + 5 ≠ 0 := by positivity
  have hq1 : C (((d : ℚ) + 2) / ((d : ℚ) + 1)) - C (1 / ((d : ℚ) + 1)) = 1 := by
    rw [← C_sub, ← C_1]; congr 1; field_simp; ring
  have hq2 : C (((d : ℚ) + 2) / (((d : ℚ) + 1) * ((d : ℚ) + 5))) - C (1 / (4 * ((d : ℚ) + 1))) =
      C (3 / (4 * ((d : ℚ) + 5))) := by
    rw [← C_sub]; congr 1; field_simp; ring
  linear_combination X * G 0 0 d * hq1 - (1 - X ^ 2) * derivative (G 0 0 d) * hq2

/-- **Lemma 2.1(5):**
`G_{1, 1, d}(t) = (t^2 - (d/(2(d+6)))(1-t^2)) G_{0,0,d}(t) - (3(d+4)/(2(d+5)(d+6))) t(1-t^2) G'_{0,0,d}(t)`. -/
theorem lemma2_1_part5 (d : ℕ) :
    G 1 1 d =
      (X ^ 2 - C ((d : ℚ) / (2 * ((d : ℚ) + 6))) * (1 - X ^ 2)) * G 0 0 d -
        C (3 * ((d : ℚ) + 4) / (2 * ((d : ℚ) + 5) * ((d : ℚ) + 6))) *
          X * (1 - X ^ 2) * derivative (G 0 0 d) := by
  have hshift : G 1 1 d = G 0 0 (d + 2) - 2 * R (d + 2) := by
    unfold G
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hsum : (∑ i ∈ Finset.range (d + 1), R (0 + (i + 1)) * R (0 + (d + 2) - (i + 1))) =
        ∑ i ∈ Finset.range (d + 1), R (1 + i) * R (1 + d - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 0 + (i + 1) = 1 + i by omega, show 0 + (d + 2) - (i + 1) = 1 + d - i by omega]
    rw [hsum, show R (0 + 0) * R (0 + (d + 2) - 0) = R (d + 2) by simp [R]]
    rw [show R (0 + (d + 2)) * R (0 + (d + 2) - (d + 2)) = R (d + 2) by simp [R]]
    ring
  have h3_succ : R (d + 2) =
      C (1 / ((d : ℚ) + 2)) * X * G 0 0 (d + 1) -
        C (1 / (4 * ((d : ℚ) + 2))) * (1 - X ^ 2) * derivative (G 0 0 (d + 1)) := by
    rw [show d + 2 = d + 1 + 1 by omega, lemma2_1_part3 (d + 1)]
    congr 2 <;> [congr 2; congr 2] <;> push_cast <;> ring
  have h2_succ : G 0 0 (d + 2) =
      C (((d : ℚ) + 3) / ((d : ℚ) + 2)) * X * G 0 0 (d + 1) -
        C (((d : ℚ) + 3) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) * (1 - X ^ 2) * derivative (G 0 0 (d + 1)) := by
    rw [show d + 2 = d + 1 + 1 by omega, lemma2_1_part2 (d + 1)]
    congr 2 <;> [congr 2; congr 2] <;> push_cast <;> ring
  rw [hshift, h2_succ, h3_succ]
  have h2 := lemma2_1_part2 d
  have hlow := G_00_deriv_lowering d
  have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
  have hd2_ne : (d : ℚ) + 2 ≠ 0 := by positivity
  have hd5 : (d : ℚ) + 5 ≠ 0 := by positivity
  have hd6 : (d : ℚ) + 6 ≠ 0 := by positivity
  have hcA : C (((d : ℚ) + 3) / ((d : ℚ) + 2)) - 2 * C (1 / ((d : ℚ) + 2)) =
      C (((d : ℚ) + 1) / ((d : ℚ) + 2)) := by
    rw [← C_ofNat, ← C_mul, ← C_sub]; congr 1; field_simp; ring
  have hcB : C (((d : ℚ) + 3) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) -
      2 * C (1 / (4 * ((d : ℚ) + 2))) =
      C ((d : ℚ) / (2 * ((d : ℚ) + 2) * ((d : ℚ) + 6))) := by
    rw [← C_ofNat, ← C_mul, ← C_sub]; congr 1; field_simp; ring
  have hstep1 :
      C (((d : ℚ) + 3) / ((d : ℚ) + 2)) * X * G 0 0 (d + 1) -
          C (((d : ℚ) + 3) / (((d : ℚ) + 2) * ((d : ℚ) + 6))) * (1 - X ^ 2) *
            derivative (G 0 0 (d + 1)) -
        2 * (C (1 / ((d : ℚ) + 2)) * X * G 0 0 (d + 1) -
          C (1 / (4 * ((d : ℚ) + 2))) * (1 - X ^ 2) * derivative (G 0 0 (d + 1))) =
        C (((d : ℚ) + 1) / ((d : ℚ) + 2)) * X * G 0 0 (d + 1) -
          C ((d : ℚ) / (2 * ((d : ℚ) + 2) * ((d : ℚ) + 6))) *
            ((1 - X ^ 2) * derivative (G 0 0 (d + 1))) := by
    linear_combination X * G 0 0 (d + 1) * hcA -
      (1 - X ^ 2) * derivative (G 0 0 (d + 1)) * hcB
  rw [hstep1, hlow, h2]
  have hcG1 : C (((d : ℚ) + 1) / ((d : ℚ) + 2)) * C (((d : ℚ) + 2) / ((d : ℚ) + 1)) +
      C ((d : ℚ) / (2 * ((d : ℚ) + 2) * ((d : ℚ) + 6))) * C ((d : ℚ) + 1) *
        C (((d : ℚ) + 2) / ((d : ℚ) + 1)) =
      1 + C ((d : ℚ) / (2 * ((d : ℚ) + 6))) := by
    rw [← C_mul, ← C_mul, ← C_mul, ← C_add, ← C_1, ← C_add]; congr 1; field_simp
  have hcG2 : C ((d : ℚ) / (2 * ((d : ℚ) + 2) * ((d : ℚ) + 6))) * C ((d : ℚ) + 2) =
      C ((d : ℚ) / (2 * ((d : ℚ) + 6))) := by
    rw [← C_mul]; congr 1; field_simp
  have hcGp : (C (((d : ℚ) + 1) / ((d : ℚ) + 2)) +
      C ((d : ℚ) / (2 * ((d : ℚ) + 2) * ((d : ℚ) + 6))) * C ((d : ℚ) + 1)) *
      C (((d : ℚ) + 2) / (((d : ℚ) + 1) * ((d : ℚ) + 5))) =
      C (3 * ((d : ℚ) + 4) / (2 * ((d : ℚ) + 5) * ((d : ℚ) + 6))) := by
    rw [← C_mul, ← C_add, ← C_mul]; congr 1; field_simp; ring
  linear_combination X ^ 2 * G 0 0 d * hcG1 - G 0 0 d * hcG2 -
    X * (1 - X ^ 2) * derivative (G 0 0 d) * hcGp

/-- **Lemma 2.1(6a):** `G_{2, 0, d}(t) = G_{1, 1, d}(t) - (1/4)(1 - t^2) G_{0, 0, d}(t)`. -/
theorem lemma2_1_part6a (d : ℕ) :
    G 2 0 d = G 1 1 d - C (1 / 4 : ℚ) * (1 - X ^ 2) * G 0 0 d := by
  have h20 : G 2 0 d = G 0 0 (d + 2) - R (d + 2) - X * R (d + 1) := by
    unfold G
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hsum : (∑ i ∈ Finset.range (d + 1), R (0 + (i + 1 + 1)) * R (0 + (d + 2) - (i + 1 + 1))) =
        ∑ i ∈ Finset.range (d + 1), R (2 + i) * R (0 + d - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 0 + (i + 1 + 1) = 2 + i by omega,
        show 0 + (d + 2) - (i + 1 + 1) = 0 + d - i by omega]
    rw [hsum]
    simp only [Nat.add_zero, Nat.sub_zero, show R 0 = 1 from rfl, show R 1 = X from rfl, one_mul]
    rw [show 0 + (d + 2) - (0 + 1) = d + 1 by omega]
    ring
  have h11 : G 1 1 d = G 0 0 (d + 2) - 2 * R (d + 2) := by
    unfold G
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hsum : (∑ i ∈ Finset.range (d + 1), R (0 + (i + 1)) * R (0 + (d + 2) - (i + 1))) =
        ∑ i ∈ Finset.range (d + 1), R (1 + i) * R (1 + d - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 0 + (i + 1) = 1 + i by omega, show 0 + (d + 2) - (i + 1) = 1 + d - i by omega]
    rw [hsum, show R (0 + 0) * R (0 + (d + 2) - 0) = R (d + 2) by simp [R],
      show R (0 + (d + 2)) * R (0 + (d + 2) - (d + 2)) = R (d + 2) by simp [R]]
    ring
  have hrai := R_deriv_raising (d + 1)
  have hdiff : R (d + 2) - X * R (d + 1) = -C (1 / 4 : ℚ) * (1 - X ^ 2) * G 0 0 d := by
    have hd4 : (d : ℚ) + 4 ≠ 0 := by positivity
    apply mul_left_cancel₀ (show (C ((d : ℚ) + 4) : Polynomial ℚ) ≠ 0 by
      rw [Ne, C_eq_zero]; positivity)
    have h1a := lemma2_1_part1a d
    have hsub : C ((d : ℚ) + 4) * (X * R (d + 1) - R (d + 2)) =
        C ((d : ℚ) + 4) * (C (1 / 4 : ℚ) * (1 - X ^ 2) * G 0 0 d) := by
      have hrai2 : (1 - X ^ 2) * derivative (R (d + 1)) =
          C ((d : ℚ) + 4) * (X * R (d + 1) - R (d + 2)) := by
        rw [hrai]
        congr 2; push_cast; ring
      rw [← hrai2, h1a]
      have hq : C ((d : ℚ) + 4) * C (1 / 4 : ℚ) * C (4 / ((d : ℚ) + 4)) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1]; congr 1; field_simp
      linear_combination (1 - X ^ 2) * derivative (R (d + 1)) * hq.symm
    linear_combination -hsub
  linear_combination h20 - h11 + hdiff

/-- **Lemma 2.1(6b):**
`G_{2, 0, d}(t) = (-3(d+2)/(4(d+6)) + (7d+30)/(4(d+6)) t^2) G_{0,0,d}(t) - (3(d+4)/(2(d+5)(d+6))) t(1-t^2) G'_{0,0,d}(t)`. -/
theorem lemma2_1_part6b (d : ℕ) :
    G 2 0 d =
      (C (-3 * ((d : ℚ) + 2) / (4 * ((d : ℚ) + 6))) +
          C ((7 * (d : ℚ) + 30) / (4 * ((d : ℚ) + 6))) * X ^ 2) * G 0 0 d -
        C (3 * ((d : ℚ) + 4) / (2 * ((d : ℚ) + 5) * ((d : ℚ) + 6))) *
          X * (1 - X ^ 2) * derivative (G 0 0 d) := by
  rw [lemma2_1_part6a d, lemma2_1_part5 d]
  have hd6 : (d : ℚ) + 6 ≠ 0 := by positivity
  have hq1 : -((d : ℚ) / (2 * ((d : ℚ) + 6))) - 1 / 4 =
      -3 * ((d : ℚ) + 2) / (4 * ((d : ℚ) + 6)) := by field_simp; ring
  have hq2 : 1 + (d : ℚ) / (2 * ((d : ℚ) + 6)) + 1 / 4 =
      (7 * (d : ℚ) + 30) / (4 * ((d : ℚ) + 6)) := by field_simp; ring
  have ha : -C ((d : ℚ) / (2 * ((d : ℚ) + 6))) - C (1 / 4 : ℚ) =
      C (-3 * ((d : ℚ) + 2) / (4 * ((d : ℚ) + 6))) := by
    rw [← C_neg, ← C_sub, hq1]
  have hb : 1 + C ((d : ℚ) / (2 * ((d : ℚ) + 6))) + C (1 / 4 : ℚ) =
      C ((7 * (d : ℚ) + 30) / (4 * ((d : ℚ) + 6))) := by
    rw [← C_1, ← C_add, ← C_add, hq2]
  have hlin : (X ^ 2 - C ((d : ℚ) / (2 * ((d : ℚ) + 6))) * (1 - X ^ 2)) -
      C (1 / 4 : ℚ) * (1 - X ^ 2) =
      C (-3 * ((d : ℚ) + 2) / (4 * ((d : ℚ) + 6))) +
        C ((7 * (d : ℚ) + 30) / (4 * ((d : ℚ) + 6))) * X ^ 2 := by
    linear_combination ha + X ^ 2 * hb
  linear_combination G 0 0 d * hlin

/-! ## Section 3: Theorem 2(6) Positivity Certificates for ALL `p, q : ℕ` (`d = 2, 3, 4`) -/

/-- Forward associated polynomials `A_{q, j}(t)` satisfying `R_{q+j} = A_{q,j} R_{q+1} + B_{q,j} R_q`. -/
noncomputable def assocA (q : ℕ) : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 1
  | j + 2 =>
    let m : ℚ := (q : ℚ) + (j : ℚ) + 1
    C ((2 * m + 3) / (m + 3)) * X * assocA q (j + 1) - C (m / (m + 3)) * assocA q j

/-- Backward remainder polynomials `C_{M, j}(t)` satisfying `R_{M-j} ≡ C_{M,j} R_{M-1} (mod R_M)`. -/
noncomputable def remC (M : ℕ) : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 1
  | j + 2 =>
    let m : ℚ := (M : ℚ) - (j : ℚ) - 1
    C ((2 * m + 3) / m) * X * remC M (j + 1) - C ((m + 3) / m) * remC M j

/-- Positivity-witness polynomial `Σ_{p, q, d}(t) = ∑_{j=1}^d A_{q, j}(t) C_{p+d, j}(t)`. -/
noncomputable def Sigma (p q d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range d, assocA q (j + 1) * remC (p + d) (j + 1)

/-- Exact closed form for `Σ_{p, q, 2}(t)`. -/
theorem Sigma_pq2_eq (p q : ℕ) :
    Sigma p q 2 = 1 + C ((2 * (p : ℚ) + 5) * (2 * (q : ℚ) + 5) / (((p : ℚ) + 1) * ((q : ℚ) + 4))) * X ^ 2 := by
  unfold Sigma
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [assocA, remC, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat, add_zero, sub_zero,
    mul_one, mul_zero]
  rw [show (p : ℚ) + 2 - 1 = (p : ℚ) + 1 by ring, show (q : ℚ) + 1 + 3 = (q : ℚ) + 4 by ring,
    show 2 * ((q : ℚ) + 1) + 3 = 2 * (q : ℚ) + 5 by ring,
    show 2 * ((p : ℚ) + 1) + 3 = 2 * (p : ℚ) + 5 by ring]
  rw [show C ((2 * (q : ℚ) + 5) / ((q : ℚ) + 4)) * X * (C ((2 * (p : ℚ) + 5) / ((p : ℚ) + 1)) * X) =
      (C ((2 * (q : ℚ) + 5) / ((q : ℚ) + 4)) * C ((2 * (p : ℚ) + 5) / ((p : ℚ) + 1))) * X ^ 2 by ring]
  rw [← C_mul]
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  have hq4 : (q : ℚ) + 4 ≠ 0 := by positivity
  have hq : ((2 * (q : ℚ) + 5) / ((q : ℚ) + 4)) * ((2 * (p : ℚ) + 5) / ((p : ℚ) + 1)) =
      (2 * (p : ℚ) + 5) * (2 * (q : ℚ) + 5) / (((p : ℚ) + 1) * ((q : ℚ) + 4)) := by
    field_simp
  rw [hq]

/-- **Theorem 2(6), `d = 2`:** For all `p, q : ℕ` and all `t : ℝ`, `1 ≤ Σ_{p,q,2}(t)` and `0 < Σ_{p,q,2}(t)`. -/
theorem Sigma_pq2_ge_one (p q : ℕ) (t : ℝ) :
    1 ≤ ((Sigma p q 2).map (algebraMap ℚ ℝ)).eval t := by
  rw [Sigma_pq2_eq]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
    eq_ratCast]
  have hnonneg : (0 : ℝ) ≤
      (((2 * (p : ℚ) + 5) * (2 * (q : ℚ) + 5) / (((p : ℚ) + 1) * ((q : ℚ) + 4)) : ℚ) : ℝ) * t ^ 2 := by
    apply mul_nonneg _ (sq_nonneg t)
    exact_mod_cast (by positivity : (0 : ℚ) ≤
      (2 * (p : ℚ) + 5) * (2 * (q : ℚ) + 5) / (((p : ℚ) + 1) * ((q : ℚ) + 4)))
  linarith

/-- **Theorem 2(6), `d = 2` strict positivity:** `0 < Σ_{p, q, 2}(t)` for all `p, q : ℕ` and `t : ℝ`. -/
theorem Sigma_pq2_pos (p q : ℕ) (t : ℝ) :
    0 < ((Sigma p q 2).map (algebraMap ℚ ℝ)).eval t := by
  linarith [Sigma_pq2_ge_one p q t]

/-! ### Computable Bivariate Certificate Infrastructure (`d = 3` and `d = 4`) -/

/-- Bivariate integer polynomial `∑_{i, j} c_{i,j} x^i y^j` stored row-by-row in `x` then `y`. -/
abbrev BivPoly := List (List ℤ)

/-- Negate a `List ℤ` polynomial. -/
def polyNegZ : List ℤ → List ℤ := List.map (- ·)

/-- Bivariate polynomial addition. -/
def bivPolyAdd : BivPoly → BivPoly → BivPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => polyAddZ x y :: bivPolyAdd xs ys

/-- Bivariate polynomial negation. -/
def bivPolyNeg : BivPoly → BivPoly := List.map polyNegZ

/-- Bivariate polynomial subtraction. -/
def bivPolySub (a b : BivPoly) : BivPoly := bivPolyAdd a (bivPolyNeg b)

/-- Scalar multiplication of a `BivPoly` by a univariate `y`-polynomial. -/
def bivPolyScale (c : List ℤ) : BivPoly → BivPoly := List.map (polyMulZ c ·)

/-- Bivariate polynomial multiplication. -/
def bivPolyMul : BivPoly → BivPoly → BivPoly
  | [], _ => []
  | x :: xs, ys => bivPolyAdd (bivPolyScale x ys) ([] :: bivPolyMul xs ys)

/-- Linear bivariate polynomial `a * x + b * y + c`. -/
def linBiv (a b c : ℤ) : BivPoly := [[c, b], [a]]

/-- Evaluate a univariate `List ℤ` polynomial at `y : ℝ`. -/
def uniEvalR (y : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + y * uniEvalR y cs

/-- Evaluate a `BivPoly` at `(x, y) : ℝ × ℝ`. -/
def bivEvalR (x y : ℝ) : BivPoly → ℝ
  | [] => 0
  | r :: rs => uniEvalR y r + x * bivEvalR x y rs

private lemma uniEvalR_add (y : ℝ) (a b : List ℤ) :
    uniEvalR y (polyAddZ a b) = uniEvalR y a + uniEvalR y b := by
  induction a generalizing b with
  | nil => cases b <;> simp [polyAddZ, uniEvalR]
  | cons c cs ih =>
    cases b with
    | nil => simp [polyAddZ, uniEvalR]
    | cons d ds =>
      simp only [polyAddZ, uniEvalR, ih, Int.cast_add]
      ring

private lemma uniEvalR_neg (y : ℝ) (a : List ℤ) :
    uniEvalR y (polyNegZ a) = -uniEvalR y a := by
  induction a with
  | nil => simp [polyNegZ, uniEvalR]
  | cons c cs ih =>
    change uniEvalR y ((-c) :: polyNegZ cs) = _
    simp only [uniEvalR, ih, Int.cast_neg]
    ring

private lemma uniEvalR_scale (y : ℝ) (c : ℤ) (a : List ℤ) :
    uniEvalR y (polyScaleZ c a) = (c : ℝ) * uniEvalR y a := by
  induction a with
  | nil => simp [polyScaleZ, uniEvalR]
  | cons d ds ih =>
    change uniEvalR y ((c * d) :: polyScaleZ c ds) = _
    simp only [uniEvalR, ih, Int.cast_mul]
    ring

private lemma uniEvalR_mul (y : ℝ) (a b : List ℤ) :
    uniEvalR y (polyMulZ a b) = uniEvalR y a * uniEvalR y b := by
  induction a generalizing b with
  | nil => simp [polyMulZ, uniEvalR]
  | cons c cs ih =>
    simp only [polyMulZ, uniEvalR_add, uniEvalR_scale, uniEvalR, ih]
    ring

private lemma bivEvalR_add (x y : ℝ) (a b : BivPoly) :
    bivEvalR x y (bivPolyAdd a b) = bivEvalR x y a + bivEvalR x y b := by
  induction a generalizing b with
  | nil => cases b <;> simp [bivPolyAdd, bivEvalR]
  | cons r rs ih =>
    cases b with
    | nil => simp [bivPolyAdd, bivEvalR]
    | cons s ss =>
      simp only [bivPolyAdd, bivEvalR, uniEvalR_add, ih]
      ring

private lemma bivEvalR_neg (x y : ℝ) (a : BivPoly) :
    bivEvalR x y (bivPolyNeg a) = -bivEvalR x y a := by
  induction a with
  | nil => simp [bivPolyNeg, bivEvalR]
  | cons r rs ih =>
    change bivEvalR x y (polyNegZ r :: bivPolyNeg rs) = _
    simp only [bivEvalR, uniEvalR_neg, ih]
    ring

private lemma bivEvalR_sub (x y : ℝ) (a b : BivPoly) :
    bivEvalR x y (bivPolySub a b) = bivEvalR x y a - bivEvalR x y b := by
  simp only [bivPolySub, bivEvalR_add, bivEvalR_neg, sub_eq_add_neg]

private lemma bivEvalR_scale (x y : ℝ) (c : List ℤ) (a : BivPoly) :
    bivEvalR x y (bivPolyScale c a) = uniEvalR y c * bivEvalR x y a := by
  induction a with
  | nil => simp [bivPolyScale, bivEvalR]
  | cons r rs ih =>
    change bivEvalR x y (polyMulZ c r :: bivPolyScale c rs) = _
    simp only [bivEvalR, uniEvalR_mul, ih]
    ring

private lemma bivEvalR_mul (x y : ℝ) (a b : BivPoly) :
    bivEvalR x y (bivPolyMul a b) = bivEvalR x y a * bivEvalR x y b := by
  induction a generalizing b with
  | nil => simp [bivPolyMul, bivEvalR]
  | cons r rs ih =>
    simp only [bivPolyMul, bivEvalR_add, bivEvalR_scale, bivEvalR, ih, uniEvalR]
    ring

/-- Strip trailing zeros and empty rows from a `BivPoly`. -/
def bivPolyStrip : BivPoly → BivPoly
  | [] => []
  | r :: rs =>
    let r' := polyStripZ r
    let rs' := bivPolyStrip rs
    if rs' = [] ∧ r' = [] then [] else r' :: rs'

private lemma uniEvalR_strip (y : ℝ) (a : List ℤ) :
    uniEvalR y (polyStripZ a) = uniEvalR y a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [polyStripZ]
    split_ifs with h
    · simp only [uniEvalR, ← ih, h.1, h.2, Int.cast_zero, mul_zero, add_zero]
    · simp only [uniEvalR, ih]

private lemma bivEvalR_strip (x y : ℝ) (A : BivPoly) :
    bivEvalR x y (bivPolyStrip A) = bivEvalR x y A := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [bivPolyStrip]
    split_ifs with h
    · conv_rhs => rw [bivEvalR, ← ih, ← uniEvalR_strip, h.1, h.2]
      simp [bivEvalR, uniEvalR]
    · simp only [bivEvalR, uniEvalR_strip, ih]

private lemma uniEvalR_nonneg_of_all {y : ℝ} (hy : 0 ≤ y) :
    ∀ r : List ℤ, r.all (fun c => decide (0 ≤ c)) = true → 0 ≤ uniEvalR y r
  | [], _ => by simp [uniEvalR]
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := uniEvalR_nonneg_of_all hy cs h.2
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h.1
    simp only [uniEvalR]
    positivity

private lemma uniEvalR_pos_of_head_pos {y : ℝ} (hy : 0 ≤ y) :
    ∀ r : List ℤ, r.all (fun c => decide (0 ≤ c)) = true → 0 < r.headD 0 → 0 < uniEvalR y r
  | [], _, h0 => by simp [List.headD] at h0
  | c :: cs, h, h0 => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.headD] at h0
    have ih := uniEvalR_nonneg_of_all hy cs h.2
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h0
    simp only [uniEvalR]
    positivity

private lemma bivEvalR_nonneg_of_all {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ A : BivPoly, A.all (fun r => r.all (fun c => decide (0 ≤ c))) = true → 0 ≤ bivEvalR x y A
  | [], _ => by simp [bivEvalR]
  | r :: rs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hr := uniEvalR_nonneg_of_all hy r h.1
    have hrs := bivEvalR_nonneg_of_all hx hy rs h.2
    simp only [bivEvalR]
    positivity

private lemma bivEvalR_pos_of_const_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ A : BivPoly,
      A.all (fun r => r.all (fun c => decide (0 ≤ c))) = true →
      0 < (A.headD []).headD 0 →
      0 < bivEvalR x y A
  | [], _, h0 => by simp [List.headD] at h0
  | r :: rs, h, h0 => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.headD] at h0
    have hr := uniEvalR_pos_of_head_pos hy r h.1 h0
    have hrs := bivEvalR_nonneg_of_all hx hy rs h.2
    simp only [bivEvalR]
    positivity

/-! ### `d = 3` Positivity Certificate (`25`-Term Bivariate Sum) -/

/-- Exact bivariate integer numerator of `4 c_0 c_4 - c_2^2` for `d = 3`. -/
def d3DiscNumCalc : BivPoly :=
  let p1 := linBiv 1 0 1
  let p2 := linBiv 1 0 2
  let p4 := linBiv 1 0 4
  let q2 := linBiv 0 1 2
  let q4 := linBiv 0 1 4
  let q5 := linBiv 0 1 5
  let tp5 := linBiv 2 0 5
  let tp7 := linBiv 2 0 7
  let tq5 := linBiv 0 2 5
  let tq7 := linBiv 0 2 7
  let c0Full := bivPolyMul (bivPolyAdd (bivPolyMul p1 q5) (bivPolyMul p4 q2)) (bivPolyMul p2 q4)
  let c4Num := bivPolyMul (bivPolyMul tq5 tq7) (bivPolyMul tp5 tp7)
  let t1 := bivPolyMul (bivPolyMul tq5 tp7) (bivPolyMul p1 q5)
  let t2 := bivPolyMul (bivPolyMul q2 q4) (bivPolyMul tp5 tp7)
  let t3 := bivPolyMul (bivPolyMul p4 p2) (bivPolyMul tq5 tq7)
  let c2Num := bivPolySub t1 (bivPolyAdd t2 t3)
  bivPolySub (bivPolyMul [[4]] (bivPolyMul c0Full c4Num)) (bivPolyMul c2Num c2Num)

/-- Explicit 25-term strictly positive bivariate polynomial for `d = 3`. -/
def d3Expected : BivPoly := [
  [361375, 444150, 199981, 39078, 2791],
  [742350, 910008, 409116, 79866, 5700],
  [513901, 626868, 280741, 54648, 3892],
  [148542, 180090, 80232, 15552, 1104],
  [15391, 18540, 8212, 1584, 112]
]

private lemma d3DiscNum_eq_expected : bivPolyStrip d3DiscNumCalc = d3Expected := by decide

private lemma d3Expected_all_nonneg :
    d3Expected.all (fun r => r.all (fun c => decide (0 ≤ c))) = true := by decide

private lemma d3Expected_const_pos : 0 < (d3Expected.headD []).headD 0 := by decide

/-- **Theorem 2(6), `d = 3`:** `0 < Σ_{p, q, 3}(t)` for all `p, q : ℕ` and all `t : ℝ`. -/
theorem Sigma_pq3_pos (p q : ℕ) (t : ℝ) :
    0 < ((Sigma p q 3).map (algebraMap ℚ ℝ)).eval t := by
  have hS :
      ((Sigma p q 3).map (algebraMap ℚ ℝ)).eval t =
        ((((p : ℝ) + 1) * ((q : ℝ) + 5) + ((p : ℝ) + 4) * ((q : ℝ) + 2)) / (((p : ℝ) + 1) * ((q : ℝ) + 5)) +
          ((2 * (q : ℝ) + 5) * (2 * (p : ℝ) + 7) / (((q : ℝ) + 4) * ((p : ℝ) + 2)) -
            ((q : ℝ) + 2) * (2 * (p : ℝ) + 5) * (2 * (p : ℝ) + 7) / (((q : ℝ) + 5) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) -
            ((p : ℝ) + 4) * (2 * (q : ℝ) + 5) * (2 * (q : ℝ) + 7) / (((p : ℝ) + 1) * ((q : ℝ) + 4) * ((q : ℝ) + 5))) * t ^ 2 +
          ((2 * (q : ℝ) + 5) * (2 * (q : ℝ) + 7) * (2 * (p : ℝ) + 5) * (2 * (p : ℝ) + 7) /
            (((q : ℝ) + 4) * ((q : ℝ) + 5) * ((p : ℝ) + 1) * ((p : ℝ) + 2))) * t ^ 4) := by
    unfold Sigma
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [assocA, remC, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_zero, eval_add, eval_sub, eval_mul,
      eval_C, eval_X, eval_one, eval_zero, eq_ratCast]
    push_cast
    rw [show (p : ℝ) + 3 - 0 - 1 = (p : ℝ) + 2 by ring,
      show (p : ℝ) + 3 - 1 - 1 = (p : ℝ) + 1 by ring]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
    have hq4 : (q : ℝ) + 4 ≠ 0 := by positivity
    have hq5 : (q : ℝ) + 5 ≠ 0 := by positivity
    field_simp
    ring
  rw [hS]
  set pR : ℝ := (p : ℝ)
  set qR : ℝ := (q : ℝ)
  set D : ℝ := (pR + 1) * (pR + 2) * (qR + 4) * (qR + 5)
  have hD : 0 < D := by positivity
  set c0Full : ℝ := ((pR + 1) * (qR + 5) + (pR + 4) * (qR + 2)) * ((pR + 2) * (qR + 4))
  set c4Num : ℝ := (2 * qR + 5) * (2 * qR + 7) * ((2 * pR + 5) * (2 * pR + 7))
  set c2Num : ℝ :=
    (2 * qR + 5) * (2 * pR + 7) * ((pR + 1) * (qR + 5)) -
      ((qR + 2) * (qR + 4) * ((2 * pR + 5) * (2 * pR + 7)) +
        (pR + 4) * (pR + 2) * ((2 * qR + 5) * (2 * qR + 7)))
  have hc0Full_pos : 0 < c0Full := by positivity
  have hrew :
      (((pR + 1) * (qR + 5) + (pR + 4) * (qR + 2)) / ((pR + 1) * (qR + 5)) +
        ((2 * qR + 5) * (2 * pR + 7) / ((qR + 4) * (pR + 2)) -
          (qR + 2) * (2 * pR + 5) * (2 * pR + 7) / ((qR + 5) * (pR + 1) * (pR + 2)) -
          (pR + 4) * (2 * qR + 5) * (2 * qR + 7) / ((pR + 1) * (qR + 4) * (qR + 5))) * t ^ 2 +
        ((2 * qR + 5) * (2 * qR + 7) * (2 * pR + 5) * (2 * pR + 7) /
          ((qR + 4) * (qR + 5) * (pR + 1) * (pR + 2))) * t ^ 4) =
      (c0Full + c2Num * t ^ 2 + c4Num * t ^ 4) / D := by
    have hp1 : pR + 1 ≠ 0 := by positivity
    have hp2 : pR + 2 ≠ 0 := by positivity
    have hq4 : qR + 4 ≠ 0 := by positivity
    have hq5 : qR + 5 ≠ 0 := by positivity
    field_simp [D, c0Full, c2Num, c4Num]
    ring
  rw [hrew]
  apply div_pos _ hD
  have hdisc_eval : bivEvalR pR qR d3DiscNumCalc = 4 * c0Full * c4Num - c2Num ^ 2 := by
    unfold d3DiscNumCalc
    simp only [bivEvalR_sub, bivEvalR_add, bivEvalR_mul, bivEvalR, uniEvalR, linBiv]
    norm_num
    ring
  have hdisc_pos : 0 < 4 * c0Full * c4Num - c2Num ^ 2 := by
    rw [← hdisc_eval, ← bivEvalR_strip, d3DiscNum_eq_expected]
    have hpR : 0 ≤ pR := Nat.cast_nonneg p
    have hqR : 0 ≤ qR := Nat.cast_nonneg q
    exact bivEvalR_pos_of_const_pos hpR hqR
      d3Expected d3Expected_all_nonneg d3Expected_const_pos
  have hsq : (0 : ℝ) ≤ (2 * c0Full + c2Num * t ^ 2) ^ 2 := sq_nonneg _
  have hid : 4 * c0Full * (c0Full + c2Num * t ^ 2 + c4Num * t ^ 4) =
      (2 * c0Full + c2Num * t ^ 2) ^ 2 + (4 * c0Full * c4Num - c2Num ^ 2) * (t ^ 2) ^ 2 := by
    ring
  have h4 : 0 < 4 * c0Full * (c0Full + c2Num * t ^ 2 + c4Num * t ^ 4) := by
    rw [hid]
    by_cases ht : t = 0
    · subst ht; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]; positivity
    · have ht4_pos : 0 < (t ^ 2) ^ 2 := by positivity
      nlinarith
  nlinarith

/-! ### `d = 4` Positivity Certificate (`169`-Term Bivariate Sum & Cubic Root Analysis) -/

/-- A real cubic `c_6 x^3 + c_4 x^2 + c_2 x + c_0` with `c_0 > 0`, `c_6 > 0`, and `disc3 < 0`
is strictly positive for every `x ≥ 0`. -/
theorem cubic_pos_of_disc_neg {c0 c2 c4 c6 : ℝ}
    (hc0 : 0 < c0) (hc6 : 0 < c6) (hdisc : disc3 c6 c4 c2 c0 < 0) :
    ∀ x : ℝ, 0 ≤ x → 0 < c0 + c2 * x + c4 * x ^ 2 + c6 * x ^ 3 := by
  set f : ℝ[X] := C c6 * X ^ 3 + C c4 * X ^ 2 + C c2 * X + C c0
  have hf_eval : ∀ z : ℝ, f.eval z = c0 + c2 * z + c4 * z ^ 2 + c6 * z ^ 3 := by
    intro z; simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hf_deg : f.natDegree = 3 := by
    have hlead : f.coeff 3 = c6 := by simp [f]
    have hle : f.natDegree ≤ 3 := by dsimp [f]; compute_degree!
    have hge : 3 ≤ f.natDegree := le_natDegree_of_ne_zero (hlead ▸ hc6.ne')
    omega
  have hnot_splits : ¬ f.Splits := by
    intro hs
    exact absurd (splits_cubic_disc3_nonneg hc6.ne' hs) (not_le_of_gt hdisc)
  have hstrict : ∀ x : ℝ, 0 ≤ x → f.eval x ≠ 0 → 0 < f.eval x := by
    intro x hx hne
    by_contra hle
    have hlt : f.eval x < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [hf_eval] at hlt; linarith
      · exact hx_pos
    have h0 : f.eval 0 = c0 := by rw [hf_eval]; ring
    obtain ⟨r1, hr1, hr1_eq⟩ := intermediate_value_Icc' hx_pos.le f.continuous.continuousOn
      ⟨hlt.le, h0.symm ▸ hc0.le⟩
    have hr1_lt : r1 < x := by
      rcases eq_or_lt_of_le hr1.2 with rfl | h
      · linarith
      · exact h
    have hr1_gt : 0 < r1 := by
      rcases eq_or_lt_of_le hr1.1 with h | h
      · rw [← h] at hr1_eq; linarith
      · exact h
    set B : ℝ := max (x + 1) (1 + (|c4| + |c2| + |c0|) / c6)
    have hB_gt : x < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hB_ge1 : 1 ≤ B := le_trans (by linarith : (1 : ℝ) ≤ x + 1) (le_max_left _ _)
    have hB_pos : 0 < f.eval B := by
      rw [hf_eval]
      have hB2 : (1 + (|c4| + |c2| + |c0|) / c6) ≤ B := le_max_right _ _
      have hc4_b : -|c4| * B ^ 2 ≤ c4 * B ^ 2 := by
        nlinarith [neg_abs_le c4, sq_nonneg B]
      have hc2_b : -|c2| * B ^ 2 ≤ c2 * B := by
        have hB_le_B2 : B ≤ B ^ 2 := by nlinarith
        have h1 : -|c2| * B ≤ c2 * B := by nlinarith [neg_abs_le c2]
        have h2 : -|c2| * B ^ 2 ≤ -|c2| * B := by nlinarith [abs_nonneg c2]
        linarith
      have hc0_b : -|c0| * B ^ 2 ≤ c0 := by
        have h1 : (1 : ℝ) ≤ B ^ 2 := by nlinarith
        have h2 : -|c0| ≤ c0 := neg_abs_le c0
        nlinarith [abs_nonneg c0]
      have hmain : (|c4| + |c2| + |c0|) * B ^ 2 < c6 * B ^ 3 := by
        have hmul : (|c4| + |c2| + |c0|) / c6 < B := by linarith
        have hmul2 : (|c4| + |c2| + |c0|) < c6 * B := by
          rw [mul_comm]; exact (div_lt_iff₀ hc6).mp hmul
        have hB2_pos : 0 < B ^ 2 := by positivity
        calc
          (|c4| + |c2| + |c0|) * B ^ 2 < (c6 * B) * B ^ 2 := mul_lt_mul_of_pos_right hmul2 hB2_pos
          _ = c6 * B ^ 3 := by ring
      linarith
    obtain ⟨r2, hr2, hr2_eq⟩ := intermediate_value_Icc hB_gt.le f.continuous.continuousOn
      ⟨hlt.le, hB_pos.le⟩
    have hr2_gt : x < r2 := by
      rcases eq_or_lt_of_le hr2.1 with h | h
      · rw [← h] at hr2_eq; linarith
      · exact h
    set M : ℝ := 1 + (|c4| + |c2| + |c0|) / c6
    have hM_ge1 : 1 ≤ M := by
      have : 0 ≤ (|c4| + |c2| + |c0|) / c6 := by positivity
      linarith
    have hM_neg : f.eval (-M) < 0 := by
      rw [hf_eval]
      have h1 : M ≤ M ^ 2 := by nlinarith
      have h2 : 1 ≤ M ^ 2 := by nlinarith
      have hc4_b : c4 * (-M) ^ 2 ≤ |c4| * M ^ 2 := by
        nlinarith [le_abs_self c4, sq_nonneg M]
      have hc2_b : c2 * (-M) ≤ |c2| * M ^ 2 := by
        have ha : -c2 * M ≤ |c2| * M := by nlinarith [neg_le_abs c2]
        nlinarith [abs_nonneg c2]
      have hc0_b : c0 ≤ |c0| * M ^ 2 := by
        nlinarith [le_abs_self c0, abs_nonneg c0]
      have hmain : (|c4| + |c2| + |c0|) * M ^ 2 < c6 * M ^ 3 := by
        have hmul : (|c4| + |c2| + |c0|) / c6 < M := by linarith
        have hmul2 : (|c4| + |c2| + |c0|) < c6 * M := by
          rw [mul_comm]; exact (div_lt_iff₀ hc6).mp hmul
        nlinarith [sq_nonneg M]
      have hcub : (-M) ^ 3 = -M ^ 3 := by ring
      linarith
    obtain ⟨r3, hr3, hr3_eq⟩ := intermediate_value_Icc (by linarith : -M ≤ 0)
      f.continuous.continuousOn ⟨hM_neg.le, h0.symm ▸ hc0.le⟩
    have hr3_lt : r3 < 0 := by
      rcases eq_or_lt_of_le hr3.2 with h | h
      · rw [h] at hr3_eq; linarith
      · exact h
    have hf_ne : f ≠ 0 := by
      intro h0'; rw [h0', natDegree_zero] at hf_deg; norm_num at hf_deg
    have hmem : ({r3, r1, r2} : Finset ℝ) ⊆ f.roots.toFinset := by
      intro r hr
      rw [Multiset.mem_toFinset, mem_roots hf_ne]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    have hcard_fin : ({r3, r1, r2} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ne_of_lt (lt_trans hr1_lt hr2_gt)]
      · simp [ne_of_lt (lt_trans hr3_lt hr1_gt),
          ne_of_lt (lt_trans hr3_lt (lt_trans hr1_gt (lt_trans hr1_lt hr2_gt)))]
    have hle_roots : 3 ≤ f.roots.card := by
      calc 3 = ({r3, r1, r2} : Finset ℝ).card := hcard_fin.symm
        _ ≤ f.roots.toFinset.card := Finset.card_le_card hmem
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
    have hcard_eq : f.roots.card = f.natDegree :=
      le_antisymm (Polynomial.card_roots' f) (hf_deg ▸ hle_roots)
    exact hnot_splits (splits_iff_card_roots.mpr hcard_eq)
  intro x hx
  rw [← hf_eval x]
  by_cases hne : f.eval x = 0
  · exfalso
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [hf_eval] at hne; linarith
      · exact hx_pos
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hne
    have hf_ne : f ≠ 0 := by
      intro h0'; rw [h0', natDegree_zero] at hf_deg; norm_num at hf_deg
    have hg_ne : g ≠ 0 := by
      intro hg0; rw [hg0, mul_zero] at hg; exact hf_ne hg
    have hg_deg : g.natDegree = 2 := by
      have hdm := natDegree_mul (X_sub_C_ne_zero x) hg_ne
      rw [← hg, hf_deg, natDegree_X_sub_C] at hdm
      omega
    rcases lt_trichotomy (g.eval x) 0 with hg_lt | hg_eq | hg_gt
    · have hcont := g.continuous.tendsto x
      rw [Metric.tendsto_nhds_nhds] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-g.eval x) (by linarith)
      set y := x + min (δ / 2) 1
      have hy_pos : 0 ≤ y := by
        dsimp [y]; linarith [lt_min (by linarith : (0 : ℝ) < δ / 2) one_pos]
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq, show y - x = min (δ / 2) 1 by ring,
          abs_of_pos (lt_min (by linarith) one_pos)]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hgy : g.eval y < 0 := by
        have hd := hδ hy_dist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      have hfy : f.eval y < 0 := by
        rw [hg, eval_mul, eval_sub, eval_X, eval_C]
        have : 0 < y - x := by
          dsimp [y]; linarith [lt_min (by linarith : (0 : ℝ) < δ / 2) one_pos]
        nlinarith
      exact absurd (hstrict y hy_pos hfy.ne) (not_lt_of_gt hfy)
    · obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hg_eq
      have hh_deg : h.natDegree ≤ 1 := by
        by_cases hh0 : h = 0
        · simp [hh0]
        · have hdm := natDegree_mul (X_sub_C_ne_zero x) hh0
          rw [← hh, hg_deg, natDegree_X_sub_C] at hdm
          omega
      have hs : f.Splits := by
        rw [hg, hh]
        exact (Splits.X_sub_C x).mul ((Splits.X_sub_C x).mul (Splits.of_natDegree_le_one hh_deg))
      exact hnot_splits hs
    · have hcont := g.continuous.tendsto x
      rw [Metric.tendsto_nhds_nhds] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont (g.eval x) hg_gt
      set y := x - min (δ / 2) (x / 2)
      have hy_pos : 0 ≤ y := by
        have : min (δ / 2) (x / 2) ≤ x / 2 := min_le_right _ _
        linarith
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq, show y - x = -min (δ / 2) (x / 2) by ring, abs_neg,
          abs_of_pos (lt_min (by linarith) (by linarith))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hgy : 0 < g.eval y := by
        have hd := hδ hy_dist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      have hfy : f.eval y < 0 := by
        rw [hg, eval_mul, eval_sub, eval_X, eval_C]
        have : y - x < 0 := by
          have : 0 < min (δ / 2) (x / 2) := lt_min (by linarith) (by linarith)
          linarith
        nlinarith
      exact absurd (hstrict y hy_pos hfy.ne) (not_lt_of_gt hfy)
  · exact hstrict x hx hne

/-- Exact bivariate integer polynomials `(D, c0, c2, c4, c6)` for `d = 4`. -/
def d4CoeffsCalc : BivPoly × BivPoly × BivPoly × BivPoly × BivPoly :=
  let q2 := linBiv 0 1 2
  let q3 := linBiv 0 1 3
  let q4 := linBiv 0 1 4
  let q5 := linBiv 0 1 5
  let q6 := linBiv 0 1 6
  let tq5 := linBiv 0 2 5
  let tq7 := linBiv 0 2 7
  let tq9 := linBiv 0 2 9
  let p1 := linBiv 1 0 1
  let p2 := linBiv 1 0 2
  let p3 := linBiv 1 0 3
  let p4 := linBiv 1 0 4
  let p5 := linBiv 1 0 5
  let tp5 := linBiv 2 0 5
  let tp7 := linBiv 2 0 7
  let tp9 := linBiv 2 0 9
  let D := bivPolyMul (bivPolyMul (bivPolyMul q4 q5) q6) (bivPolyMul (bivPolyMul p1 p2) p3)
  let a3x := bivPolyMul tq7 tq5
  let a30 := bivPolyNeg (bivPolyMul q2 q4)
  let c3x := bivPolyMul tp7 tp9
  let c30 := bivPolyNeg (bivPolyMul p5 p3)
  let a4x := bivPolyMul tq9 a3x
  let a40 := bivPolyNeg (bivPolyAdd (bivPolyMul tq9 (bivPolyMul q2 q4)) (bivPolyMul q3 (bivPolyMul tq5 q5)))
  let c4x := bivPolyMul tp5 c3x
  let c40 := bivPolyNeg (bivPolyAdd (bivPolyMul tp5 (bivPolyMul p5 p3)) (bivPolyMul p4 (bivPolyMul tp9 p2)))
  let c0 := bivPolyAdd D (bivPolyMul (bivPolyMul a30 q6) (bivPolyMul c30 p1))
  let c2 := bivPolyAdd (bivPolyMul (bivPolyMul tq5 (bivPolyMul q5 q6)) (bivPolyMul tp9 (bivPolyMul p1 p2)))
    (bivPolyAdd (bivPolyMul q6 (bivPolyMul p1 (bivPolyAdd (bivPolyMul a3x c30) (bivPolyMul a30 c3x))))
      (bivPolyMul a40 c40))
  let c4 := bivPolyAdd (bivPolyMul (bivPolyMul q6 p1) (bivPolyMul a3x c3x))
    (bivPolyAdd (bivPolyMul a4x c40) (bivPolyMul a40 c4x))
  let c6 := bivPolyMul a4x c4x
  (D, c0, c2, c4, c6)

/-- Exact negated cubic discriminant `-Δ` numerator for `d = 4`. -/
def d4NegDeltaCalc : BivPoly :=
  let (_, c0, c2, c4, c6) := d4CoeffsCalc
  let a := c6
  let b := c4
  let c := c2
  let dp := c0
  bivPolySub
    (bivPolyAdd
      (bivPolyAdd (bivPolyMul [[27]] (bivPolyMul (bivPolyMul a a) (bivPolyMul dp dp)))
        (bivPolyMul [[4]] (bivPolyMul a (bivPolyMul c (bivPolyMul c c)))))
      (bivPolyMul [[4]] (bivPolyMul (bivPolyMul b (bivPolyMul b b)) dp)))
    (bivPolyAdd (bivPolyMul (bivPolyMul b b) (bivPolyMul c c))
      (bivPolyMul [[18]] (bivPolyMul (bivPolyMul a b) (bivPolyMul c dp))))

/-- Explicit 169-term strictly positive bivariate polynomial for `d = 4`. -/
def d4Expected : BivPoly := [
  [1667428014955027500, 5731399315388281500, 8962361177082511275, 8430938974889383050, 5314003486010433585, 2364335279224836120, 761452824058943121, 178862240181849714, 30413748038935779, 3651051266878176, 293721134779044, 14217885167472, 313167925728],
  [7990706544791607000, 27361119487151966400, 42628490933051920770, 39960021981351814290, 25102082304840960144, 11132645890441318884, 3574325202715983114, 837121746240314010, 141942612200290164, 16993568406607920, 1363558145837688, 65840123410560, 1446748673184],
  [17123703120581286600, 58399653491604918900, 90635146025225044239, 84644589602458500228, 52980513319281826188, 23414938400765123928, 7492574338567213455, 1749125089056011832, 295659484743402522, 35290725152174784, 2823550632628092, 135958473485136, 2979540413712],
  [21773037220989095160, 73956614007331771272, 114328534200748703964, 106364183096626154712, 66328202886736715496, 29208479902909851672, 9313844246348337684, 2166949591193486232, 365088120416346096, 43440235250112432, 3464977911418656, 166353512064768, 3635325004032],
  [18341121242132741052, 62049680216190623448, 95545448442119244024, 88548780315026089746, 55012022358698463228, 24136932794922720846, 7669345513839950835, 1778187606098391774, 298586255049986391, 35412137375977008, 2815745693666184, 134773236048672, 2936567807280],
  [10803681885351635280, 36405504014260450248, 55840487860391086872, 51554408260800061458, 31909433500740073716, 13949470630878841350, 4416573645908860698, 1020457581956369046, 170772242401795860, 20186951133814704, 1600019535745152, 76347009610848, 1658552832576],
  [4569634805085430416, 15338847846330065232, 23437711282665758904, 21557525700167428788, 13293775620987533748, 5790474551461399398, 1826845994299916385, 420635540068495056, 70155045458346708, 8265717286609248, 653043788110512, 31063952521728, 672796297152],
  [1400035690348796592, 4681716696533347128, 7126920836157524832, 6531038002509422220, 4012849280225085084, 1741673415631910166, 547559672274528336, 125644421992128768, 20885094716208912, 2452633421010912, 193154526481536, 9159407859456, 197779684608],
  [308655267411511440, 1028336918890545792, 1559709038918414196, 1424143037418738588, 871916548550688639, 377105383562127444, 118148124492803124, 27018759679268112, 4476255062931216, 523960318166976, 41133060556992, 1944503449344, 41861505024],
  [47789522131663872, 158647050278796528, 239767391679772392, 218155047996314160, 133097367945630960, 57366762358638384, 17912240194396320, 4082615119118304, 674162029135296, 78659769544704, 6155741242368, 290111694336, 6226910208],
  [4935874871597040, 16328384645850288, 24591823653652524, 22298092737989184, 13557786953988024, 5823901880926272, 1812415342856112, 411739224630912, 67771630224576, 7882463158272, 614954467584, 28894205952, 618347520],
  [305505697363776, 1007210878422912, 1511810026125552, 1366197836334912, 827916953547456, 354469806160992, 109953117259776, 24898671772416, 4085333293824, 473686009344, 36842231808, 1725898752, 36827136],
  [8573714557632, 28173081659328, 42148358676720, 37964229087168, 22931684416944, 9786551077440, 3026038792896, 683088581376, 111733032960, 12915735552, 1001548800, 46780416, 995328]
]

private lemma d4NegDelta_eq_expected : bivPolyStrip d4NegDeltaCalc = d4Expected := by decide

private lemma d4Expected_all_nonneg :
    d4Expected.all (fun r => r.all (fun c => decide (0 ≤ c))) = true := by decide

private lemma d4Expected_const_pos : 0 < (d4Expected.headD []).headD 0 := by decide

/-- **Theorem 2(6), `d = 4`:** `0 < Σ_{p, q, 4}(t)` for all `p, q : ℕ` and all `t : ℝ`. -/
theorem Sigma_pq4_pos (p q : ℕ) (t : ℝ) :
    0 < ((Sigma p q 4).map (algebraMap ℚ ℝ)).eval t := by
  set pR : ℝ := (p : ℝ)
  set qR : ℝ := (q : ℝ)
  set D : ℝ := (qR + 4) * (qR + 5) * (qR + 6) * ((pR + 1) * (pR + 2) * (pR + 3))
  set a3x : ℝ := (2 * qR + 7) * (2 * qR + 5)
  set a30 : ℝ := -((qR + 2) * (qR + 4))
  set c3x : ℝ := (2 * pR + 7) * (2 * pR + 9)
  set c30 : ℝ := -((pR + 5) * (pR + 3))
  set a4x : ℝ := (2 * qR + 9) * a3x
  set a40 : ℝ := -((2 * qR + 9) * ((qR + 2) * (qR + 4)) + (qR + 3) * ((2 * qR + 5) * (qR + 5)))
  set c4x : ℝ := (2 * pR + 5) * c3x
  set c40 : ℝ := -((2 * pR + 5) * ((pR + 5) * (pR + 3)) + (pR + 4) * ((2 * pR + 9) * (pR + 2)))
  set c0 : ℝ := D + a30 * (qR + 6) * (c30 * (pR + 1))
  set c2 : ℝ :=
    (2 * qR + 5) * ((qR + 5) * (qR + 6)) * ((2 * pR + 9) * ((pR + 1) * (pR + 2))) +
      (qR + 6) * (pR + 1) * (a3x * c30 + a30 * c3x) + a40 * c40
  set c4 : ℝ := (qR + 6) * (pR + 1) * (a3x * c3x) + (a4x * c40 + a40 * c4x)
  set c6 : ℝ := a4x * c4x
  have hD_pos : 0 < D := by positivity
  have hc0_pos : 0 < c0 := by
    have hprod : 0 < a30 * (qR + 6) * (c30 * (pR + 1)) := by
      have heq : a30 * (qR + 6) * (c30 * (pR + 1)) =
          (qR + 2) * (qR + 4) * (qR + 6) * ((pR + 5) * (pR + 3) * (pR + 1)) := by
        simp only [a30, c30]; ring
      rw [heq]; positivity
    linarith
  have hc6_pos : 0 < c6 := by
    simp only [c6, a4x, c4x, a3x, c3x]; positivity
  have hS :
      ((Sigma p q 4).map (algebraMap ℚ ℝ)).eval t =
        (c0 + c2 * t ^ 2 + c4 * (t ^ 2) ^ 2 + c6 * (t ^ 2) ^ 3) / D := by
    unfold Sigma
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [assocA, remC, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_zero, eval_add, eval_sub, eval_mul,
      eval_C, eval_X, eval_one, eval_zero, eq_ratCast]
    push_cast
    rw [show (p : ℝ) + 4 - 0 - 1 = (p : ℝ) + 3 by ring,
      show (p : ℝ) + 4 - 1 - 1 = (p : ℝ) + 2 by ring,
      show (p : ℝ) + 4 - 2 - 1 = (p : ℝ) + 1 by ring]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
    have hp3 : (p : ℝ) + 3 ≠ 0 := by positivity
    have hq4 : (q : ℝ) + 4 ≠ 0 := by positivity
    have hq5 : (q : ℝ) + 5 ≠ 0 := by positivity
    have hq6 : (q : ℝ) + 6 ≠ 0 := by positivity
    have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp
    simp only [D, c0, c2, c4, c6, a4x, a40, c4x, c40, a3x, a30, c3x, c30]
    ring
  have hneg_disc_eval :
      bivEvalR pR qR d4NegDeltaCalc = -disc3 c6 c4 c2 c0 := by
    have hev_coeffs :
        bivEvalR pR qR d4CoeffsCalc.1 = D ∧
        bivEvalR pR qR d4CoeffsCalc.2.1 = c0 ∧
        bivEvalR pR qR d4CoeffsCalc.2.2.1 = c2 ∧
        bivEvalR pR qR d4CoeffsCalc.2.2.2.1 = c4 ∧
        bivEvalR pR qR d4CoeffsCalc.2.2.2.2 = c6 := by
      simp only [d4CoeffsCalc, bivEvalR_add, bivEvalR_neg, bivEvalR_mul, bivEvalR, uniEvalR, linBiv]
      norm_num
      refine ⟨by ring, by ring, by ring, by ring, by ring⟩
    rcases hev_coeffs with ⟨_, h_c0, h_c2, h_c4, h_c6⟩
    unfold d4NegDeltaCalc
    simp only [bivEvalR_sub, bivEvalR_add, bivEvalR_mul, bivEvalR, uniEvalR]
    norm_num
    rw [h_c0, h_c2, h_c4, h_c6]
    unfold disc3
    ring
  have hneg_disc_pos : 0 < -disc3 c6 c4 c2 c0 := by
    rw [← hneg_disc_eval, ← bivEvalR_strip, d4NegDelta_eq_expected]
    have hpR : 0 ≤ pR := Nat.cast_nonneg p
    have hqR : 0 ≤ qR := Nat.cast_nonneg q
    exact bivEvalR_pos_of_const_pos hpR hqR
      d4Expected d4Expected_all_nonneg d4Expected_const_pos
  have hdisc_neg : disc3 c6 c4 c2 c0 < 0 := by linarith
  rw [hS]
  exact div_pos (cubic_pos_of_disc_neg hc0_pos hc6_pos hdisc_neg (t ^ 2) (sq_nonneg t)) hD_pos

/-! ## Section 4: Theorem 3 (Legendre-Derivative Formula for Paths) -/

/-- Univariate `z`-specialization root operator `R(P)_k = P_{k-1} + P_k + z P_{k+1}`. -/
noncomputable def rootOpZ (P : List (Polynomial ℚ)) : List (Polynomial ℚ) :=
  (List.range (P.length + 1)).map fun k =>
    match k with
    | 0 => P.getD 0 0 + X * P.getD 1 0
    | k' + 1 => P.getD k' 0 + P.getD (k' + 1) 0 + X * P.getD (k' + 2) 0

/-- Open-tree bivariate polynomial `P_{path(p)}(z, t)` as a list of `t^k` coefficients in `ℚ[z]`. -/
noncomputable def pathPoly : ℕ → List (Polynomial ℚ)
  | 0 => [1]
  | p + 1 => rootOpZ (pathPoly p)

/-- Coefficient `B_{p, k}(z) = [t^k] P_{path(p)}(z, t)`. -/
noncomputable def B (p k : ℕ) : Polynomial ℚ :=
  (pathPoly p).getD k 0

private lemma pathPoly_length : ∀ p : ℕ, (pathPoly p).length = p + 1
  | 0 => rfl
  | p + 1 => by
    simp only [pathPoly, rootOpZ, List.length_map, List.length_range, pathPoly_length p]

private lemma B_eq_zero_of_lt {p k : ℕ} (hk : p < k) : B p k = 0 := by
  unfold B
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [pathPoly_length]; omega)]
  rfl

private lemma B_succ_zero (p : ℕ) : B (p + 1) 0 = B p 0 + X * B p 1 := by
  rw [B, pathPoly, rootOpZ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by rw [pathPoly_length]; omega)]
  rfl

private lemma B_succ_succ (p k : ℕ) (hk : k ≤ p) :
    B (p + 1) (k + 1) = B p k + B p (k + 1) + X * B p (k + 2) := by
  rw [B, pathPoly, rootOpZ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by rw [pathPoly_length]; omega)]
  rfl

private lemma B_diag : ∀ p : ℕ, B p p = 1
  | 0 => by simp [B, pathPoly]
  | p + 1 => by
    rw [B_succ_succ p p le_rfl, B_diag p, B_eq_zero_of_lt (by omega), B_eq_zero_of_lt (by omega)]
    ring

private lemma B_one_zero : B 1 0 = 1 := by
  rw [B_succ_zero 0, B_diag 0, B_eq_zero_of_lt (by omega)]
  ring

private lemma B_one_one : B 1 1 = 1 := B_diag 1

private lemma B_natDegree_le : ∀ p k : ℕ, k ≤ p → 2 * (B p k).natDegree ≤ p - k
  | 0, 0, _ => by simp [B, pathPoly]
  | 0, k + 1, hk => by omega
  | p + 1, 0, _ => by
    rw [B_succ_zero]
    by_cases hp : p = 0
    · subst hp; rw [B_diag 0, B_eq_zero_of_lt (by omega)]; simp
    · have h0 := B_natDegree_le p 0 (Nat.zero_le p)
      have h1 := B_natDegree_le p 1 (by omega)
      have hle := natDegree_add_le (B p 0) (X * B p 1)
      have hmul : (X * B p 1).natDegree ≤ 1 + (B p 1).natDegree := by
        grw [natDegree_mul_le, natDegree_X]
      omega
  | p + 1, k + 1, hk => by
    rw [B_succ_succ p k (by omega)]
    have h0 := B_natDegree_le p k (by omega)
    have hle1 := natDegree_add_le (B p k + B p (k + 1)) (X * B p (k + 2))
    have hle2 := natDegree_add_le (B p k) (B p (k + 1))
    have h1 : 2 * (B p (k + 1)).natDegree ≤ p + 1 - (k + 1) := by
      by_cases hkp : k + 1 ≤ p
      · have := B_natDegree_le p (k + 1) hkp; omega
      · rw [B_eq_zero_of_lt (by omega)]; simp
    have h2 : 2 * (X * B p (k + 2)).natDegree ≤ p + 1 - (k + 1) := by
      by_cases hkp : k + 2 ≤ p
      · have := B_natDegree_le p (k + 2) hkp
        have hmul : (X * B p (k + 2)).natDegree ≤ 1 + (B p (k + 2)).natDegree := by
          grw [natDegree_mul_le, natDegree_X]
        omega
      · rw [B_eq_zero_of_lt (by omega)]; simp
    omega

/-- Classical Legendre polynomial `P_n(s) ∈ ℚ[s]` defined via Bonnet's 3-term recurrence. -/
noncomputable def legP : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => X
  | n + 2 =>
    C ((2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) * X * legP (n + 1) -
      C (((n : ℚ) + 1) / ((n : ℚ) + 2)) * legP n

private lemma legP_rec (n : ℕ) :
    C ((n : ℚ) + 2) * legP (n + 2) =
      C (2 * (n : ℚ) + 3) * X * legP (n + 1) - C ((n : ℚ) + 1) * legP n := by
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  rw [legP, mul_sub, ← mul_assoc, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  have h1 : ((n : ℚ) + 2) * ((2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) = 2 * (n : ℚ) + 3 := by field_simp
  have h2 : ((n : ℚ) + 2) * (((n : ℚ) + 1) / ((n : ℚ) + 2)) = (n : ℚ) + 1 := by field_simp
  rw [h1, h2]

private lemma legP_parity : ∀ n : ℕ, (legP n).comp (-X) = (-1 : Polynomial ℚ) ^ n * legP n
  | 0 => by simp [legP]
  | 1 => by simp [legP]
  | n + 2 => by
    have ih1 := legP_parity (n + 1)
    have ih0 := legP_parity n
    rw [legP, sub_comp, mul_comp, mul_comp, C_comp, X_comp, mul_comp, C_comp, ih1, ih0]
    simp only [pow_succ]
    ring

private lemma legP_deriv_pair : ∀ n : ℕ,
    (derivative (legP (n + 1)) - X * derivative (legP n) = C ((n : ℚ) + 1) * legP n) ∧
    (X * derivative (legP (n + 1)) - derivative (legP n) = C ((n : ℚ) + 1) * legP (n + 1))
  | 0 => by simp [legP]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := legP_deriv_pair n
    have hrec := legP_rec n
    have hd := congr_arg Polynomial.derivative hrec
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one] at hd
    have h1 : derivative (legP (n + 2)) - X * derivative (legP (n + 1)) =
        C (((n + 1 : ℕ) : ℚ) + 1) * legP (n + 1) := by
      apply mul_left_cancel₀ (show (C ((n : ℚ) + 2) : Polynomial ℚ) ≠ 0 by
        rw [Ne, C_eq_zero]; positivity)
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one] at hd ih2 ⊢
      linear_combination hd + (C (n : ℚ) + 1) * ih2
    have hlow : (1 - X ^ 2) * derivative (legP (n + 1)) =
        C ((n : ℚ) + 1) * (legP n - X * legP (n + 1)) := by
      simp only [map_add, map_one] at ih1 ih2 ⊢
      linear_combination ih1 - X * ih2
    have h2 : X * derivative (legP (n + 2)) - derivative (legP (n + 1)) =
        C (((n + 1 : ℕ) : ℚ) + 1) * legP (n + 2) := by
      apply mul_left_cancel₀ (show (C ((n : ℚ) + 2) : Polynomial ℚ) ≠ 0 by
        rw [Ne, C_eq_zero]; positivity)
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
        at h1 hlow hrec ⊢
      linear_combination (C (n : ℚ) + 2) * (X * h1 - hlow - hrec)
    exact ⟨h1, h2⟩

private lemma legP_deriv_one_sub_sq (n : ℕ) :
    (1 - X ^ 2) * derivative (legP (n + 1)) = C ((n : ℚ) + 1) * (legP n - X * legP (n + 1)) := by
  obtain ⟨h1, h2⟩ := legP_deriv_pair n
  linear_combination h1 - X * h2

private lemma legP_ode : ∀ n : ℕ,
    (1 - X ^ 2) * derivative (derivative (legP n)) - C 2 * X * derivative (legP n) +
      C ((n : ℚ) * ((n : ℚ) + 1)) * legP n = 0
  | 0 => by simp [legP]
  | n + 1 => by
    have hlow := legP_deriv_one_sub_sq n
    have hd := congr_arg Polynomial.derivative hlow
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_C,
      zero_mul, zero_add, derivative_X, Nat.cast_ofNat, C_ofNat] at hd
    have h2 := (legP_deriv_pair n).2
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
      at hd h2 ⊢
    linear_combination hd - (C (n : ℚ) + 1) * h2

private lemma legP_ode_iter (n : ℕ) : ∀ k : ℕ,
    (1 - X ^ 2) * (derivative^[k + 2] (legP n)) -
      C (2 * ((k : ℚ) + 1)) * X * (derivative^[k + 1] (legP n)) +
      C (((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1)) * (derivative^[k] (legP n)) = 0
  | 0 => by
    simpa [Nat.cast_zero, sub_zero, zero_add, mul_one] using legP_ode n
  | k + 1 => by
    have ih := legP_ode_iter n k
    have hd := congr_arg Polynomial.derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_one, derivative_X_pow,
      derivative_C, zero_mul, zero_add, derivative_X, mul_one, derivative_zero, Nat.cast_ofNat,
      C_ofNat] at hd
    simp only [Function.iterate_succ_apply'] at hd ⊢
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_ofNat, map_one]
      at hd ⊢
    linear_combination hd

private lemma legP_deriv_shift (n : ℕ) : ∀ k : ℕ,
    derivative^[k + 1] (legP (n + 1)) =
      X * derivative^[k + 1] (legP n) + C ((n : ℚ) + (k : ℚ) + 1) * derivative^[k] (legP n)
  | 0 => by
    have h1 := (legP_deriv_pair n).1
    simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero,
      add_zero]
    linear_combination h1
  | k + 1 => by
    have ih := legP_deriv_shift n k
    have hd := congr_arg Polynomial.derivative ih
    simp only [derivative_add, derivative_mul, derivative_X, one_mul, derivative_C, zero_mul,
      zero_add] at hd
    simp only [Function.iterate_succ_apply'] at hd ⊢
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one] at hd ⊢
    linear_combination hd

private lemma legP_deg_and_lc : ∀ n : ℕ,
    (legP n).natDegree = n ∧
      (legP n).leadingCoeff = ((2 * n).factorial : ℚ) / (2 ^ n * ((n.factorial : ℚ) ^ 2))
  | 0 => by simp [legP]
  | 1 => by simp [legP]
  | n + 2 => by
    obtain ⟨hd1, hlc1⟩ := legP_deg_and_lc (n + 1)
    obtain ⟨hd0, _⟩ := legP_deg_and_lc n
    set A : Polynomial ℚ := C ((2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) * X * legP (n + 1)
    set B_t : Polynomial ℚ := C (((n : ℚ) + 1) / ((n : ℚ) + 2)) * legP n
    have hA_eq : A = (C ((2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) * X) * legP (n + 1) := by
      simp only [A, mul_assoc]
    have hCX_deg : (C ((2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) * X).natDegree = 1 := by
      rw [natDegree_C_mul_X _ (by positivity)]
    have hCX_lc : (C ((2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) * X).leadingCoeff =
        (2 * (n : ℚ) + 3) / ((n : ℚ) + 2) := by
      simp
    have hA_deg : A.natDegree = n + 2 := by
      rw [hA_eq, natDegree_mul' (by rw [hCX_lc, hlc1]; positivity), hCX_deg, hd1]
      omega
    have hA_lc : A.leadingCoeff = ((2 * (n + 2)).factorial : ℚ) /
        (2 ^ (n + 2) * (((n + 2).factorial : ℚ) ^ 2)) := by
      rw [hA_eq, leadingCoeff_mul, hCX_lc, hlc1]
      have hfac1 : ((2 * (n + 2)).factorial : ℚ) =
          (2 * (n : ℚ) + 4) * (2 * (n : ℚ) + 3) * ((2 * (n + 1)).factorial : ℚ) := by
        rw [show 2 * (n + 2) = 2 * (n + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfac2 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac1, hfac2, pow_succ]
      have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
      have hnf : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      ring
    have hB_deg : B_t.natDegree < A.natDegree := by
      have hle : B_t.natDegree ≤ n := by
        dsimp only [B_t]
        grw [natDegree_C_mul_le, hd0]
      omega
    have hneg_deg : (-B_t).natDegree < A.natDegree := by rwa [natDegree_neg]
    have hleg_eq : legP (n + 2) = A + (-B_t) := sub_eq_add_neg A B_t
    have hdeg_eq : (legP (n + 2)).natDegree = n + 2 := by
      rw [hleg_eq, natDegree_add_eq_left_of_natDegree_lt hneg_deg, hA_deg]
    refine ⟨hdeg_eq, ?_⟩
    have hlcA : A.coeff (n + 2) = A.leadingCoeff := by rw [← hA_deg, leadingCoeff]
    rw [leadingCoeff, hdeg_eq, hleg_eq, coeff_add, coeff_neg,
      coeff_eq_zero_of_natDegree_lt (by omega : B_t.natDegree < n + 2), neg_zero, add_zero,
      hlcA, hA_lc]

private lemma iteratedDeriv_top : ∀ (p : ℕ) (f : Polynomial ℚ), f.natDegree = p →
    derivative^[p] f = C ((p.factorial : ℚ) * f.leadingCoeff)
  | 0, f, hf => by
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [leadingCoeff, hf]
    exact eq_C_of_natDegree_eq_zero hf
  | p + 1, f, hf => by
    rw [Function.iterate_succ_apply]
    have hdeg_d : (derivative f).natDegree = p := by
      rw [natDegree_derivative, hf]; simp
    have hlc_d : (derivative f).leadingCoeff = ((p : ℚ) + 1) * f.leadingCoeff := by
      rw [leadingCoeff_derivative, hf]; push_cast; ring
    rw [iteratedDeriv_top p (derivative f) hdeg_d, hlc_d, Nat.factorial_succ]
    congr 1; push_cast; ring

private lemma legP_top_deriv (n : ℕ) :
    derivative^[n] (legP n) = C (((2 * n).factorial : ℚ) / (2 ^ n * (n.factorial : ℚ))) := by
  obtain ⟨hd, hlc⟩ := legP_deg_and_lc n
  rw [iteratedDeriv_top n (legP n) hd, hlc]
  congr 1
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma iterate_deriv_comp_neg_X (f : Polynomial ℚ) : ∀ k : ℕ,
    derivative^[k] (f.comp (-X)) = (-1 : Polynomial ℚ) ^ k * (derivative^[k] f).comp (-X)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_deriv_comp_neg_X f k, derivative_mul,
      derivative_pow, derivative_neg, derivative_one, neg_zero, mul_zero, zero_mul, zero_add]
    have hcomp : derivative ((derivative^[k] f).comp (-X)) =
        (derivative^[k + 1] f).comp (-X) * (-1) := by
      rw [derivative_comp, Function.iterate_succ_apply']
      simp
    rw [hcomp, pow_succ]
    ring

private lemma legP_subtop_deriv (n : ℕ) :
    derivative^[n] (legP (n + 1)) =
      C (((2 * (n + 1)).factorial : ℚ) / (2 ^ (n + 1) * ((n + 1).factorial : ℚ))) * X := by
  set c : ℚ := ((2 * (n + 1)).factorial : ℚ) / (2 ^ (n + 1) * ((n + 1).factorial : ℚ))
  set g : Polynomial ℚ := derivative^[n] (legP (n + 1))
  have hg_deriv : derivative g = C c := by
    have h := legP_top_deriv (n + 1)
    rwa [Function.iterate_succ_apply'] at h
  have hg_deg : g.natDegree ≤ 1 := by
    have h1 := natDegree_iterate_derivative (legP (n + 1)) n
    rw [(legP_deg_and_lc (n + 1)).1] at h1
    change g.natDegree ≤ n + 1 - n at h1
    omega
  have hg_zero : g.eval 0 = 0 := by
    have hpar := congr_arg (fun p => derivative^[n] p) (legP_parity (n + 1))
    rw [iterate_deriv_comp_neg_X] at hpar
    have hpow : (-1 : Polynomial ℚ) ^ (n + 1) = C ((-1 : ℚ) ^ (n + 1)) := by
      simp [map_pow]
    rw [hpow, iterate_derivative_C_mul] at hpar
    have hev := congr_arg (fun p => p.eval 0) hpar
    simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_comp, eval_X, neg_zero] at hev
    rw [pow_succ] at hev
    have hnz : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    change (-1 : ℚ) ^ n * g.eval 0 = (-1 : ℚ) ^ n * (-1 : ℚ) * g.eval 0 at hev
    have hev' : (-1 : ℚ) ^ n * (g.eval 0 * (-1)) = (-1 : ℚ) ^ n * g.eval 0 := by
      linear_combination -hev
    have hneg : g.eval 0 * (-1) = g.eval 0 := mul_left_cancel₀ hnz hev'
    linarith
  ext k
  rcases k with _ | _ | k
  · rw [← coeff_zero_eq_eval_zero] at hg_zero
    simp [hg_zero]
  · have h1 : g.coeff 1 = (derivative g).coeff 0 := by simp [coeff_derivative]
    rw [h1, hg_deriv]
    simp
  · have hk1 : g.natDegree < k + 2 := by omega
    have hk2 : (C c * X).natDegree < k + 2 := by
      have hle : (C c * X).natDegree ≤ 1 := by grw [natDegree_C_mul_le, natDegree_X_le]
      omega
    rw [coeff_eq_zero_of_natDegree_lt hk1, coeff_eq_zero_of_natDegree_lt hk2]

/-- Cleared-denominator `s^m * f((s^2 - 1)/(4s^2))` as a polynomial in `s`. -/
noncomputable def evalInS (m : ℕ) (f : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    C (f.coeff j * (1 / 4 : ℚ) ^ j) * X ^ (m - 2 * j) * (X ^ 2 - 1) ^ j

/-- Explicit prefactor `c_{p, k} = p! * 2^{k+1} * (k+1) / (p + k + 2)!`. -/
noncomputable def cPK (p k : ℕ) : ℚ :=
  (p.factorial : ℚ) * (2 : ℚ) ^ (k + 1) * ((k : ℚ) + 1) / ((p + k + 2).factorial : ℚ)

private lemma evalInS_zero (m : ℕ) : evalInS m 0 = 0 := by
  simp [evalInS]

private lemma evalInS_one (m : ℕ) : evalInS m 1 = X ^ m := by
  unfold evalInS
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [coeff_one, hj]
  · intro h0
    simp at h0

private lemma evalInS_add (m : ℕ) (f g : Polynomial ℚ) :
    evalInS m (f + g) = evalInS m f + evalInS m g := by
  unfold evalInS
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_add, add_mul, map_add]
  ring

private lemma evalInS_shift {m M : ℕ} {f : Polynomial ℚ}
    (hdeg : 2 * f.natDegree ≤ m) (hm : m ≤ M) :
    evalInS M f = X ^ (M - m) * evalInS m f := by
  unfold evalInS
  rw [Finset.mul_sum]
  have hsub : m / 2 + 1 ≤ M / 2 + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hsub)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h2j : 2 * j ≤ m := by omega
    have hpow : (X : Polynomial ℚ) ^ (M - 2 * j) = X ^ (M - m) * X ^ (m - 2 * j) := by
      rw [← pow_add, show M - m + (m - 2 * j) = M - 2 * j by omega]
    rw [hpow]
    ring
  · intro j hjM hjm
    rw [Finset.mem_range] at hjM hjm
    have hgt : f.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt]
    simp

private lemma evalInS_X_mul (m : ℕ) (f : Polynomial ℚ) :
    evalInS (m + 2) (X * f) = C (1 / 4 : ℚ) * (X ^ 2 - 1) * evalInS m f := by
  unfold evalInS
  rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [coeff_X_mul_zero, zero_mul, map_zero, pow_zero, mul_one, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_X_mul, show m + 2 - 2 * (j + 1) = m - 2 * j by omega, pow_succ, pow_succ]
  simp only [map_mul]
  ring

private lemma cPK_ratio_zero (q : ℕ) :
    cPK q 0 = (((q : ℚ) + 3) / ((q : ℚ) + 1)) * cPK (q + 1) 0 ∧
    (1 / 4 : ℚ) * cPK q 1 = (1 / ((q : ℚ) + 1)) * cPK (q + 1) 0 := by
  unfold cPK
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hqf : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have h1f : ((q + 1).factorial : ℚ) = ((q : ℚ) + 1) * (q.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2f : ((q + 2).factorial : ℚ) = ((q : ℚ) + 2) * ((q + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h3f : ((q + 3).factorial : ℚ) = ((q : ℚ) + 3) * ((q + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h4f : ((q + 1 + 1 + 2).factorial : ℚ) = ((q : ℚ) + 4) * ((q + 3).factorial : ℚ) := by
    rw [show q + 1 + 1 + 2 = q + 3 + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have h3nz : ((q + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2nz : ((q + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  constructor
  · simp only [zero_add, Nat.cast_zero, pow_one, mul_one]
    rw [show q + 1 + 2 = q + 3 by omega, h1f, h3f]
    field_simp
  · simp only [Nat.cast_one]
    rw [show q + 1 + 2 = q + 3 by omega, show q + 1 + 0 + 2 = q + 3 by omega, h1f]
    field_simp
    ring

private lemma cPK_ratio_succ (q k' : ℕ) :
    let u : ℚ := cPK q (k' + 1) / (2 * ((k' : ℚ) + 2) * ((q : ℚ) + (k' : ℚ) + 4))
    cPK q k' = (((q : ℚ) + (k' : ℚ) + 3) * ((k' : ℚ) + 1) * ((q : ℚ) + (k' : ℚ) + 4)) * u ∧
    cPK q (k' + 1) = (2 * ((k' : ℚ) + 2) * ((q : ℚ) + (k' : ℚ) + 4)) * u ∧
    (1 / 4 : ℚ) * cPK q (k' + 2) = ((k' : ℚ) + 3) * u ∧
    cPK (q + 1) (k' + 1) = (2 * ((q : ℚ) + 1) * ((k' : ℚ) + 2)) * u := by
  intro u
  dsimp only [u]
  unfold cPK
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k' : ℚ) + 2 ≠ 0 := by positivity
  have hqk4 : (q : ℚ) + (k' : ℚ) + 4 ≠ 0 := by positivity
  have hqf : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hq1f : ((q + 1).factorial : ℚ) = ((q : ℚ) + 1) * (q.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((q + (k' + 1) + 2).factorial : ℚ) =
      ((q : ℚ) + (k' : ℚ) + 3) * ((q + k' + 2).factorial : ℚ) := by
    rw [show q + (k' + 1) + 2 = q + k' + 2 + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf4 : ((q + (k' + 2) + 2).factorial : ℚ) =
      ((q : ℚ) + (k' : ℚ) + 4) * ((q + (k' + 1) + 2).factorial : ℚ) := by
    rw [show q + (k' + 2) + 2 = q + (k' + 1) + 2 + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hf4' : ((q + 1 + (k' + 1) + 2).factorial : ℚ) =
      ((q : ℚ) + (k' : ℚ) + 4) * ((q + (k' + 1) + 2).factorial : ℚ) := by
    rw [show q + 1 + (k' + 1) + 2 = q + (k' + 1) + 2 + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hnz2 : ((q + k' + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf3]; push_cast [Nat.cast_add, Nat.cast_one]; rw [pow_succ]; field_simp; ring
  · field_simp
  · rw [hf4]; push_cast [Nat.cast_add, Nat.cast_one]; rw [pow_succ]; field_simp; ring
  · rw [hq1f, hf4']; field_simp

/-- **Theorem 3 (Path Legendre-Derivative Formula):** For all `p ≥ 1` and `0 ≤ k ≤ p`,
clearing denominators in `B_{p,k}((s^2 - 1)/(4s^2))` yields `c_{p,k} * P_{p+1}^{(k+1)}(s)`. -/
theorem theorem3_path_legendre : ∀ p : ℕ, 1 ≤ p → ∀ k : ℕ, k ≤ p →
    evalInS (p - k) (B p k) = C (cPK p k) * (derivative^[k + 1] (legP (p + 1)))
  | 0, hp, _, _ => by omega
  | 1, _, k, hk => by
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [show 1 - 0 = 1 by rfl, B_one_zero, evalInS_one]
      have hleg2 : legP 2 = C (3 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) := by
        simp only [legP, Nat.cast_zero, mul_zero, zero_add]
        ring
      have hderiv : derivative^[1] (legP 2) = C (3 : ℚ) * X := by
        rw [Function.iterate_one, hleg2, derivative_sub, derivative_C, sub_zero,
          derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
        rw [← mul_assoc, ← C_mul]
        norm_num
      have hc : cPK 1 0 = 1 / 3 := by unfold cPK; norm_num [Nat.factorial]
      rw [hderiv, hc, ← mul_assoc, ← C_mul]
      norm_num
    · rw [show 1 - 1 = 0 by rfl, B_one_one, evalInS_one, pow_zero]
      have htop := legP_top_deriv 2
      have hval : ((2 * 2).factorial : ℚ) / (2 ^ 2 * ((Nat.factorial 2) : ℚ)) = 3 := by
        norm_num [Nat.factorial]
      rw [hval] at htop
      have hc : cPK 1 1 = 1 / 3 := by unfold cPK; norm_num [Nat.factorial]
      rw [htop, hc, ← C_mul]
      norm_num
  | p + 2, _, k, hk => by
    set q : ℕ := p + 1
    have hq : 1 ≤ q := by omega
    by_cases hkq : k = q + 1
    · subst hkq
      rw [Nat.sub_self, B_diag (q + 1), evalInS_one, pow_zero, legP_top_deriv (q + 2), ← C_mul]
      have hprod : cPK (q + 1) (q + 1) *
          (((2 * (q + 2)).factorial : ℚ) / (2 ^ (q + 2) * ((q + 2).factorial : ℚ))) = 1 := by
        unfold cPK
        have hfac : ((q + 2).factorial : ℚ) = ((q : ℚ) + 2) * ((q + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h2nz : ((2 : ℚ) ^ (q + 2)) ≠ 0 := by positivity
        have hfnz : ((q + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2fnz : ((2 * (q + 2)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show q + 1 + (q + 1) + 2 = 2 * (q + 2) by omega,
          show q + 1 + 1 = q + 2 by omega, hfac]
        push_cast
        field_simp
        ring
      rw [hprod, map_one]
    · rcases k with _ | k'
      · -- Case `k = 0`
        rw [Nat.sub_zero, B_succ_zero q, evalInS_add]
        have hdeg0 : 2 * (B q 0).natDegree ≤ q := B_natDegree_le q 0 (Nat.zero_le q)
        rw [evalInS_shift hdeg0 (Nat.le_succ q), show q.succ - q = 1 by omega, pow_one]
        have hqsub : q + 1 = (q - 1) + 2 := by omega
        rw [hqsub, evalInS_X_mul, ← hqsub]
        have ih0 := theorem3_path_legendre q hq 0 (Nat.zero_le q)
        have ih1 := theorem3_path_legendre q hq 1 hq
        rw [Nat.sub_zero] at ih0
        rw [ih0, ih1]
        obtain ⟨hc0, hc1⟩ := cPK_ratio_zero q
        set u : ℚ := cPK (q + 1) 0 / ((q : ℚ) + 1)
        have hu0 : cPK q 0 = ((q : ℚ) + 3) * u := by
          dsimp only [u]; rw [hc0]; ring
        have hu1 : (1 / 4 : ℚ) * cPK q 1 = u := by
          dsimp only [u]; rw [hc1]; ring
        have hu2 : cPK (q + 1) 0 = ((q : ℚ) + 1) * u := by
          dsimp only [u]
          have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
          field_simp
        have hode := legP_ode_iter (q + 1) 0
        have hshift := legP_deriv_shift (q + 1) 0
        rw [show q + 1 + 1 = q + 2 by omega] at hshift
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero,
          zero_add, mul_one, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat,
          map_one, map_zero] at hode hshift
        have hpoly : C (((q : ℚ) + 3)) * X * derivative^[1] (legP (q + 1)) +
            (X ^ 2 - 1) * derivative^[2] (legP (q + 1)) =
            C ((q : ℚ) + 1) * derivative^[1] (legP (q + 2)) := by
          simp only [map_add, map_ofNat, map_one]
          linear_combination -hode - (C (q : ℚ) + 1) * hshift
        have hlhs : X * (C (cPK q 0) * derivative^[1] (legP (q + 1))) +
            C (1 / 4 : ℚ) * (X ^ 2 - 1) * (C (cPK q 1) * derivative^[2] (legP (q + 1))) =
            C u * (C ((q : ℚ) + 3) * X * derivative^[1] (legP (q + 1)) +
              (X ^ 2 - 1) * derivative^[2] (legP (q + 1))) := by
          calc X * (C (cPK q 0) * derivative^[1] (legP (q + 1))) +
              C (1 / 4 : ℚ) * (X ^ 2 - 1) * (C (cPK q 1) * derivative^[2] (legP (q + 1)))
              = C (cPK q 0) * X * derivative^[1] (legP (q + 1)) +
                C ((1 / 4 : ℚ) * cPK q 1) * (X ^ 2 - 1) * derivative^[2] (legP (q + 1)) := by
                rw [map_mul]; ring
            _ = C (((q : ℚ) + 3) * u) * X * derivative^[1] (legP (q + 1)) +
                C u * (X ^ 2 - 1) * derivative^[2] (legP (q + 1)) := by
                rw [hu0, hu1]
            _ = C u * (C ((q : ℚ) + 3) * X * derivative^[1] (legP (q + 1)) +
                (X ^ 2 - 1) * derivative^[2] (legP (q + 1))) := by
                rw [map_mul]; ring
        rw [hlhs, hpoly, hu2, map_mul]
        ring
      · -- Case `k = k' + 1`, with `k' + 1 ≤ q`
        have hk'q : k' + 1 ≤ q := by omega
        rw [show q + 1 - (k' + 1) = q - k' by omega, B_succ_succ q k' (by omega),
          evalInS_add, evalInS_add]
        have hdeg1 : 2 * (B q (k' + 1)).natDegree ≤ q - (k' + 1) := B_natDegree_le q (k' + 1) hk'q
        rw [evalInS_shift hdeg1 (by omega), show q - k' - (q - (k' + 1)) = 1 by omega, pow_one]
        have hXterm : evalInS (q - k') (X * B q (k' + 2)) =
            C (1 / 4 * cPK q (k' + 2)) * (X ^ 2 - 1) * derivative^[k' + 3] (legP (q + 1)) := by
          by_cases hk2 : k' + 2 ≤ q
          · rw [show q - k' = (q - (k' + 2)) + 2 by omega, evalInS_X_mul,
              theorem3_path_legendre q hq (k' + 2) hk2]
            rw [show k' + 2 + 1 = k' + 3 by omega, map_mul]
            ring
          · have hlt : q < k' + 2 := by omega
            rw [B_eq_zero_of_lt hlt, mul_zero, evalInS_zero]
            have hzero : derivative^[k' + 3] (legP (q + 1)) = 0 := by
              apply iterate_derivative_eq_zero
              rw [(legP_deg_and_lc (q + 1)).1]
              omega
            rw [hzero, mul_zero]
        have ihA := theorem3_path_legendre q hq k' (by omega)
        have ihB := theorem3_path_legendre q hq (k' + 1) hk'q
        rw [ihA, ihB, hXterm]
        obtain ⟨hc0, hc1, hc2, hc3⟩ := cPK_ratio_succ q k'
        set u : ℚ := cPK q (k' + 1) / (2 * ((k' : ℚ) + 2) * ((q : ℚ) + (k' : ℚ) + 4))
        change C (cPK q k') * derivative^[k' + 1] (legP (q + 1)) +
            X * (C (cPK q (k' + 1)) * derivative^[k' + 2] (legP (q + 1))) +
            C (1 / 4 * cPK q (k' + 2)) * (X ^ 2 - 1) * derivative^[k' + 3] (legP (q + 1)) =
            C (cPK (q + 1) (k' + 1)) * derivative^[k' + 2] (legP (q + 2))
        rw [hc0, hc1, hc2, hc3]
        have hode := legP_ode_iter (q + 1) (k' + 1)
        have hshift := legP_deriv_shift (q + 1) (k' + 1)
        rw [show k' + 1 + 2 = k' + 3 by omega, show k' + 1 + 1 = k' + 2 by omega] at hode
        rw [show k' + 1 + 1 = k' + 2 by omega, show q + 1 + 1 = q + 2 by omega] at hshift
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_ofNat, map_one]
          at hode hshift
        have hpoly : C (((q : ℚ) + (k' : ℚ) + 3) * ((k' : ℚ) + 1) * ((q : ℚ) + (k' : ℚ) + 4)) *
              derivative^[k' + 1] (legP (q + 1)) +
            C (2 * ((k' : ℚ) + 2) * ((q : ℚ) + (k' : ℚ) + 4)) * X *
              derivative^[k' + 2] (legP (q + 1)) +
            C ((k' : ℚ) + 3) * (X ^ 2 - 1) * derivative^[k' + 3] (legP (q + 1)) =
            C (2 * ((q : ℚ) + 1) * ((k' : ℚ) + 2)) * derivative^[k' + 2] (legP (q + 2)) := by
          simp only [map_add, map_mul, map_ofNat, map_one]
          linear_combination -(C (k' : ℚ) + 3) * hode -
            2 * (C (q : ℚ) + 1) * (C (k' : ℚ) + 2) * hshift
        have hlhs : C ((((q : ℚ) + (k' : ℚ) + 3) * ((k' : ℚ) + 1) * ((q : ℚ) + (k' : ℚ) + 4)) * u) *
              derivative^[k' + 1] (legP (q + 1)) +
            X * (C ((2 * ((k' : ℚ) + 2) * ((q : ℚ) + (k' : ℚ) + 4)) * u) *
              derivative^[k' + 2] (legP (q + 1))) +
            C (((k' : ℚ) + 3) * u) * (X ^ 2 - 1) * derivative^[k' + 3] (legP (q + 1)) =
            C u * (C (((q : ℚ) + (k' : ℚ) + 3) * ((k' : ℚ) + 1) * ((q : ℚ) + (k' : ℚ) + 4)) *
                derivative^[k' + 1] (legP (q + 1)) +
              C (2 * ((k' : ℚ) + 2) * ((q : ℚ) + (k' : ℚ) + 4)) * X *
                derivative^[k' + 2] (legP (q + 1)) +
              C ((k' : ℚ) + 3) * (X ^ 2 - 1) * derivative^[k' + 3] (legP (q + 1))) := by
          simp only [map_mul]; ring
        rw [hlhs, hpoly]
        simp only [map_mul]
        ring

/-! ## Section 5: Theorem 4 (`1`-Step Root-Operator Real-Rootedness Preservation) -/

/-- The `1`-step root-operator `R(P)_k = P_{k-1} + P_k + z P_{k+1}` over `ℝ[X]`
(with `P_{-1} = 0`). -/
noncomputable def rootOpR (P : ℕ → ℝ[X]) (k : ℕ) : ℝ[X] :=
  (if k = 0 then 0 else P (k - 1)) + P k + X * P (k + 1)

/-- Predicate stating that every coefficient of `f : ℝ[X]` is nonnegative. -/
def NonnegCoeffs (f : ℝ[X]) : Prop :=
  ∀ n : ℕ, 0 ≤ f.coeff n

/-- `SortedRoots f r` means `r : Fin f.natDegree → ℝ` is strictly increasing and
lists the multiset of roots of `f` with multiplicity. -/
def SortedRoots (f : ℝ[X]) (r : Fin f.natDegree → ℝ) : Prop :=
  StrictMono r ∧ f.roots = Multiset.ofList (List.ofFn r)

/-- Strict interlacing `Q ≼ P`: `Q` and `P` have positive leading coefficients,
`deg P - deg Q ∈ {0, 1}`, and their strictly increasing root lists strictly interlace
with largest root of `Q` strictly left of largest root of `P`. -/
def StrictInterlaces (Q P : ℝ[X]) : Prop :=
  0 < Q.leadingCoeff ∧ 0 < P.leadingCoeff ∧
  Q.natDegree ≤ P.natDegree ∧ P.natDegree ≤ Q.natDegree + 1 ∧
  ∃ (s : Fin Q.natDegree → ℝ) (r : Fin P.natDegree → ℝ),
    SortedRoots Q s ∧ SortedRoots P r ∧
    (∀ (h1 : Q.natDegree = P.natDegree),
      (∀ i : Fin Q.natDegree, s i < r ⟨i.1, by omega⟩) ∧
      (∀ (i : Fin Q.natDegree) (hi : i.1 + 1 < Q.natDegree),
        r ⟨i.1, by omega⟩ < s ⟨i.1 + 1, hi⟩)) ∧
    (∀ (h2 : P.natDegree = Q.natDegree + 1),
      (∀ i : Fin Q.natDegree, r ⟨i.1, by omega⟩ < s i) ∧
      (∀ i : Fin Q.natDegree, s i < r ⟨i.1 + 1, by omega⟩))

private lemma list_prod_ofFn : ∀ (n : ℕ) (g : Fin n → ℝ), (List.ofFn g).prod = ∏ i : Fin n, g i
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn n (fun i => g i.succ)]

private lemma sortedRoots_unique {f : ℝ[X]} {r₁ r₂ : Fin f.natDegree → ℝ}
    (h₁ : SortedRoots f r₁) (h₂ : SortedRoots f r₂) : r₁ = r₂ := by
  have hperm : List.Perm (List.ofFn r₁) (List.ofFn r₂) :=
    Multiset.coe_eq_coe.mp (h₁.2.symm.trans h₂.2)
  have hp1 : (List.ofFn r₁).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_ofFn]; exact h₁.1 hij
  have hp2 : (List.ofFn r₂).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_ofFn]; exact h₂.1 hij
  have heq : List.ofFn r₁ = List.ofFn r₂ :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h12 h21 => absurd (lt_trans h12 h21) (lt_irrefl _))
      hp1 hp2 hperm
  ext i
  have hget := congr_arg (fun l : List ℝ => l[i.1]?) heq
  simpa using hget

private lemma sortedRoots_splits {f : ℝ[X]} {r : Fin f.natDegree → ℝ} (hr : SortedRoots f r) :
    f.Splits := by
  rw [splits_iff_card_roots, hr.2, Multiset.coe_card, List.length_ofFn]

private lemma sortedRoots_eval_eq {f : ℝ[X]} {r : Fin f.natDegree → ℝ}
    (hr : SortedRoots f r) (x : ℝ) :
    f.eval x = f.leadingCoeff * ∏ i : Fin f.natDegree, (x - r i) := by
  have hsp : f.Splits := sortedRoots_splits hr
  rw [hsp.eval_eq_prod_roots, hr.2, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
    list_prod_ofFn]
  rfl

private lemma nonnegCoeffs_add {f g : ℝ[X]} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f + g) := fun n => by
  rw [coeff_add]; exact add_nonneg (hf n) (hg n)

private lemma nonnegCoeffs_X_mul {f : ℝ[X]} (hf : NonnegCoeffs f) :
    NonnegCoeffs (X * f) := fun n => by
  rcases n with _ | n
  · simp
  · simpa [coeff_X_mul] using hf n

private lemma nonnegCoeffs_eval_nonneg {f : ℝ[X]} (hf : NonnegCoeffs f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f.eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (pow_nonneg hx i)

private lemma nonnegCoeffs_eval_zero_pos {f : ℝ[X]} (hlc : 0 < f.leadingCoeff)
    (hf : NonnegCoeffs f) (hneg : ∀ z ∈ f.roots, z < 0) : 0 < f.eval 0 := by
  have hne : f ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hlc)
  have h0_nn : 0 ≤ f.eval 0 := nonnegCoeffs_eval_nonneg hf le_rfl
  refine lt_of_le_of_ne h0_nn ?_
  intro h0
  have hroot : (0 : ℝ) ∈ f.roots := (mem_roots hne).mpr h0.symm
  exact lt_irrefl (0 : ℝ) (hneg 0 hroot)

private lemma nonnegCoeffs_add_natDegree {f g : ℝ[X]} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g)
    (hf_lc : 0 < f.leadingCoeff) (hg_lc : 0 < g.leadingCoeff) :
    (f + g).natDegree = max f.natDegree g.natDegree ∧ 0 < (f + g).leadingCoeff := by
  set m : ℕ := max f.natDegree g.natDegree
  have hle : (f + g).natDegree ≤ m := natDegree_add_le f g
  have hpos : 0 < (f + g).coeff m := by
    rw [coeff_add]
    rcases le_total f.natDegree g.natDegree with hfg | hgf
    · have hm : m = g.natDegree := max_eq_right hfg
      rw [hm]
      exact add_pos_of_nonneg_of_pos (hf g.natDegree) hg_lc
    · have hm : m = f.natDegree := max_eq_left hgf
      rw [hm]
      exact add_pos_of_pos_of_nonneg hf_lc (hg f.natDegree)
  have hge : m ≤ (f + g).natDegree := le_natDegree_of_ne_zero (ne_of_gt hpos)
  have heq : (f + g).natDegree = m := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [leadingCoeff, heq]
  exact hpos

private lemma prod_sub_sign {d k : ℕ} (hk : k ≤ d) (u : Fin d → ℝ) (x : ℝ)
    (hlt : ∀ i : Fin d, i.1 < d - k → u i < x)
    (hgt : ∀ i : Fin d, d - k ≤ i.1 → x < u i) :
    0 < (-1 : ℝ) ^ k * ∏ i : Fin d, (x - u i) := by
  have hcard : (Finset.univ.filter (fun i : Fin d => d - k ≤ i.1)).card = k := by
    have himg : Finset.image Fin.val (Finset.univ.filter (fun i : Fin d => d - k ≤ i.1)) =
        Finset.Ico (d - k) d := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    omega
  have hpow : (-1 : ℝ) ^ k =
      ∏ i : Fin d, (if d - k ≤ i.1 then (-1 : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ => ?_
  by_cases hi : d - k ≤ i.1
  · simp only [if_pos hi]
    linarith [hgt i hi]
  · simp only [if_neg hi, one_mul]
    exact sub_pos.mpr (hlt i (by omega))

private lemma sortedRoots_of_le_card_eq {f : ℝ[X]} (hf_ne : f ≠ 0) {d : ℕ} (hd : f.natDegree = d)
    {w : Fin d → ℝ} (hw_strict : StrictMono w) (hw_root : ∀ i : Fin d, f.eval (w i) = 0)
    (hw_lt : ∀ i : Fin d, w i < 0) :
    f.Splits ∧ (∀ z ∈ f.roots, z < 0) ∧
      ∃ r : Fin f.natDegree → ℝ, SortedRoots f r ∧ ∀ i : Fin d, r ⟨i.1, by omega⟩ = w i := by
  subst hd
  have hpair : (List.ofFn w).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_ofFn]; exact hw_strict hij
  have hnodup : (List.ofFn w).Nodup := hpair.nodup
  have hle : Multiset.ofList (List.ofFn w) ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ Multiset.ofList (List.ofFn w)
    · have h1 : (Multiset.ofList (List.ofFn w)).count x ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr hnodup) x
      have hx' : x ∈ List.ofFn w := by simpa using hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx'
      have hmem : w i ∈ f.roots := (mem_roots hf_ne).mpr (hw_root i)
      have h2 : 1 ≤ f.roots.count (w i) := Multiset.count_pos.mpr hmem
      omega
    · have h0 : (Multiset.ofList (List.ofFn w)).count x = 0 := Multiset.count_eq_zero.mpr hx
      omega
  have hcard_le : f.roots.card ≤ (Multiset.ofList (List.ofFn w)).card := by
    rw [Multiset.coe_card, List.length_ofFn]
    exact card_roots' f
  have hroots_eq : f.roots = Multiset.ofList (List.ofFn w) :=
    (Multiset.eq_of_le_of_card_le hle hcard_le).symm
  have hsp : f.Splits := by
    rw [splits_iff_card_roots, hroots_eq, Multiset.coe_card, List.length_ofFn]
  have hneg : ∀ z ∈ f.roots, z < 0 := by
    intro z hz
    rw [hroots_eq, Multiset.mem_coe, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact hw_lt i
  exact ⟨hsp, hneg, w, ⟨hw_strict, hroots_eq⟩, fun _ => rfl⟩

private lemma ivt_strict_between (f : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hopp : (f.eval a < 0 ∧ 0 < f.eval b) ∨ (0 < f.eval a ∧ f.eval b < 0)) :
    ∃ x, a < x ∧ x < b ∧ f.eval x = 0 := by
  have hcont : ContinuousOn f.eval (Set.Icc a b) := f.continuous.continuousOn
  rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, hxmem, hxeq⟩ :=
      intermediate_value_Icc (le_of_lt hab) hcont ⟨le_of_lt ha, le_of_lt hb⟩
    refine ⟨x, lt_of_le_of_ne hxmem.1 ?_, lt_of_le_of_ne hxmem.2 ?_, hxeq⟩
    · intro h; rw [← h] at hxeq; linarith
    · intro h; rw [h] at hxeq; linarith
  · obtain ⟨x, hxmem, hxeq⟩ :=
      intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hb, le_of_lt ha⟩
    refine ⟨x, lt_of_le_of_ne hxmem.1 ?_, lt_of_le_of_ne hxmem.2 ?_, hxeq⟩
    · intro h; rw [← h] at hxeq; linarith
    · intro h; rw [h] at hxeq; linarith

private lemma poly_exists_neg_lt_sign (f : ℝ[X]) (hlc : 0 < f.leadingCoeff) (B : ℝ) :
    ∃ z < B, 0 < (-1 : ℝ) ^ f.natDegree * f.eval z := by
  set d : ℕ := f.natDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · refine ⟨B - 1, by linarith, ?_⟩
    have hd0' : f.natDegree = 0 := hd0
    have hconst : f = C f.leadingCoeff := by
      rw [leadingCoeff, hd0']
      exact eq_C_of_natDegree_eq_zero hd0'
    dsimp only [d]
    rw [hd0', pow_zero, one_mul, hconst, eval_C]
    exact hlc
  · set S : ℝ := ∑ i ∈ Finset.range d, |f.coeff i|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    set M : ℝ := 1 + |B| + S / f.leadingCoeff
    have hM_ge1 : 1 ≤ M := by
      have h1 : 0 ≤ |B| := abs_nonneg B
      have h2 : 0 ≤ S / f.leadingCoeff := div_nonneg hS_nn (le_of_lt hlc)
      linarith
    have hM_gt_S : S < f.leadingCoeff * M := by
      have h1 : S / f.leadingCoeff < M := by
        have h2 : 0 ≤ |B| := abs_nonneg B
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hlc).mp h1
    have hB_gt : -M < B := by
      have hB_le : -B ≤ |B| := neg_le_abs B
      have hdiv : 0 ≤ S / f.leadingCoeff := div_nonneg hS_nn (le_of_lt hlc)
      dsimp only [M]
      linarith
    refine ⟨-M, hB_gt, ?_⟩
    rw [eval_eq_sum_range, show d + 1 = f.natDegree + 1 by rfl]
    rw [Finset.sum_range_succ, ← leadingCoeff]
    set rem : ℝ := ∑ i ∈ Finset.range d, f.coeff i * (-M) ^ i
    have hlead : (-1 : ℝ) ^ d * (f.leadingCoeff * (-M) ^ d) = f.leadingCoeff * M ^ d := by
      rw [show (-M : ℝ) = (-1) * M by ring, mul_pow]
      calc (-1 : ℝ) ^ d * (f.leadingCoeff * ((-1 : ℝ) ^ d * M ^ d))
          = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * (f.leadingCoeff * M ^ d) := by ring
        _ = 1 * (f.leadingCoeff * M ^ d) := by
          rw [← mul_pow, show (-1 : ℝ) * (-1) = 1 by ring, one_pow]
        _ = f.leadingCoeff * M ^ d := one_mul _
    have hrem_abs : |(-1 : ℝ) ^ d * rem| ≤ S * M ^ (d - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |rem|
          ≤ ∑ i ∈ Finset.range d, |f.coeff i * (-M) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |f.coeff i| * M ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow, abs_neg]
          congr 1
          exact congr_arg (· ^ i) (abs_of_nonneg (by linarith))
        _ ≤ ∑ i ∈ Finset.range d, |f.coeff i| * M ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM_ge1 (by omega)) (abs_nonneg _)
        _ = S * M ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hM_pow : M ^ d = M * M ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hstrict : S * M ^ (d - 1) < f.leadingCoeff * M ^ d := by
      rw [hM_pow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hM_gt_S (pow_pos (by linarith) _)
    rw [mul_add, hlead]
    have hle_neg : -(S * M ^ (d - 1)) ≤ (-1 : ℝ) ^ d * rem := by
      have := neg_abs_le ((-1 : ℝ) ^ d * rem)
      linarith
    linarith

private lemma prev_eval_sign_at_root {Q P : ℝ[X]} (hint : StrictInterlaces P Q)
    {r : Fin P.natDegree → ℝ} (hr : SortedRoots P r) (j : Fin P.natDegree) :
    0 < (-1 : ℝ) ^ (P.natDegree - j.1) * Q.eval (r j) := by
  obtain ⟨_, hQ_lc, hPQ_le, hQP_le, s, u, hs, hu, h_eq, h_succ⟩ := hint
  have hs_eq : s = r := sortedRoots_unique hs hr
  subst hs_eq
  rw [sortedRoots_eval_eq hu]
  rw [show (-1 : ℝ) ^ (P.natDegree - j.1) * (Q.leadingCoeff * ∏ i : Fin Q.natDegree, (s j - u i)) =
      Q.leadingCoeff * ((-1 : ℝ) ^ (P.natDegree - j.1) * ∏ i : Fin Q.natDegree, (s j - u i)) by ring]
  refine mul_pos hQ_lc ?_
  have hle_deg : P.natDegree - j.1 ≤ Q.natDegree := by omega
  refine prod_sub_sign hle_deg u (s j) ?_ ?_
  · intro i hi
    rcases Nat.eq_or_lt_of_le hPQ_le with heq | hlt
    · obtain ⟨_, h2⟩ := h_eq heq
      have h_ui := h2 ⟨i.1, by omega⟩ (by dsimp; omega)
      have hs_le : s ⟨i.1 + 1, by omega⟩ ≤ s j :=
        hr.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_ui hs_le
    · have hsucc_eq : Q.natDegree = P.natDegree + 1 := by omega
      obtain ⟨h1, _⟩ := h_succ hsucc_eq
      have h_ui := h1 ⟨i.1, by omega⟩
      have hs_le : s ⟨i.1, by omega⟩ ≤ s j :=
        hr.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_ui hs_le
  · intro i hi
    rcases Nat.eq_or_lt_of_le hPQ_le with heq | hlt
    · obtain ⟨h1, _⟩ := h_eq heq
      have h_sj := h1 ⟨j.1, by omega⟩
      have hu_le : u ⟨j.1, by omega⟩ ≤ u i :=
        hu.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_sj hu_le
    · have hsucc_eq : Q.natDegree = P.natDegree + 1 := by omega
      obtain ⟨_, h2⟩ := h_succ hsucc_eq
      have h_sj := h2 j
      have hu_le : u ⟨j.1 + 1, by omega⟩ ≤ u i :=
        hu.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_sj hu_le

private lemma next_eval_sign_at_root {Q P : ℝ[X]} (hint : StrictInterlaces Q P)
    (_hm_pos : 1 ≤ P.natDegree) {r : Fin P.natDegree → ℝ} (hr : SortedRoots P r)
    (j : Fin P.natDegree) :
    0 < (-1 : ℝ) ^ (P.natDegree - 1 - j.1) * Q.eval (r j) := by
  obtain ⟨hQ_lc, _, hQP_le, hPQ_le, s, u, hs, hu, h_eq, h_succ⟩ := hint
  have hu_eq : u = r := sortedRoots_unique hu hr
  subst hu_eq
  rw [sortedRoots_eval_eq hs]
  rw [show (-1 : ℝ) ^ (P.natDegree - 1 - j.1) *
        (Q.leadingCoeff * ∏ i : Fin Q.natDegree, (u j - s i)) =
      Q.leadingCoeff *
        ((-1 : ℝ) ^ (P.natDegree - 1 - j.1) * ∏ i : Fin Q.natDegree, (u j - s i)) by ring]
  refine mul_pos hQ_lc ?_
  have hle_deg : P.natDegree - 1 - j.1 ≤ Q.natDegree := by omega
  refine prod_sub_sign hle_deg s (u j) ?_ ?_
  · intro i hi
    rcases Nat.eq_or_lt_of_le hQP_le with heq | hlt
    · obtain ⟨h1, _⟩ := h_eq heq
      have h_si := h1 i
      have hu_le : u ⟨i.1, by omega⟩ ≤ u j :=
        hr.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_si hu_le
    · have hsucc_eq : P.natDegree = Q.natDegree + 1 := by omega
      obtain ⟨_, h2⟩ := h_succ hsucc_eq
      have h_si := h2 i
      have hu_le : u ⟨i.1 + 1, by omega⟩ ≤ u j :=
        hr.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_si hu_le
  · intro i hi
    rcases Nat.eq_or_lt_of_le hQP_le with heq | hlt
    · obtain ⟨_, h2⟩ := h_eq heq
      have h_uj := h2 ⟨j.1, by omega⟩ (by dsimp; omega)
      have hs_le : s ⟨j.1 + 1, by omega⟩ ≤ s i :=
        hs.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_uj hs_le
    · have hsucc_eq : P.natDegree = Q.natDegree + 1 := by omega
      obtain ⟨h1, _⟩ := h_succ hsucc_eq
      have h_uj := h1 ⟨j.1, by omega⟩
      have hs_le : s ⟨j.1, by omega⟩ ≤ s i :=
        hs.1.monotone (Fin.le_def.mpr (by dsimp; omega))
      exact lt_of_lt_of_le h_uj hs_le

/-- **Theorem 4 (`1`-Step Root-Operator Preservation):**
Given `P_0, ..., P_N ∈ ℝ[X]` with nonnegative coefficients, strictly negative real roots,
and consecutive strict interlacing `P_{k+1} ≼ P_k`, every `R(P)_k = P_{k-1} + P_k + z P_{k+1}`
(`0 ≤ k ≤ N + 1`, with `P_{-1} = P_{N+1} = 0`) is real-rooted (`Splits`) with nonnegative
coefficients and all roots in `(-∞, 0)`. Moreover, for `1 ≤ N` and `0 ≤ k ≤ N`,
`P_k` strictly interlaces `R(P)_k`. -/
theorem theorem4_rootOp_real_rooted (N : ℕ) (P : ℕ → ℝ[X])
    (hvanish : ∀ k : ℕ, N < k → P k = 0)
    (hnn : ∀ k : ℕ, k ≤ N → NonnegCoeffs (P k))
    (hlc : ∀ k : ℕ, k ≤ N → 0 < (P k).leadingCoeff)
    (hsp : ∀ k : ℕ, k ≤ N → (P k).Splits)
    (hneg : ∀ k : ℕ, k ≤ N → ∀ z ∈ (P k).roots, z < 0)
    (hint : ∀ k : ℕ, k < N → StrictInterlaces (P (k + 1)) (P k)) :
    (∀ k : ℕ, k ≤ N + 1 →
      (rootOpR P k).Splits ∧ (∀ z ∈ (rootOpR P k).roots, z < 0) ∧
        0 < (rootOpR P k).leadingCoeff ∧ NonnegCoeffs (rootOpR P k)) ∧
    (1 ≤ N → ∀ k : ℕ, k ≤ N → StrictInterlaces (P k) (rootOpR P k)) := by
  have h_nonneg_all : ∀ k : ℕ, NonnegCoeffs (P k) := fun k => by
    by_cases hk : k ≤ N
    · exact hnn k hk
    · rw [hvanish k (by omega)]; intro n; simp
  have hQ_nn : ∀ k : ℕ, NonnegCoeffs (rootOpR P k) := fun k => by
    unfold rootOpR
    refine nonnegCoeffs_add (nonnegCoeffs_add ?_ (h_nonneg_all k)) (nonnegCoeffs_X_mul (h_nonneg_all _))
    split_ifs
    · intro n; simp
    · exact h_nonneg_all (k - 1)
  have hQ_deg_lc : ∀ k : ℕ, k ≤ N →
      ((P k).natDegree ≤ (rootOpR P k).natDegree ∧
        (rootOpR P k).natDegree ≤ (P k).natDegree + 1) ∧
      0 < (rootOpR P k).leadingCoeff := by
    intro k hk
    have hQ_eq : rootOpR P k = P k + ((if k = 0 then 0 else P (k - 1)) + X * P (k + 1)) := by
      unfold rootOpR; ring
    have hrest_nn : NonnegCoeffs ((if k = 0 then 0 else P (k - 1)) + X * P (k + 1)) := by
      refine nonnegCoeffs_add ?_ (nonnegCoeffs_X_mul (h_nonneg_all _))
      split_ifs
      · intro n; simp
      · exact h_nonneg_all (k - 1)
    have hdeg_ge : (P k).natDegree ≤ (rootOpR P k).natDegree := by
      rw [hQ_eq]
      refine le_natDegree_of_ne_zero (ne_of_gt ?_)
      rw [coeff_add]
      exact add_pos_of_pos_of_nonneg (hlc k hk) (hrest_nn _)
    have hdeg_le : (rootOpR P k).natDegree ≤ (P k).natDegree + 1 := by
      have h1 : (if k = 0 then (0 : ℝ[X]) else P (k - 1)).natDegree ≤ (P k).natDegree + 1 := by
        split_ifs with hk0
        · simp
        · have := (hint (k - 1) (by omega)).2.2.2.1
          rw [show k - 1 + 1 = k by omega] at this
          exact this
      have h2 : (X * P (k + 1)).natDegree ≤ (P k).natDegree + 1 := by
        by_cases hkN : k < N
        · have := (hint k hkN).2.2.1
          have hmul : (X * P (k + 1)).natDegree ≤ 1 + (P (k + 1)).natDegree := by
            grw [natDegree_mul_le, natDegree_X]
          omega
        · rw [hvanish (k + 1) (by omega), mul_zero, natDegree_zero]
          omega
      unfold rootOpR
      grw [natDegree_add_le, natDegree_add_le]
      omega
    have hQ_lc : 0 < (rootOpR P k).leadingCoeff := by
      have hne : rootOpR P k ≠ 0 := by
        intro h0
        have := congr_arg (fun p : ℝ[X] => p.coeff (P k).natDegree) h0
        rw [hQ_eq, coeff_add, coeff_zero] at this
        have hpos : 0 < (P k).coeff (P k).natDegree +
            ((if k = 0 then 0 else P (k - 1)) + X * P (k + 1)).coeff (P k).natDegree :=
          add_pos_of_pos_of_nonneg (hlc k hk) (hrest_nn _)
        linarith
      exact lt_of_le_of_ne (hQ_nn k _) (Ne.symm (leadingCoeff_ne_zero.mpr hne))
    exact ⟨⟨hdeg_ge, hdeg_le⟩, hQ_lc⟩
  -- Case `k = N + 1` helper: `R(P)_{N + 1} = P N`
  have hQ_top : rootOpR P (N + 1) = P N := by
    unfold rootOpR
    simp [hvanish (N + 1) (by omega), hvanish (N + 2) (by omega)]
  -- Main proof for `1 ≤ N` and `k ≤ N`
  have h_step : ∀ (hN : 1 ≤ N) (k : ℕ) (hk : k ≤ N),
      (rootOpR P k).Splits ∧ (∀ z ∈ (rootOpR P k).roots, z < 0) ∧
        0 < (rootOpR P k).leadingCoeff ∧ NonnegCoeffs (rootOpR P k) ∧
        StrictInterlaces (P k) (rootOpR P k) := by
    intro hN k hk
    set Q : ℝ[X] := rootOpR P k
    obtain ⟨⟨hdeg_ge, hdeg_le⟩, hQ_lc⟩ := hQ_deg_lc k hk
    change (P k).natDegree ≤ Q.natDegree at hdeg_ge
    change Q.natDegree ≤ (P k).natDegree + 1 at hdeg_le
    have hQ_ne : Q ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hQ_lc)
    have hQ0_pos : 0 < Q.eval 0 := by
      have hPk0 : 0 < (P k).eval 0 :=
        nonnegCoeffs_eval_zero_pos (hlc k hk) (hnn k hk) (hneg k hk)
      have hrest0 : 0 ≤ (if k = 0 then (0 : ℝ[X]) else P (k - 1)).eval 0 := by
        split_ifs
        · simp
        · exact nonnegCoeffs_eval_nonneg (hnn (k - 1) (by omega)) le_rfl
      have hQ_ev0 : Q.eval 0 =
          (if k = 0 then (0 : ℝ[X]) else P (k - 1)).eval 0 + (P k).eval 0 := by
        simp [Q, rootOpR]
      linarith
    -- Extract sorted roots of `P k`
    have hPk_roots_exist : ∃ r : Fin (P k).natDegree → ℝ, SortedRoots (P k) r := by
      by_cases hkN : k < N
      · obtain ⟨_, _, _, _, _, r, _, hr, _, _⟩ := hint k hkN
        exact ⟨r, hr⟩
      · have hk_eq : k = N := by omega
        have hint_prev := hint (N - 1) (by omega)
        rw [show N - 1 + 1 = N by omega, ← hk_eq] at hint_prev
        obtain ⟨_, _, _, _, s, _, hs, _, _, _⟩ := hint_prev
        exact ⟨s, hs⟩
    obtain ⟨r, hr⟩ := hPk_roots_exist
    rcases Nat.eq_zero_or_pos (P k).natDegree with hm0 | hm_pos
    · -- Subcase `(P k).natDegree = 0`
      have hPk_roots_empty : (P k).roots = 0 := by
        have := card_roots' (P k)
        rw [hm0] at this
        exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero this)
      have hPk_sorted0 : SortedRoots (P k) (fun i => Fin.elim0 (hm0 ▸ i)) := by
        refine ⟨fun i _ _ => Fin.elim0 (hm0 ▸ i), ?_⟩
        rw [hPk_roots_empty]
        have hnil : List.ofFn (fun i : Fin (P k).natDegree => (Fin.elim0 (hm0 ▸ i) : ℝ)) = [] :=
          List.length_eq_zero_iff.mp (by simp [hm0])
        rw [hnil]; rfl
      rcases Nat.eq_or_lt_of_le hdeg_ge with hQ0_deg | hQ1_lt
      · -- `Q.natDegree = 0`
        have hQ0 : Q.natDegree = 0 := by omega
        have hQ_roots_empty : Q.roots = 0 := by
          have := card_roots' Q
          rw [hQ0] at this
          exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero this)
        have hQ_sp : Q.Splits := by rw [splits_iff_card_roots, hQ_roots_empty, Multiset.card_zero, hQ0]
        have hQ_neg : ∀ z ∈ Q.roots, z < 0 := by simp [hQ_roots_empty]
        have hQ_sorted0 : SortedRoots Q (fun i => Fin.elim0 (hQ0 ▸ i)) := by
          refine ⟨fun i _ _ => Fin.elim0 (hQ0 ▸ i), ?_⟩
          rw [hQ_roots_empty]
          have hnil : List.ofFn (fun i : Fin Q.natDegree => (Fin.elim0 (hQ0 ▸ i) : ℝ)) = [] :=
            List.length_eq_zero_iff.mp (by simp [hQ0])
          rw [hnil]; rfl
        refine ⟨hQ_sp, hQ_neg, hQ_lc, hQ_nn k, ?_⟩
        refine ⟨hlc k hk, hQ_lc, hdeg_ge, hdeg_le, _, _, hPk_sorted0, hQ_sorted0, ?_, ?_⟩
        · intro _
          exact ⟨fun i => Fin.elim0 (hm0 ▸ i), fun i => Fin.elim0 (hm0 ▸ i)⟩
        · intro hcon; omega
      · -- `Q.natDegree = 1`
        have hQ1_eq : Q.natDegree = 1 := by omega
        obtain ⟨z0, _, hz0⟩ := poly_exists_neg_lt_sign Q hQ_lc 0
        rw [hQ1_eq, pow_one] at hz0
        have hz0_neg : Q.eval z0 < 0 := by linarith
        have hz0_lt0 : z0 < 0 := by
          by_contra h0
          push Not at h0
          have := nonnegCoeffs_eval_nonneg (hQ_nn k) h0
          linarith
        obtain ⟨w0, _, hw0_lt0, hw0_root⟩ := ivt_strict_between Q hz0_lt0 (Or.inl ⟨hz0_neg, hQ0_pos⟩)
        let w : Fin 1 → ℝ := fun _ => w0
        have hw_strict : StrictMono w := fun i j hij => by omega
        obtain ⟨hQ_sp, hQ_neg, wQ, hwQ_sorted, _⟩ :=
          sortedRoots_of_le_card_eq hQ_ne hQ1_eq hw_strict (fun _ => hw0_root) (fun _ => hw0_lt0)
        refine ⟨hQ_sp, hQ_neg, hQ_lc, hQ_nn k, ?_⟩
        refine ⟨hlc k hk, hQ_lc, hdeg_ge, hdeg_le, _, wQ, hPk_sorted0, hwQ_sorted, ?_, ?_⟩
        · intro hcon; omega
        · intro _; exact ⟨fun i => Fin.elim0 (hm0 ▸ i), fun i => Fin.elim0 (hm0 ▸ i)⟩
    · -- Subcase `(P k).natDegree ≥ 1`
      have hr_neg : ∀ j : Fin (P k).natDegree, r j < 0 := fun j => by
        refine hneg k hk (r j) ?_
        rw [hr.2, Multiset.mem_coe, List.mem_ofFn]
        exact ⟨j, rfl⟩
      have hQ_sign : ∀ j : Fin (P k).natDegree,
          0 < (-1 : ℝ) ^ ((P k).natDegree - j.1) * Q.eval (r j) := by
        intro j
        have hPk_ev : (P k).eval (r j) = 0 := by
          have hmem : r j ∈ (P k).roots := by
            rw [hr.2, Multiset.mem_coe, List.mem_ofFn]
            exact ⟨j, rfl⟩
          have hPk_ne : P k ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt (hlc k hk))
          exact (mem_roots hPk_ne).mp hmem
        have hprev_ev :
            0 ≤ (-1 : ℝ) ^ ((P k).natDegree - j.1) * (if k = 0 then 0 else P (k - 1)).eval (r j) := by
          split_ifs with hk0
          · simp
          · have hint_prev := hint (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hint_prev
            exact le_of_lt (prev_eval_sign_at_root hint_prev hr j)
        have hnext_ev :
            0 ≤ (-1 : ℝ) ^ ((P k).natDegree - j.1) * (r j * (P (k + 1)).eval (r j)) := by
          by_cases hkN : k < N
          · have hint_next := hint k hkN
            have hnext := next_eval_sign_at_root hint_next hm_pos hr j
            have hpow : (-1 : ℝ) ^ ((P k).natDegree - j.1) =
                -((-1 : ℝ) ^ ((P k).natDegree - 1 - j.1)) := by
              rw [show (P k).natDegree - j.1 = ((P k).natDegree - 1 - j.1) + 1 by omega, pow_succ]
              ring
            rw [hpow]
            have hmul : 0 < (-r j) * ((-1 : ℝ) ^ ((P k).natDegree - 1 - j.1) * (P (k + 1)).eval (r j)) :=
              mul_pos (neg_pos.mpr (hr_neg j)) hnext
            linarith
          · rw [hvanish (k + 1) (by omega)]; simp
        have hstrict_one :
            0 < (-1 : ℝ) ^ ((P k).natDegree - j.1) * (if k = 0 then 0 else P (k - 1)).eval (r j) ∨
            0 < (-1 : ℝ) ^ ((P k).natDegree - j.1) * (r j * (P (k + 1)).eval (r j)) := by
          by_cases hk0 : k = 0
          · right
            have hkN : k < N := by omega
            have hint_next := hint k hkN
            have hnext := next_eval_sign_at_root hint_next hm_pos hr j
            have hpow : (-1 : ℝ) ^ ((P k).natDegree - j.1) =
                -((-1 : ℝ) ^ ((P k).natDegree - 1 - j.1)) := by
              rw [show (P k).natDegree - j.1 = ((P k).natDegree - 1 - j.1) + 1 by omega, pow_succ]
              ring
            rw [hpow]
            have hmul : 0 < (-r j) * ((-1 : ℝ) ^ ((P k).natDegree - 1 - j.1) * (P (k + 1)).eval (r j)) :=
              mul_pos (neg_pos.mpr (hr_neg j)) hnext
            linarith
          · left
            simp only [if_neg hk0]
            have hint_prev := hint (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hint_prev
            exact prev_eval_sign_at_root hint_prev hr j
        have hQ_ev : Q.eval (r j) =
            (if k = 0 then 0 else P (k - 1)).eval (r j) + r j * (P (k + 1)).eval (r j) := by
          simp [Q, rootOpR, hPk_ev]
        rw [hQ_ev, mul_add]
        rcases hstrict_one with hL | hR
        · linarith
        · linarith
      have h_opp_pair : ∀ j : Fin ((P k).natDegree - 1),
          (Q.eval (r ⟨j.1, by omega⟩) < 0 ∧ 0 < Q.eval (r ⟨j.1 + 1, by omega⟩)) ∨
          (0 < Q.eval (r ⟨j.1, by omega⟩) ∧ Q.eval (r ⟨j.1 + 1, by omega⟩) < 0) := by
        intro j
        have h1 := hQ_sign ⟨j.1, by omega⟩
        have h2 := hQ_sign ⟨j.1 + 1, by omega⟩
        have hpow : (-1 : ℝ) ^ ((P k).natDegree - j.1) =
            -((-1 : ℝ) ^ ((P k).natDegree - (j.1 + 1))) := by
          rw [show (P k).natDegree - j.1 = ((P k).natDegree - (j.1 + 1)) + 1 by omega, pow_succ]
          ring
        rcases neg_one_pow_eq_or ℝ ((P k).natDegree - (j.1 + 1)) with hp | hp
        · left; rw [hpow, hp] at h1; rw [hp] at h2; exact ⟨by linarith, by linarith⟩
        · right; rw [hpow, hp] at h1; rw [hp] at h2; exact ⟨by linarith, by linarith⟩
      have hmid_ex : ∀ j : Fin ((P k).natDegree - 1),
          ∃ x, r ⟨j.1, by omega⟩ < x ∧ x < r ⟨j.1 + 1, by omega⟩ ∧ Q.eval x = 0 := fun j =>
        ivt_strict_between Q (hr.1 (Fin.mk_lt_mk.mpr (by omega))) (h_opp_pair j)
      let w_mid : Fin ((P k).natDegree - 1) → ℝ := fun j => Classical.choose (hmid_ex j)
      have hw_mid : ∀ j : Fin ((P k).natDegree - 1),
          r ⟨j.1, by omega⟩ < w_mid j ∧ w_mid j < r ⟨j.1 + 1, by omega⟩ ∧ Q.eval (w_mid j) = 0 :=
        fun j => Classical.choose_spec (hmid_ex j)
      have hw_top_neg : Q.eval (r ⟨(P k).natDegree - 1, by omega⟩) < 0 := by
        have h := hQ_sign ⟨(P k).natDegree - 1, by omega⟩
        rw [show (P k).natDegree - ((P k).natDegree - 1) = 1 by omega, pow_one] at h
        linarith
      have htop_ex : ∃ x, r ⟨(P k).natDegree - 1, by omega⟩ < x ∧ x < 0 ∧ Q.eval x = 0 :=
        ivt_strict_between Q (hr_neg ⟨(P k).natDegree - 1, by omega⟩) (Or.inl ⟨hw_top_neg, hQ0_pos⟩)
      obtain ⟨w_top, hr_lt_top, htop_lt0, htop_root⟩ := htop_ex
      let w_m : Fin (P k).natDegree → ℝ := fun i =>
        if hi : i.1 < (P k).natDegree - 1 then w_mid ⟨i.1, hi⟩ else w_top
      have hw_m_lb : ∀ i : Fin (P k).natDegree, r i < w_m i := fun i => by
        dsimp only [w_m]
        split_ifs with hi
        · exact (hw_mid ⟨i.1, hi⟩).1
        · have heq : i = ⟨(P k).natDegree - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hr_lt_top
      have hw_m_ub : ∀ (i : Fin (P k).natDegree) (hi : i.1 + 1 < (P k).natDegree),
          w_m i < r ⟨i.1 + 1, hi⟩ := fun i hi => by
        dsimp only [w_m]
        have hi' : i.1 < (P k).natDegree - 1 := by omega
        rw [dif_pos hi']
        exact (hw_mid ⟨i.1, hi'⟩).2.1
      have hw_m_root : ∀ i : Fin (P k).natDegree, Q.eval (w_m i) = 0 := fun i => by
        dsimp only [w_m]
        split_ifs with hi
        · exact (hw_mid ⟨i.1, hi⟩).2.2
        · exact htop_root
      have hw_m_lt0 : ∀ i : Fin (P k).natDegree, w_m i < 0 := fun i => by
        dsimp only [w_m]
        split_ifs with hi
        · exact lt_trans (hw_mid ⟨i.1, hi⟩).2.1 (hr_neg _)
        · exact htop_lt0
      have hw_m_strict : StrictMono w_m := fun i j hij => by
        have h1 : w_m i < r ⟨i.1 + 1, by omega⟩ := hw_m_ub i (by omega)
        have h2 : r ⟨i.1 + 1, by omega⟩ ≤ r j :=
          hr.1.monotone (Fin.mk_le_mk.mpr (by omega))
        exact lt_trans (lt_of_lt_of_le h1 h2) (hw_m_lb j)
      rcases Nat.eq_or_lt_of_le hdeg_ge with hQm | hQmp1
      · -- `Q.natDegree = (P k).natDegree`
        obtain ⟨hQ_sp, hQ_neg, wQ, hwQ_sorted, hwQ_eq⟩ :=
          sortedRoots_of_le_card_eq hQ_ne hQm.symm hw_m_strict hw_m_root hw_m_lt0
        refine ⟨hQ_sp, hQ_neg, hQ_lc, hQ_nn k, ?_⟩
        refine ⟨hlc k hk, hQ_lc, hdeg_ge, hdeg_le, r, wQ, hr, hwQ_sorted, ?_, ?_⟩
        · intro _
          refine ⟨fun i => ?_, fun i hi => ?_⟩
          · rw [hwQ_eq i]; exact hw_m_lb i
          · rw [hwQ_eq ⟨i.1, by omega⟩]; exact hw_m_ub i hi
        · intro hcon; omega
      · -- `Q.natDegree = (P k).natDegree + 1`
        have hQ_eq_mp1 : Q.natDegree = (P k).natDegree + 1 := by omega
        obtain ⟨z0, hz0_lt, hz0_sign⟩ := poly_exists_neg_lt_sign Q hQ_lc (r ⟨0, hm_pos⟩)
        rw [hQ_eq_mp1] at hz0_sign
        have hr0_sign := hQ_sign ⟨0, hm_pos⟩
        rw [Nat.sub_zero] at hr0_sign
        have hbot_opp : (Q.eval z0 < 0 ∧ 0 < Q.eval (r ⟨0, hm_pos⟩)) ∨
            (0 < Q.eval z0 ∧ Q.eval (r ⟨0, hm_pos⟩) < 0) := by
          have hpow : (-1 : ℝ) ^ ((P k).natDegree + 1) = -((-1 : ℝ) ^ (P k).natDegree) := by
            rw [pow_succ]; ring
          rcases neg_one_pow_eq_or ℝ (P k).natDegree with hp | hp
          · left; rw [hpow, hp] at hz0_sign; rw [hp] at hr0_sign; exact ⟨by linarith, by linarith⟩
          · right; rw [hpow, hp] at hz0_sign; rw [hp] at hr0_sign; exact ⟨by linarith, by linarith⟩
        obtain ⟨w_bot, _, hw_bot_lt, hw_bot_root⟩ := ivt_strict_between Q hz0_lt hbot_opp
        let w_mp1 : Fin ((P k).natDegree + 1) → ℝ := fun i =>
          if hi : i.1 = 0 then w_bot else w_m ⟨i.1 - 1, by omega⟩
        have hw_mp1_root : ∀ i : Fin ((P k).natDegree + 1), Q.eval (w_mp1 i) = 0 := fun i => by
          dsimp only [w_mp1]
          split_ifs
          · exact hw_bot_root
          · exact hw_m_root _
        have hw_mp1_lt0 : ∀ i : Fin ((P k).natDegree + 1), w_mp1 i < 0 := fun i => by
          dsimp only [w_mp1]
          split_ifs
          · exact lt_trans hw_bot_lt (hr_neg ⟨0, hm_pos⟩)
          · exact hw_m_lt0 _
        have hw_mp1_strict : StrictMono w_mp1 := fun i j hij => by
          dsimp only [w_mp1]
          split_ifs with hi hj
          · omega
          · have h1 : r ⟨0, hm_pos⟩ ≤ r ⟨j.1 - 1, by omega⟩ :=
              hr.1.monotone (Fin.mk_le_mk.mpr (by omega))
            exact lt_trans (lt_of_lt_of_le hw_bot_lt h1) (hw_m_lb _)
          · omega
          · exact hw_m_strict (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨hQ_sp, hQ_neg, wQ, hwQ_sorted, hwQ_eq⟩ :=
          sortedRoots_of_le_card_eq hQ_ne hQ_eq_mp1 hw_mp1_strict hw_mp1_root hw_mp1_lt0
        refine ⟨hQ_sp, hQ_neg, hQ_lc, hQ_nn k, ?_⟩
        refine ⟨hlc k hk, hQ_lc, hdeg_ge, hdeg_le, r, wQ, hr, hwQ_sorted, ?_, ?_⟩
        · intro hcon; omega
        · intro _
          refine ⟨fun i => ?_, fun i => ?_⟩
          · rw [hwQ_eq ⟨i.1, by omega⟩]
            dsimp only [w_mp1]
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
            · rw [dif_pos hi0]
              have hfin : i = ⟨0, hm_pos⟩ := Fin.ext hi0
              rw [hfin]; exact hw_bot_lt
            · rw [dif_neg (by omega)]
              have hub := hw_m_ub ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
              dsimp only at hub
              have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin (P k).natDegree) = i :=
                Fin.ext (by dsimp; omega)
              rwa [hfin] at hub
          · rw [hwQ_eq ⟨i.1 + 1, by omega⟩]
            dsimp only [w_mp1]
            rw [dif_neg (by omega)]
            have heq_w :
                w_m ⟨(⟨i.1 + 1, by omega⟩ : Fin Q.natDegree).1 - 1, by omega⟩ = w_m i :=
              congr_arg w_m (Fin.ext (by dsimp))
            rw [heq_w]
            exact hw_m_lb i
  -- Assemble both parts of Theorem 4
  refine ⟨fun k hk => ?_, fun hN k hk => (h_step hN k hk).2.2.2.2⟩
  by_cases hkN : k = N + 1
  · subst hkN
    rw [hQ_top]
    exact ⟨hsp N le_rfl, hneg N le_rfl, hlc N le_rfl, hnn N le_rfl⟩
  · have hk_le : k ≤ N := by omega
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · subst hN0
      have hk0 : k = 0 := by omega
      subst hk0
      have hQ0 : rootOpR P 0 = P 0 := by
        unfold rootOpR
        simp [hvanish 1 (by omega)]
      rw [hQ0]
      exact ⟨hsp 0 le_rfl, hneg 0 le_rfl, hlc 0 le_rfl, hnn 0 le_rfl⟩
    · have hs := h_step hN_pos k hk_le
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

end DefantStackSorting
