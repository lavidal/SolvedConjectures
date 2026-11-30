import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Equality of Cop and Zombie Damage Numbers and Sharp Connected-Domination Bounds on Chordal Graphs

This module formalizes the complete resolution of Conjecture 21 and Problem 25 (chordal equality)
of Randy Davila, *The Zombie Damage Number of a Graph* (`arXiv:2607.16382v1`):

1. **Theorem 1 (`chordal_dmg_eq_zdmg`):** For every finite simple connected chordal graph `G`,
   `dmg G = zdmg G`.
2. **Theorem 2 (`chordal_zdmg_le_gamma_c_sub_one`):** For every finite simple connected chordal
   graph `G`, `zdmg G ≤ gamma_c G - 1` (and `dmg G ≤ gamma_c G - 1`).
3. **Theorem 3 (`disproof_conj21_G3`, `chordal_family_Gt`, `sharpness_all_t`):**
   An explicit 12-vertex chordal graph `G_3` with `gamma_c G_3 = 3` and
   `dmg G_3 = zdmg G_3 = 2 > 3 / 2`, and an infinite family `{G_t}_{t ≥ 3}` with
   `gamma_c G_t = t` and `dmg G_t = zdmg G_t = t - 1`, together with `K_1` (`t = 1`) and
   `P_4` (`t = 2`), proving Theorem 2 sharp for all `t ≥ 1`.
-/

namespace ZombieDamageChordal

open SimpleGraph

/-! ## Section 1: Graph Definitions, Chordality, Connected Domination, and Damage Games -/

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex list `L` is an induced path in `G` if its vertices are distinct and two entries
are adjacent in `G` if and only if they are consecutive in `L`. -/
def IsInducedPath (L : List V) : Prop :=
  L.Nodup ∧ ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- A vertex list `c` is an induced cycle in `G` if it has length at least 3, distinct vertices,
and cyclic adjacency matching `C_m`. -/
def IsInducedCycle (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧
    ∀ i j : Fin c.length,
      G.Adj c[i] c[j] ↔ (i.val + 1) % c.length = j.val ∨ (j.val + 1) % c.length = i.val

/-- A graph is chordal if it contains no induced cycle of length at least 4. -/
def IsChordal : Prop :=
  ∀ c : List V, 4 ≤ c.length → ¬ IsInducedCycle G c

/-- A subset `D : Finset V` is a connected dominating set of `G` if `D` is nonempty,
`G[D]` is connected, and every vertex of `G` lies in `D` or has a neighbor in `D`. -/
def IsConnectedDominatingSet (D : Finset V) : Prop :=
  D.Nonempty ∧ (G.induce (D : Set V)).Connected ∧ ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj v d

/-- The connected domination number `γ_c(G)`. -/
noncomputable def gamma_c : ℕ :=
  sInf { k : ℕ | ∃ D : Finset V, IsConnectedDominatingSet G D ∧ D.card = k }

/-- Legal move for the cop in `dmg(G)`: stay at `c` or move to an adjacent vertex. -/
def LegalCopMove (c c' : V) : Prop :=
  c' = c ∨ G.Adj c c'

/-- Legal move for the zombie in `zdmg(G)`: if `z = s`, stay at `z`; otherwise move to a
neighbor `z'` strictly closer to `s` by 1. -/
def LegalZombieMove (z s z' : V) : Prop :=
  (z = s ∧ z' = z) ∨ (z ≠ s ∧ G.Adj z z' ∧ G.dist z' s + 1 = G.dist z s)

/-- Legal move for the evader/survivor: stay at `s` or move to an adjacent vertex. -/
def LegalEvaderMove (s s' : V) : Prop :=
  s' = s ∨ G.Adj s s'

lemma legalZombieMove_to_cop {G : SimpleGraph V} {z s z' : V}
    (h : LegalZombieMove G z s z') : LegalCopMove G z z' := by
  rcases h with ⟨_, h⟩ | ⟨_, h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Deterministic cop strategy. -/
structure CopStrategy where
  init : V
  move : List (V × V) → V → V → V
  legal : ∀ hist c s, LegalCopMove G c (move hist c s)

/-- Deterministic zombie strategy. -/
structure ZombieStrategy where
  init : V
  move : List (V × V) → V → V → V
  legal : ∀ hist z s, LegalZombieMove G z s (move hist z s)

/-- Coerce a zombie strategy to a cop strategy. -/
def ZombieStrategy.toCopStrategy {G : SimpleGraph V} (σ : ZombieStrategy G) : CopStrategy G where
  init := σ.init
  move := σ.move
  legal hist z s := legalZombieMove_to_cop (σ.legal hist z s)

/-- Deterministic evader (survivor) strategy. -/
structure EvaderStrategy where
  init : V → V
  move : List (V × V) → V → V → V → V
  legal : ∀ hist p s p', LegalEvaderMove G s (move hist p s p')

/-- State after `t` rounds of play. `hist` records `(p_i, s_i)` in reverse chronological order. -/
structure PlayState (V : Type*) where
  p : V
  s : V
  captured : Bool
  damaged : Finset V
  hist : List (V × V)

/-- One round step of play between a pursuer strategy `σ` and an evader strategy `τ`. -/
noncomputable def playStep [DecidableEq V] (σ : CopStrategy G) (τ : EvaderStrategy G)
    (st : PlayState V) : PlayState V :=
  if st.captured then st
  else
    let p' := σ.move st.hist st.p st.s
    if p' = st.s then
      ⟨p', st.s, true, st.damaged, st.hist⟩
    else
      let s' := τ.move st.hist st.p st.s p'
      ⟨p', s', false, insert st.s st.damaged, (st.p, st.s) :: st.hist⟩

/-- State at the start of round `t` (0-indexed). -/
noncomputable def play [DecidableEq V] (σ : CopStrategy G) (τ : EvaderStrategy G) :
    ℕ → PlayState V
  | 0 => ⟨σ.init, τ.init σ.init, false, ∅, []⟩
  | t + 1 => playStep G σ τ (play σ τ t)

/-- Total number of distinct damaged vertices in a play `(σ, τ)`. -/
noncomputable def totalDamaged [DecidableEq V] (σ : CopStrategy G) (τ : EvaderStrategy G) : ℕ :=
  sSup (Set.range fun t : ℕ => (play G σ τ t).damaged.card)

/-- Worst-case damage achieved against pursuer strategy `σ`. -/
noncomputable def worstDamage [DecidableEq V] (σ : CopStrategy G) : ℕ :=
  sSup (Set.range fun τ : EvaderStrategy G => totalDamaged G σ τ)

/-- The cop damage number `dmg(G)`. -/
noncomputable def dmg [DecidableEq V] : ℕ :=
  sInf (Set.range fun σ : CopStrategy G => worstDamage G σ)

/-- The zombie damage number `zdmg(G)`. -/
noncomputable def zdmg [DecidableEq V] : ℕ :=
  sInf (Set.range fun σ : ZombieStrategy G => worstDamage G (σ.toCopStrategy))

end Definitions

/-! ## Section 2: Basic Game & Metric Helpers -/

section GameHelpers

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

lemma play_damaged_card_le [Fintype V] (σ : CopStrategy G) (τ : EvaderStrategy G) (t : ℕ) :
    (play G σ τ t).damaged.card ≤ Fintype.card V :=
  Finset.card_le_univ _

lemma totalDamaged_le_card [Fintype V] (σ : CopStrategy G) (τ : EvaderStrategy G) :
    totalDamaged G σ τ ≤ Fintype.card V := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  exact play_damaged_card_le σ τ t

lemma totalDamaged_le_of_forall (σ : CopStrategy G) (τ : EvaderStrategy G) {k : ℕ}
    (hk : ∀ t : ℕ, (play G σ τ t).damaged.card ≤ k) :
    totalDamaged G σ τ ≤ k := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  exact hk t

lemma le_totalDamaged_of_exists [Fintype V] (σ : CopStrategy G) (τ : EvaderStrategy G) {k : ℕ}
    (hk : ∃ t : ℕ, k ≤ (play G σ τ t).damaged.card) :
    k ≤ totalDamaged G σ τ := by
  obtain ⟨t, ht⟩ := hk
  refine le_trans ht (le_csSup ?_ ⟨t, rfl⟩)
  exact ⟨Fintype.card V, by rintro _ ⟨u, rfl⟩; exact play_damaged_card_le σ τ u⟩

/-- A trivial evader strategy that always passes. -/
def passEvaderStrategy (v₀ : V) : EvaderStrategy G where
  init _ := v₀
  move _ _ s _ := s
  legal _ _ _ _ := Or.inl rfl

lemma worstDamage_le_card [Fintype V] (σ : CopStrategy G) :
    worstDamage G σ ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have : Nonempty (EvaderStrategy G) := ⟨passEvaderStrategy v₀⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨τ, rfl⟩
    exact totalDamaged_le_card σ τ
  · have hEmpty : IsEmpty (EvaderStrategy G) := ⟨fun τ => hV ⟨τ.init σ.init⟩⟩
    have hem : (Set.range fun τ : EvaderStrategy G => totalDamaged G σ τ) = ∅ := by
      ext x; simp
    simp [worstDamage, hem]

lemma totalDamaged_le_worstDamage [Fintype V] (σ : CopStrategy G) (τ : EvaderStrategy G) :
    totalDamaged G σ τ ≤ worstDamage G σ := by
  refine le_csSup ?_ ⟨τ, rfl⟩
  exact ⟨Fintype.card V, by rintro _ ⟨τ', rfl⟩; exact totalDamaged_le_card σ τ'⟩

lemma worstDamage_le_of_forall (σ : CopStrategy G) {k : ℕ}
    (hk : ∀ τ : EvaderStrategy G, totalDamaged G σ τ ≤ k) :
    worstDamage G σ ≤ k := by
  by_cases hne : (Set.range fun τ : EvaderStrategy G => totalDamaged G σ τ).Nonempty
  · apply csSup_le hne
    rintro _ ⟨τ, rfl⟩
    exact hk τ
  · simp [worstDamage, Set.not_nonempty_iff_eq_empty.mp hne]

lemma le_worstDamage_of_exists [Fintype V] (σ : CopStrategy G) {k : ℕ}
    (hk : ∃ τ : EvaderStrategy G, k ≤ totalDamaged G σ τ) :
    k ≤ worstDamage G σ := by
  obtain ⟨τ, hτ⟩ := hk
  exact le_trans hτ (totalDamaged_le_worstDamage σ τ)

lemma dmg_le_of_exists_strategy {k : ℕ} (σ : CopStrategy G) (hσ : worstDamage G σ ≤ k) :
    dmg G ≤ k :=
  le_trans (Nat.sInf_le ⟨σ, rfl⟩) hσ

lemma le_dmg_of_forall_strategies [Nonempty V] {k : ℕ}
    (hk : ∀ σ : CopStrategy G, k ≤ worstDamage G σ) :
    k ≤ dmg G := by
  let v₀ : V := Classical.arbitrary V
  let σ₀ : CopStrategy G := ⟨v₀, fun _ c _ => c, fun _ _ _ => Or.inl rfl⟩
  have hne : (Set.range fun σ : CopStrategy G => worstDamage G σ).Nonempty :=
    ⟨worstDamage G σ₀, σ₀, rfl⟩
  apply le_csInf hne
  rintro _ ⟨σ, rfl⟩
  exact hk σ

lemma zdmg_le_of_exists_strategy {k : ℕ} (σ : ZombieStrategy G)
    (hσ : worstDamage G σ.toCopStrategy ≤ k) :
    zdmg G ≤ k :=
  le_trans (Nat.sInf_le ⟨σ, rfl⟩) hσ

omit [DecidableEq V] in
lemma exists_step_closer (hconn : G.Connected) {u v : V} (hne : u ≠ v) :
    ∃ u' : V, G.Adj u u' ∧ G.dist u' v + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne hne
  cases p with
  | nil =>
    rw [Walk.length_nil] at hp
    rw [← hp] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  | @cons _ w _ hadj p' =>
    refine ⟨w, hadj, ?_⟩
    have h1 : G.dist u v = p'.length + 1 := by simp [← hp]
    have h2 : G.dist w v ≤ p'.length := G.dist_le p'
    have h3 : G.dist u v ≤ 1 + G.dist w v := by
      have := hconn.dist_triangle (u := u) (v := w) (w := v)
      rwa [G.dist_eq_one_iff_adj.mpr hadj] at this
    omega

/-- For any connected graph `G`, there exists a valid zombie strategy. -/
noncomputable def defaultZombieStrategy (hconn : G.Connected) : ZombieStrategy G where
  init := Classical.choice hconn.nonempty
  move _ z s :=
    if h : z = s then z
    else Classical.choose (exists_step_closer hconn h)
  legal _ z s := by
    unfold LegalZombieMove
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, Classical.choose_spec (exists_step_closer hconn h)⟩

theorem dmg_le_zdmg (hconn : G.Connected) : dmg G ≤ zdmg G := by
  have hne : (Set.range fun σ : ZombieStrategy G => worstDamage G σ.toCopStrategy).Nonempty :=
    ⟨worstDamage G (defaultZombieStrategy hconn).toCopStrategy, defaultZombieStrategy hconn, rfl⟩
  apply le_csInf hne
  rintro _ ⟨σ, rfl⟩
  exact Nat.sInf_le ⟨σ.toCopStrategy, rfl⟩

lemma exists_optimal_copStrategy (hconn : G.Connected) :
    ∃ σ : CopStrategy G, worstDamage G σ = dmg G := by
  let σ₀ : CopStrategy G := (defaultZombieStrategy hconn).toCopStrategy
  have hne : (Set.range fun σ : CopStrategy G => worstDamage G σ).Nonempty :=
    ⟨worstDamage G σ₀, σ₀, rfl⟩
  exact Nat.sInf_mem hne

lemma play_captured_mono (σ : CopStrategy G) (τ : EvaderStrategy G) {t : ℕ}
    (hc : (play G σ τ t).captured = true) :
    ∀ t' ≥ t, play G σ τ t' = play G σ τ t := by
  intro t' ht'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht'
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcap : (play G σ τ (t + k)).captured = true := by
      rw [ih (Nat.le_add_right t k)]
      exact hc
    change playStep G σ τ (play G σ τ (t + k)) = play G σ τ t
    unfold playStep
    rw [if_pos hcap, ih (Nat.le_add_right t k)]

lemma play_captured_false_le (σ : CopStrategy G) (τ : EvaderStrategy G) {t t' : ℕ}
    (hle : t' ≤ t) (hnc : (play G σ τ t).captured = false) :
    (play G σ τ t').captured = false := by
  by_contra hc
  have hct : (play G σ τ t').captured = true := Bool.eq_true_of_not_eq_false hc
  have heq := play_captured_mono σ τ hct t hle
  rw [heq, hct] at hnc
  contradiction

end GameHelpers

/-! ## Section 3: Induced Paths, Induced Cycles, and Cycle-Gluing Helpers -/

section PathCycleHelpers

variable {V : Type*} {G : SimpleGraph V}

lemma isInducedPath_reverse {L : List V} (hL : IsInducedPath G L) :
    IsInducedPath G L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, ?_⟩
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Fin.getElem_fin, List.length_reverse] at hi hj ⊢
  simp only [List.getElem_reverse]
  have h := hL.2 ⟨L.length - 1 - i, by omega⟩ ⟨L.length - 1 - j, by omega⟩
  simp only [Fin.getElem_fin] at h
  rw [h]
  omega

lemma isInducedPath_take {L : List V} (hL : IsInducedPath G L) (k : ℕ) :
    IsInducedPath G (L.take k) := by
  refine ⟨hL.1.sublist (List.take_sublist k L), ?_⟩
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Fin.getElem_fin, List.length_take] at hi hj ⊢
  obtain ⟨_, hiL⟩ := Nat.lt_min.mp hi
  obtain ⟨_, hjL⟩ := Nat.lt_min.mp hj
  simp only [List.getElem_take]
  have h := hL.2 ⟨i, hiL⟩ ⟨j, hjL⟩
  simp only [Fin.getElem_fin] at h
  exact h

lemma isInducedPath_drop {L : List V} (hL : IsInducedPath G L) (k : ℕ) :
    IsInducedPath G (L.drop k) := by
  refine ⟨hL.1.sublist (List.drop_sublist k L), ?_⟩
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Fin.getElem_fin, List.length_drop] at hi hj ⊢
  simp only [List.getElem_drop]
  have h := hL.2 ⟨k + i, by omega⟩ ⟨k + j, by omega⟩
  simp only [Fin.getElem_fin] at h
  rw [h]
  omega

lemma isInducedPath_cons {x : V} {L : List V} (hL : IsInducedPath G L)
    (hx_not : x ∉ L) (hx_adj : ∀ j : Fin L.length, G.Adj x L[j] ↔ j.val = 0) :
    IsInducedPath G (x :: L) := by
  refine ⟨List.nodup_cons.mpr ⟨hx_not, hL.1⟩, fun i j => ?_⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp
  · simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    have h := hx_adj j'
    simp only [Fin.getElem_fin] at h
    rw [h]
    omega
  · simp only [Fin.getElem_fin, Fin.val_succ, Fin.val_zero, List.getElem_cons_succ,
      List.getElem_cons_zero]
    have h := hx_adj i'
    simp only [Fin.getElem_fin] at h
    rw [adj_comm, h]
    omega
  · simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
    have h := hL.2 i' j'
    simp only [Fin.getElem_fin] at h
    rw [h]
    omega

/-- Any shortest walk in an induced subgraph `G.induce S` yields an `IsInducedPath` in `G`. -/
lemma isInducedPath_of_induce_dist {S : Set V} {u v : S}
    (p : (G.induce S).Walk u v) (hp : p.length = (G.induce S).dist u v) :
    IsInducedPath G (p.support.map Subtype.val) := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hnodup : (p.support.map Subtype.val).Nodup :=
    hpath.support_nodup.map Subtype.val_injective
  refine ⟨hnodup, ?_⟩
  rintro ⟨i, hi'⟩ ⟨j, hj'⟩
  have hlen : p.support.length = p.length + 1 := p.length_support
  simp only [Fin.getElem_fin, List.length_map, hlen] at hi' hj' ⊢
  have hi : i ≤ p.length := by omega
  have hj : j ≤ p.length := by omega
  rw [List.getElem_map, List.getElem_map,
    ← Walk.getVert_eq_support_getElem (h := hi),
    ← Walk.getVert_eq_support_getElem (h := hj)]
  have shortcut (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length) (hab : a < b)
      (hadj : G.Adj (p.getVert a).1 (p.getVert b).1) : a + 1 = b := by
    have hadjS : (G.induce S).Adj (p.getVert a) (p.getVert b) := hadj
    let q : (G.induce S).Walk u v := (p.take a).append (.cons hadjS (p.drop b))
    have hq : (G.induce S).dist u v ≤ q.length := SimpleGraph.dist_le q
    have hqlen : q.length = a + 1 + (p.length - b) := by
      simp [q, Walk.take_length, Walk.drop_length, min_eq_left ha]
      omega
    rw [← hp, hqlen] at hq
    omega
  constructor
  · intro hadj
    rcases lt_trichotomy i j with hij | hij | hji
    · exact Or.inl (shortcut i j hi hj hij hadj)
    · exact absurd (hij ▸ hadj) (G.loopless.irrefl _)
    · exact Or.inr (shortcut j i hj hi hji hadj.symm)
  · intro hconsec
    rcases hconsec with h | h
    · subst h; exact p.adj_getVert_succ (by omega)
    · subst h; exact (p.adj_getVert_succ (by omega)).symm

/-- Any shortest walk in `G` yields an `IsInducedPath` in `G`. -/
lemma isInducedPath_of_dist {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    IsInducedPath G p.support := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  refine ⟨hpath.support_nodup, ?_⟩
  rintro ⟨i, hi'⟩ ⟨j, hj'⟩
  have hlen : p.support.length = p.length + 1 := p.length_support
  simp only [Fin.getElem_fin] at hi' hj' ⊢
  have hi : i ≤ p.length := by omega
  have hj : j ≤ p.length := by omega
  rw [← Walk.getVert_eq_support_getElem (h := hi),
      ← Walk.getVert_eq_support_getElem (h := hj)]
  have shortcut (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length) (hab : a < b)
      (hadj : G.Adj (p.getVert a) (p.getVert b)) : a + 1 = b := by
    let q : G.Walk u v := (p.take a).append (.cons hadj (p.drop b))
    have hq : G.dist u v ≤ q.length := SimpleGraph.dist_le q
    have hqlen : q.length = a + 1 + (p.length - b) := by
      simp [q, Walk.take_length, Walk.drop_length, min_eq_left ha]
      omega
    rw [← hp, hqlen] at hq
    omega
  constructor
  · intro hadj
    rcases lt_trichotomy i j with hij | hij | hji
    · exact Or.inl (shortcut i j hi hj hij hadj)
    · exact absurd (hij ▸ hadj) (G.loopless.irrefl _)
    · exact Or.inr (shortcut j i hj hi hji hadj.symm)
  · intro hconsec
    rcases hconsec with h | h
    · subst h; exact p.adj_getVert_succ (by omega)
    · subst h; exact (p.adj_getVert_succ (by omega)).symm

/-- Gluing two vertex-disjoint induced paths `A` and `B` along edges connecting their endpoints
produces an `IsInducedCycle` of length `A.length + B.length`. -/
lemma isInducedCycle_append {A B : List V}
    (hA : IsInducedPath G A) (hB : IsInducedPath G B)
    (hAlen : 1 ≤ A.length) (hBlen : 1 ≤ B.length)
    (hlen : 4 ≤ A.length + B.length)
    (hdisj : A.Disjoint B)
    (hadj₁ : G.Adj A[0] B[B.length - 1])
    (hadj₂ : G.Adj A[A.length - 1] B[0])
    (hcross : ∀ (i : Fin A.length) (j : Fin B.length),
      G.Adj A[i] B[j] → (i.val = 0 ∧ j.val = B.length - 1) ∨ (i.val = A.length - 1 ∧ j.val = 0)) :
    IsInducedCycle G (A ++ B) := by
  refine ⟨by simp; omega,
    List.nodup_append.mpr ⟨hA.1, hB.1, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩, ?_⟩
  rintro ⟨i, hiN⟩ ⟨j, hjN⟩
  simp only [Fin.getElem_fin, List.length_append] at hiN hjN ⊢
  have mod_eq (a b : ℕ) (ha : a < A.length + B.length) (hb : b < A.length + B.length) :
      (a + 1) % (A.length + B.length) = b ↔
        (a + 1 = b ∨ (a + 1 = A.length + B.length ∧ b = 0)) := by
    by_cases h : a + 1 < A.length + B.length
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have ha1 : a + 1 = A.length + B.length := by omega
      rw [ha1, Nat.mod_self]
      omega
  by_cases hi : i < A.length <;> by_cases hj : j < A.length
  · -- both in A
    rw [List.getElem_append_left hi, List.getElem_append_left hj]
    have hAij := hA.2 ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Fin.getElem_fin] at hAij
    rw [hAij, mod_eq i j hiN hjN, mod_eq j i hjN hiN]
    omega
  · -- i in A, j in B
    have hj' : j - A.length < B.length := by omega
    rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
    rw [mod_eq i j hiN hjN, mod_eq j i hjN hiN]
    constructor
    · intro hadj
      have hcr := hcross ⟨i, hi⟩ ⟨j - A.length, hj'⟩
      simp only [Fin.getElem_fin] at hcr
      rcases hcr hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; omega
      · left; left; omega
    · intro h
      rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩)
      · have hi1 : i = A.length - 1 := by omega
        have hj0 : j - A.length = 0 := by omega
        simpa [hi1, hj0] using hadj₂
      · omega
      · omega
      · have hi0 : i = 0 := h2
        have hj1 : j - A.length = B.length - 1 := by omega
        simpa [hi0, hj1] using hadj₁
  · -- i in B, j in A
    have hi' : i - A.length < B.length := by omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
    rw [adj_comm, mod_eq i j hiN hjN, mod_eq j i hjN hiN]
    constructor
    · intro hadj
      have hcr := hcross ⟨j, hj⟩ ⟨i - A.length, hi'⟩
      simp only [Fin.getElem_fin] at hcr
      rcases hcr hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; right; omega
      · right; left; omega
    · intro h
      rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩)
      · omega
      · have hj0 : j = 0 := h2
        have hi1 : i - A.length = B.length - 1 := by omega
        simpa [hj0, hi1] using hadj₁
      · have hj1 : j = A.length - 1 := by omega
        have hi0 : i - A.length = 0 := by omega
        simpa [hj1, hi0] using hadj₂
      · omega
  · -- both in B
    have hi' : i - A.length < B.length := by omega
    have hj' : j - A.length < B.length := by omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hi),
        List.getElem_append_right (Nat.le_of_not_lt hj)]
    have hBij := hB.2 ⟨i - A.length, hi'⟩ ⟨j - A.length, hj'⟩
    simp only [Fin.getElem_fin] at hBij
    rw [hBij, mod_eq i j hiN hjN, mod_eq j i hjN hiN]
    omega

/-- Lift a walk in `G` whose support is contained in `S` to a walk in `G.induce S`. -/
def walkInduce {S : Set V} : ∀ {a b : V} (p : G.Walk a b) (hp : ∀ v ∈ p.support, v ∈ S),
    (G.induce S).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons h q, hp =>
    let hq : ∀ v ∈ q.support, v ∈ S := fun v hv => hp v (List.mem_cons_of_mem a hv)
    Walk.cons (show (G.induce S).Adj ⟨a, hp a (Walk.start_mem_support _)⟩
      ⟨_, hq _ q.start_mem_support⟩ from h) (walkInduce q hq)

lemma walkInduce_length {S : Set V} {a b : V} (p : G.Walk a b) (hp : ∀ v ∈ p.support, v ∈ S) :
    (walkInduce p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [walkInduce, ih]

end PathCycleHelpers

/-! ## Section 4: Lemmas 1–5 and Theorem 1 (`chordal_dmg_eq_zdmg`) -/

section Theorem1

variable {V : Type*} {G : SimpleGraph V}

/-- Helper: every vertex `x` on a shortest walk `p : G.Walk u v` satisfies
`G.dist u x + G.dist x v = G.dist u v`. -/
lemma dist_add_dist_eq_of_mem_support {u v x : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (hx : x ∈ p.support) :
    G.dist u x + G.dist x v = G.dist u v := by
  classical
  have h1 := G.length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)
  have h2 := G.length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hx)
  have hlen : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

/-- Helper: on a shortest walk `p : G.Walk u v`, `G.dist u (p.getVert i) = i` for `i ≤ p.length`. -/
lemma dist_getVert_eq_of_dist {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have h1 : G.dist u (p.getVert i) ≤ (p.take i).length := SimpleGraph.dist_le (p.take i)
  have h2 : G.dist (p.getVert i) v ≤ (p.drop i).length := SimpleGraph.dist_le (p.drop i)
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    (p.take i).reachable.dist_triangle_left v
  simp only [Walk.take_length, Walk.drop_length, min_eq_left hi] at h1 h2
  omega

/-- Helper: on a shortest walk `p : G.Walk u v`, `G.dist (p.getVert i) v = p.length - i` for `i ≤ p.length`. -/
lemma dist_getVert_right_eq_of_dist {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) v = p.length - i := by
  have h1 : G.dist u (p.getVert i) ≤ (p.take i).length := SimpleGraph.dist_le (p.take i)
  have h2 : G.dist (p.getVert i) v ≤ (p.drop i).length := SimpleGraph.dist_le (p.drop i)
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    (p.take i).reachable.dist_triangle_left v
  simp only [Walk.take_length, Walk.drop_length, min_eq_left hi] at h1 h2
  omega

/-- **Lemma 1 (Ball Convexity in Chordal Graphs):**
If `G` is connected and chordal, `r ≥ 1`, and `u, v ∈ B_r(w)`, then every shortest `u`–`v`
path lies entirely in `B_r(w)`. -/
lemma chordal_ball_convex (hconn : G.Connected) (hchord : IsChordal G) :
    ∀ (r : ℕ), 1 ≤ r → ∀ {w u v : V}, G.dist u w ≤ r → G.dist v w ≤ r →
      ∀ (p : G.Walk u v), p.length = G.dist u v → ∀ x ∈ p.support, G.dist x w ≤ r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ihr =>
    intro hr w u v hu hw p hp x hx
    suffices hmain : ∀ (m : ℕ), ∀ {u v : V}, G.dist u w ≤ r → G.dist v w ≤ r →
        ∀ (p : G.Walk u v), p.length = m → p.length = G.dist u v →
          ∀ x ∈ p.support, G.dist x w ≤ r from
      hmain p.length hu hw p rfl hp x hx
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro u v hu hw p hpm hp x hx
      by_contra hgt
      push Not at hgt
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm1 : p.length ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
        · cases p with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hx
            subst hx
            omega
          | cons _ _ => simp at h0
        · cases p with
          | nil => simp at h1
          | @cons _ v' _ hadj p' =>
            simp only [Walk.length_cons] at h1
            have hp0 : p'.length = 0 := by omega
            cases p' with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> omega
            | cons _ _ => simp at hp0
      -- Every internal vertex has dist > r
      have h_int : ∀ i : ℕ, 0 < i → i < p.length → r + 1 ≤ G.dist (p.getVert i) w := by
        intro i hi0 him
        by_contra hle
        push Not at hle
        have hle' : G.dist (p.getVert i) w ≤ r := by omega
        obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
        have hkp : k ≤ p.length := by rw [p.length_support] at hk; omega
        rw [← Walk.getVert_eq_support_getElem (h := hkp)] at hkx
        by_cases hki : k ≤ i
        · have hx_take : x ∈ (p.take i).support := by
            have htx : x = (p.take i).getVert k := by
              rw [Walk.take_getVert, min_eq_right hki, hkx]
            rw [htx]
            exact Walk.getVert_mem_support _ _
          have hlen_take : (p.take i).length = i := by simp [Walk.take_length, min_eq_left him.le]
          have hdist_take : (p.take i).length = G.dist u (p.getVert i) := by
            rw [hlen_take, dist_getVert_eq_of_dist p hp him.le]
          have := ihm i (by omega) hu hle' (p.take i) hlen_take hdist_take x hx_take
          omega
        · have hik : i ≤ k := by omega
          have hx_drop : x ∈ (p.drop i).support := by
            have hdx : x = (p.drop i).getVert (k - i) := by
              rw [Walk.drop_getVert, show i + (k - i) = k by omega, hkx]
            rw [hdx]
            exact Walk.getVert_mem_support _ _
          have hlen_drop : (p.drop i).length = p.length - i := Walk.drop_length p i
          have hdist_drop : (p.drop i).length = G.dist (p.getVert i) v := by
            rw [hlen_drop, dist_getVert_right_eq_of_dist p hp him.le]
          have := ihm (p.length - i) (by omega) hle' hw (p.drop i) hlen_drop hdist_drop x hx_drop
          omega
      -- Deduce dist u w = r and dist v w = r
      have hdu : G.dist u w = r := by
        by_contra hne
        have hu1 : G.dist u w ≤ r - 1 := by omega
        have h1 : G.dist (p.getVert 1) w ≤ G.dist u w + 1 := by
          have := hconn.dist_triangle (u := p.getVert 1) (v := u) (w := w)
          have hadj1 : G.Adj u (p.getVert 1) := by
            simpa using p.adj_getVert_succ (i := 0) (by omega)
          rw [G.dist_comm (u := p.getVert 1) (v := u), G.dist_eq_one_iff_adj.mpr hadj1] at this
          omega
        have := h_int 1 (by omega) (by omega)
        omega
      have hdv : G.dist v w = r := by
        by_contra hne
        have hv1 : G.dist v w ≤ r - 1 := by omega
        have h1 : G.dist (p.getVert (p.length - 1)) w ≤ G.dist v w + 1 := by
          have := hconn.dist_triangle (u := p.getVert (p.length - 1)) (v := v) (w := w)
          have hadj1 : G.Adj (p.getVert (p.length - 1)) v := by
            have := p.adj_getVert_succ (i := p.length - 1) (by omega)
            rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at this
          rw [G.dist_eq_one_iff_adj.mpr hadj1] at this
          omega
        have := h_int (p.length - 1) (by omega) (by omega)
        omega
      -- Pick y0, ym at distance r - 1 from w
      have hy0_ex : ∃ y₀, G.Adj u y₀ ∧ G.dist y₀ w = r - 1 := by
        have hne : u ≠ w := fun h => by rw [h, G.dist_self] at hdu; omega
        obtain ⟨y₀, hadj, hd⟩ := exists_step_closer hconn hne
        exact ⟨y₀, hadj, by omega⟩
      have hym_ex : ∃ yₘ, G.Adj v yₘ ∧ G.dist yₘ w = r - 1 := by
        have hne : v ≠ w := fun h => by rw [h, G.dist_self] at hdv; omega
        obtain ⟨yₘ, hadj, hd⟩ := exists_step_closer hconn hne
        exact ⟨yₘ, hadj, by omega⟩
      obtain ⟨y₀, hadj₀, hdy₀⟩ := hy0_ex
      obtain ⟨yₘ, hadjₘ, hdyₘ⟩ := hym_ex
      obtain ⟨R, hR⟩ := hconn.exists_walk_length_eq_dist y₀ yₘ
      have hR_ball : ∀ q ∈ R.support, G.dist q w ≤ r - 1 := by
        intro q hq
        rcases eq_or_lt_of_le hr with rfl | hr2
        · have hy0w : y₀ = w := hconn.dist_eq_zero_iff.mp (by omega)
          have hymw : yₘ = w := hconn.dist_eq_zero_iff.mp (by omega)
          have hR0 : R.length = 0 := by rw [hR, hy0w, hymw, G.dist_self]
          have hq' : q = y₀ := by
            cases R with
            | nil => simpa using hq
            | cons _ _ => simp at hR0
          rw [hq', hy0w, G.dist_self]
        · exact ihr (r - 1) (by omega) (by omega) (by omega) (by omega) R hR q hq
      -- Build shortest path P' in G[V(R) ∪ {u, v}]
      let S : Set V := { z | z ∈ R.support ∨ z = u ∨ z = v }
      have huS : u ∈ S := Or.inr (Or.inl rfl)
      have hvS : v ∈ S := Or.inr (Or.inr rfl)
      have hRS : ∀ q ∈ R.support, q ∈ S := fun q hq => Or.inl hq
      have hreachS : (G.induce S).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := by
        let wR : (G.induce S).Walk ⟨y₀, hRS _ R.start_mem_support⟩
            ⟨yₘ, hRS _ R.end_mem_support⟩ := walkInduce R hRS
        exact ⟨Walk.cons (show (G.induce S).Adj ⟨u, huS⟩ ⟨y₀, hRS _ R.start_mem_support⟩ from hadj₀)
          (wR.append (.cons (show (G.induce S).Adj ⟨yₘ, hRS _ R.end_mem_support⟩ ⟨v, hvS⟩ from hadjₘ.symm)
            .nil))⟩
      obtain ⟨P', hP'⟩ := hreachS.exists_walk_length_eq_dist
      have hP'len : 2 ≤ P'.length := by
        have hle2 : G.dist u v ≤ (P'.map ⟨Subtype.val, fun h => h⟩).length :=
          G.dist_le _
        rw [Walk.length_map] at hle2
        omega
      let A := p.support
      let L := P'.support.map Subtype.val
      let B := ((L.drop 1).take (L.length - 2)).reverse
      have hA : IsInducedPath G A := isInducedPath_of_dist p hp
      have hL : IsInducedPath G L := isInducedPath_of_induce_dist P' hP'
      have hLlen : L.length = P'.length + 1 := by simp [L, P'.length_support]
      have hAlen_eq : A.length = p.length + 1 := p.length_support
      have hB : IsInducedPath G B :=
        isInducedPath_reverse (isInducedPath_take (isInducedPath_drop hL 1) (L.length - 2))
      have hBlen_eq : B.length = P'.length - 1 := by
        simp [B, L, P'.length_support]
      have hAlen : 3 ≤ A.length := by omega
      have hBlen : 1 ≤ B.length := by omega
      have hB_get (j : ℕ) (hj : j < B.length) :
          B[j] = L[L.length - 2 - j] := by
        have hsublen : (List.take (L.length - 2) (List.drop 1 L)).length = B.length := by
          simp [B]
        simp only [B]
        rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
        congr 1
        omega
      have hL0 : L[0] = u := by simp [L]
      have hLend : L[L.length - 1] = v := by
        have hPend : P'.support[P'.length]'(by rw [P'.length_support]; omega) = ⟨v, hvS⟩ := by
          simp [← Walk.getVert_eq_support_getElem P' (n := P'.length) le_rfl]
        simp only [L, hLlen, Nat.add_sub_cancel, List.getElem_map, hPend]
      have hB_mem (q : V) (hq : q ∈ B) : q ∈ R.support ∧ G.dist q w ≤ r - 1 := by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        rw [hB_get j hj]
        have hk1 : 1 ≤ L.length - 2 - j := by omega
        have hk2 : L.length - 2 - j < L.length - 1 := by omega
        have hqS : L[L.length - 2 - j] ∈ S := by
          simp only [L, List.getElem_map]
          exact (P'.support[L.length - 2 - j]'(by rw [P'.length_support]; omega)).2
        have hq_ne_u : L[L.length - 2 - j] ≠ L[0] := by
          intro heq
          have hinj := hL.1.getElem_inj_iff.mp heq
          omega
        have hq_ne_v : L[L.length - 2 - j] ≠ L[L.length - 1] := by
          intro heq
          have hinj := hL.1.getElem_inj_iff.mp heq
          omega
        rcases hqS with hqR | hqu | hqv
        · exact ⟨hqR, hR_ball _ hqR⟩
        · exact absurd (hqu.trans hL0.symm) hq_ne_u
        · exact absurd (hqv.trans hLend.symm) hq_ne_v
      have hA0 : A[0] = u := by simp [A]
      have hAend : A[A.length - 1] = v := by
        simp [A, p.length_support]
      have hA_dist (i : ℕ) (hi : i < A.length) : r ≤ G.dist A[i] w := by
        by_cases hi0 : i = 0
        · subst hi0; rw [hA0, hdu]
        · by_cases hiend : i = A.length - 1
          · subst hiend; rw [hAend, hdv]
          · have hp_i : A[i] = p.getVert i := by
              simp [A]
              exact (Walk.getVert_eq_support_getElem p (h := by omega)).symm
            rw [hp_i]
            have := h_int i (by omega) (by omega)
            omega
      have hdisj : A.Disjoint B := by
        intro q hqA hqB
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqA
        have h1 := hA_dist i hi
        have h2 := (hB_mem _ hqB).2
        omega
      have hadj₁ : G.Adj A[0] B[B.length - 1] := by
        have hBend : B[B.length - 1] = L[1] := by
          rw [hB_get (B.length - 1) (by omega)]
          congr 1
          omega
        have hL01 : G.Adj L[0] L[1] := by
          have h := hL.2 ⟨0, by omega⟩ ⟨1, by omega⟩
          simp only [Fin.getElem_fin] at h
          exact h.mpr (Or.inl trivial)
        rw [hL0] at hL01
        rw [hA0, hBend]
        exact hL01
      have hadj₂ : G.Adj A[A.length - 1] B[0] := by
        have hB0 : B[0] = L[L.length - 2] := by
          rw [hB_get 0 (by omega)]
          congr 1
        have hLend2 : G.Adj L[L.length - 1] L[L.length - 2] := by
          have h := hL.2 ⟨L.length - 1, by omega⟩ ⟨L.length - 2, by omega⟩
          simp only [Fin.getElem_fin] at h
          exact h.mpr (Or.inr (by omega))
        rw [hLend] at hLend2
        rw [hAend, hB0]
        exact hLend2
      have hcross : ∀ (i : Fin A.length) (j : Fin B.length),
          G.Adj A[i] B[j] →
            (i.val = 0 ∧ j.val = B.length - 1) ∨ (i.val = A.length - 1 ∧ j.val = 0) := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
        simp only [Fin.getElem_fin] at hadj ⊢
        have hBmem : B[j] ∈ B := List.getElem_mem hj
        have hBdist : G.dist B[j] w ≤ r - 1 := (hB_mem _ hBmem).2
        by_cases hi0 : i = 0
        · left
          have hAi0 : A[i] = u := by subst hi0; exact hA0
          rw [hAi0, hB_get j hj] at hadj
          have hLadj := hL.2 ⟨0, by omega⟩ ⟨L.length - 2 - j, by omega⟩
          simp only [Fin.getElem_fin, hL0] at hLadj
          have := hLadj.mp hadj
          omega
        · by_cases hiend : i = A.length - 1
          · right
            have hAiend : A[i] = v := by subst hiend; exact hAend
            rw [hAiend, hB_get j hj] at hadj
            have hLadj := hL.2 ⟨L.length - 1, by omega⟩ ⟨L.length - 2 - j, by omega⟩
            simp only [Fin.getElem_fin, hLend] at hLadj
            have := hLadj.mp hadj
            omega
          · exfalso
            have hp_i : A[i] = p.getVert i := by
              simp [A]
              exact (Walk.getVert_eq_support_getElem p (h := by omega)).symm
            rw [hp_i] at hadj
            have h_gt := h_int i (by omega) (by omega)
            have htri : G.dist (p.getVert i) w ≤ G.dist (p.getVert i) B[j] + G.dist B[j] w :=
              hconn.dist_triangle
            rw [G.dist_eq_one_iff_adj.mpr hadj] at htri
            omega
      exact hchord (A ++ B) (by simp; omega)
        (isInducedCycle_append hA hB (by omega) hBlen (by omega) hdisj hadj₁ hadj₂ hcross)

/-- Corollary of Lemma 1: if `a, b ∈ N(u) ∩ B_r(w)` (`r ≥ 1`) while `u ∉ B_r(w)`, then `a ∈ N[b]`. -/
lemma ball_convex_adj_of_common_neighbor (hconn : G.Connected) (hchord : IsChordal G)
    {r : ℕ} (hr : 1 ≤ r) {w u a b : V}
    (ha : G.dist a w ≤ r) (hb : G.dist b w ≤ r) (hgt : r < G.dist u w)
    (hua : G.Adj u a) (hub : G.Adj u b) :
    a = b ∨ G.Adj a b := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hab, hnadj⟩ := hnot
  let p : G.Walk a b := Walk.cons hua.symm (Walk.cons hub .nil)
  have hp_len : p.length = 2 := rfl
  have hdist2 : G.dist a b = 2 := by
    have hle := G.dist_le p
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hab hnadj
    omega
  have hu_mem : u ∈ p.support := by simp [p]
  have := chordal_ball_convex hconn hchord r hr ha hb p (hp_len.trans hdist2.symm) u hu_mem
  omega

/-- Auxiliary helper for Lemma 2: if `a ≠ b` are neighbors of `c`, connected by paths avoiding `c`
whose endpoints are equal or adjacent, and `¬ G.Adj a b`, then some internal vertex of the union
is adjacent to both `c` and `b`. -/
lemma chordal_triangle_corner_aux (hchord : IsChordal G)
    {c a b s₁ s₂ : V} (hca : G.Adj c a) (hcb : G.Adj c b) (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (p : G.Walk a s₁) (q : G.Walk b s₂) (hs : s₁ = s₂ ∨ G.Adj s₁ s₂)
    (hp_ne : ∀ x ∈ p.support.tail, x ≠ c)
    (hq_ne : ∀ y ∈ q.support.tail, y ≠ c) :
    ∃ x : V, (x ∈ p.support.tail ∨ x ∈ q.support.tail) ∧ x ≠ a ∧ x ≠ b ∧ G.Adj c x ∧ G.Adj x b := by
  classical
  let S : Set V := { z | z ∈ p.support ∨ z ∈ q.support }
  have haS : a ∈ S := Or.inl p.start_mem_support
  have hbS : b ∈ S := Or.inr q.start_mem_support
  have hpS : ∀ x ∈ p.support, x ∈ S := fun x hx => Or.inl hx
  have hqS : ∀ y ∈ q.support, y ∈ S := fun y hy => Or.inr hy
  have hc_not_S : c ∉ S := by
    rintro (hc | hc)
    · rw [p.mem_support_iff] at hc
      rcases hc with rfl | hc
      · exact G.loopless.irrefl _ hca
      · exact hp_ne c hc rfl
    · rw [q.mem_support_iff] at hc
      rcases hc with rfl | hc
      · exact G.loopless.irrefl _ hcb
      · exact hq_ne c hc rfl
  have hreach : (G.induce S).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ := by
    let wp := walkInduce p hpS
    let wq := (walkInduce q hqS).reverse
    rcases hs with rfl | hadj
    · exact ⟨wp.append wq⟩
    · exact ⟨wp.append (Walk.cons (show (G.induce S).Adj ⟨s₁, hpS _ p.end_mem_support⟩
        ⟨s₂, hqS _ q.end_mem_support⟩ from hadj) wq)⟩
  obtain ⟨R, hR⟩ := hreach.exists_walk_length_eq_dist
  have hRlen : 2 ≤ R.length := by
    rcases Nat.lt_trichotomy R.length 1 with h0 | h1 | h2
    · have : R.length = 0 := by omega
      have ha_eq_b : (⟨a, haS⟩ : S) = ⟨b, hbS⟩ := Walk.eq_of_length_eq_zero this
      exact absurd (congrArg Subtype.val ha_eq_b) hab
    · have hadj : (G.induce S).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := Walk.adj_of_length_eq_one h1
      exact absurd hadj hnadj
    · exact h2
  let L := R.support.map Subtype.val
  have hL : IsInducedPath G L := isInducedPath_of_induce_dist R hR
  have hLlen : L.length = R.length + 1 := by simp [L, R.length_support]
  have hL0 : L[0] = a := by simp [L]
  have hLend : L[L.length - 1] = b := by
    have hRend : R.support[R.length]'(by rw [R.length_support]; omega) = ⟨b, hbS⟩ := by
      simp [← Walk.getVert_eq_support_getElem R (n := R.length) le_rfl]
    simp only [L, hLlen, Nat.add_sub_cancel, List.getElem_map, hRend]
  have hLS : ∀ x ∈ L, x ∈ S := by
    intro x hx
    simp only [L, List.mem_map] at hx
    rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hc_not_L : c ∉ L := fun hc => hc_not_S (hLS c hc)
  let idxs : Finset (Fin (L.length - 1)) := Finset.univ.filter (fun i => G.Adj c L[i.val])
  have h0_mem : (⟨0, by omega⟩ : Fin (L.length - 1)) ∈ idxs := by
    simp only [idxs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hL0]
    exact hca
  have hne_idxs : idxs.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
  let kf : Fin (L.length - 1) := idxs.max' hne_idxs
  let k : ℕ := kf.val
  have hk_mem : kf ∈ idxs := Finset.max'_mem idxs hne_idxs
  have hk_lt : k < L.length - 1 := kf.isLt
  have hk_adj : G.Adj c L[k] := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ i (hil : i < L.length - 1), k < i → ¬ G.Adj c L[i] := by
    intro i hil hki hadj
    have hi_mem : (⟨i, hil⟩ : Fin (L.length - 1)) ∈ idxs := by
      simpa [idxs] using hadj
    have := Finset.le_max' idxs ⟨i, hil⟩ hi_mem
    change i ≤ k at this
    omega
  have hk_eq : k = L.length - 2 := by
    by_contra hk_ne
    have hdrop_len : 3 ≤ (L.drop k).length := by rw [List.length_drop]; omega
    have hdrop : IsInducedPath G (L.drop k) := isInducedPath_drop hL k
    have hc_not_drop : c ∉ L.drop k := fun hc => hc_not_L (List.mem_of_mem_drop hc)
    have hadj₁ : G.Adj (L.drop k)[0] ([c])[([c]).length - 1] := by
      simp only [List.length_singleton, Nat.sub_self, List.getElem_singleton, List.getElem_drop,
        add_zero]
      exact hk_adj.symm
    have hadj₂ : G.Adj (L.drop k)[(L.drop k).length - 1] ([c])[0] := by
      simp only [List.getElem_singleton, List.getElem_drop, List.length_drop]
      have hidx : k + (L.length - k - 1) = L.length - 1 := by omega
      simp only [hidx, hLend]
      exact hcb.symm
    have hcross : ∀ (i : Fin (L.drop k).length) (j : Fin ([c]).length),
        G.Adj (L.drop k)[i] ([c])[j] →
          (i.val = 0 ∧ j.val = ([c]).length - 1) ∨
          (i.val = (L.drop k).length - 1 ∧ j.val = 0) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
      simp only [Fin.getElem_fin, List.length_singleton, Nat.sub_self, List.getElem_singleton,
        List.getElem_drop, List.length_drop] at hi hj hadj ⊢
      have hj0 : j = 0 := by omega
      by_cases hi0 : i = 0
      · exact Or.inl ⟨hi0, hj0⟩
      · by_cases hiend : i = L.length - k - 1
        · exact Or.inr ⟨hiend, hj0⟩
        · exfalso
          exact hk_max (k + i) (by omega) (by omega) hadj.symm
    have hsing : IsInducedPath G [c] := by
      refine ⟨by simp, ?_⟩
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [List.length_singleton] at hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp
    have hcyc := isInducedCycle_append hdrop hsing
      (by omega) (by simp) (by rw [List.length_singleton]; omega) (by simp [hc_not_drop])
      hadj₁ hadj₂ hcross
    exact hchord ((L.drop k) ++ [c]) (by rw [List.length_append, List.length_singleton]; omega) hcyc
  -- Now k = L.length - 2 ≥ 1
  have hk_pos : 0 < k := by omega
  let x := L[L.length - 2]
  have hx_mem : x ∈ L := List.getElem_mem (by omega)
  have hx_ne_a : x ≠ a := by
    intro heq
    have h0 : L[L.length - 2] = L[0] := heq.trans hL0.symm
    have := hL.1.getElem_inj_iff.mp h0
    omega
  have hx_ne_b : x ≠ b := by
    intro heq
    have hend : L[L.length - 2] = L[L.length - 1] := heq.trans hLend.symm
    have := hL.1.getElem_inj_iff.mp hend
    omega
  have hx_S : x ∈ p.support.tail ∨ x ∈ q.support.tail := by
    rcases hLS x hx_mem with hx_p | hx_q
    · rw [p.mem_support_iff] at hx_p
      rcases hx_p with hxa | hx_p
      · exact absurd hxa hx_ne_a
      · exact Or.inl hx_p
    · rw [q.mem_support_iff] at hx_q
      rcases hx_q with hxb | hx_q
      · exact absurd hxb hx_ne_b
      · exact Or.inr hx_q
  have hx_adj_c : G.Adj c x := by
    have heq : L[L.length - 2] = L[k] := by congr 1; omega
    simpa [x, heq] using hk_adj
  have hx_adj_b : G.Adj x b := by
    have h := hL.2 ⟨L.length - 2, by omega⟩ ⟨L.length - 1, by omega⟩
    simp only [Fin.getElem_fin, hLend] at h
    exact h.mpr (Or.inl (by omega))
  exact ⟨x, hx_S, hx_ne_a, hx_ne_b, hx_adj_c, hx_adj_b⟩

/-- **Lemma 2(1) (Chordal Triangle-Corner Adjacency, Part 1):** -/
lemma chordal_triangle_corner₁ (hchord : IsChordal G)
    {c a b s₁ s₂ : V} (hca : G.Adj c a) (hcb : G.Adj c b) (hab : a ≠ b)
    (p : G.Walk a s₁) (q : G.Walk b s₂) (hs : s₁ = s₂ ∨ G.Adj s₁ s₂)
    (hp : ∀ x ∈ p.support.tail, 2 ≤ G.dist c x)
    (hq : ∀ y ∈ q.support.tail, 2 ≤ G.dist c y) :
    G.Adj a b := by
  by_contra hnadj
  have hp_ne : ∀ x ∈ p.support.tail, x ≠ c := fun x hx hxc => by
    have := hp x hx; rw [hxc, G.dist_self] at this; omega
  have hq_ne : ∀ y ∈ q.support.tail, y ≠ c := fun y hy hyc => by
    have := hq y hy; rw [hyc, G.dist_self] at this; omega
  obtain ⟨x, hxS, _, _, hcx, _⟩ :=
    chordal_triangle_corner_aux hchord hca hcb hab hnadj p q hs hp_ne hq_ne
  have hdist1 : G.dist c x = 1 := G.dist_eq_one_iff_adj.mpr hcx
  rcases hxS with hxp | hxq
  · have := hp x hxp; omega
  · have := hq x hxq; omega

/-- **Lemma 2(2) (Chordal Triangle-Corner Adjacency, Part 2):** -/
lemma chordal_triangle_corner₂ (hchord : IsChordal G)
    {c a b q₁ s₁ s₂ : V} (hca : G.Adj c a) (hcb : G.Adj c b) (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (p : G.Walk a s₁) (hbq : G.Adj b q₁) (q' : G.Walk q₁ s₂) (hs : s₁ = s₂ ∨ G.Adj s₁ s₂)
    (hp : ∀ x ∈ p.support.tail, 2 ≤ G.dist c x)
    (hq₁_ne : q₁ ≠ c)
    (hq' : ∀ y ∈ q'.support.tail, 2 ≤ G.dist c y) :
    G.Adj c q₁ := by
  have hp_ne : ∀ x ∈ p.support.tail, x ≠ c := fun x hx hxc => by
    have := hp x hx; rw [hxc, G.dist_self] at this; omega
  have hq_ne : ∀ y ∈ (Walk.cons hbq q').support.tail, y ≠ c := by
    intro y hy
    simp only [Walk.support_cons, List.tail_cons] at hy
    rw [q'.mem_support_iff] at hy
    rcases hy with rfl | hy
    · exact hq₁_ne
    · intro hyc; have := hq' y hy; rw [hyc, G.dist_self] at this; omega
  obtain ⟨x, hxS, _, _, hcx, _⟩ :=
    chordal_triangle_corner_aux hchord hca hcb hab hnadj p (Walk.cons hbq q') hs hp_ne hq_ne
  have hdist1 : G.dist c x = 1 := G.dist_eq_one_iff_adj.mpr hcx
  rcases hxS with hxp | hxq
  · have := hp x hxp; omega
  · simp only [Walk.support_cons, List.tail_cons] at hxq
    rw [q'.mem_support_iff] at hxq
    rcases hxq with rfl | hxq'
    · exact hcx
    · have := hq' x hxq'; omega

/-- Helper: if `q = Walk.cons h q'` is a shortest `a`–`v` walk, then every vertex `y ∈ q'.support.tail`
satisfies `G.dist y v + 2 ≤ q.length`. -/
lemma dist_add_two_le_of_mem_tail_tail {a q₁ v : V} {h : G.Adj a q₁} (q' : G.Walk q₁ v)
    (hq : (Walk.cons h q').length = G.dist a v) {y : V} (hy : y ∈ q'.support.tail) :
    G.dist y v + 2 ≤ (Walk.cons h q').length := by
  have hy_mem : y ∈ q'.support := List.mem_of_mem_tail hy
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy_mem
  have hkq' : k ≤ q'.length := by rw [q'.length_support] at hk; omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have hq'0 : q'.support[0] = q₁ := by simp
    rw [hq'0] at hky
    have hnodup : (Walk.cons h q').support.Nodup :=
      (Walk.isPath_of_length_eq_dist _ hq).support_nodup
    simp only [Walk.support_cons] at hnodup
    have hq'_nodup : q'.support.Nodup := hnodup.of_cons
    rw [← q'.cons_tail_support] at hq'_nodup
    rw [List.nodup_cons] at hq'_nodup
    exact hq'_nodup.1 (hky ▸ hy)
  have hky' : q'.getVert k = y := by
    rw [Walk.getVert_eq_support_getElem (h := hkq'), hky]
  have hd : G.dist y v ≤ q'.length - k := by
    rw [← hky']
    simpa [Walk.drop_length] using G.dist_le (q'.drop k)
  simp only [Walk.length_cons]
  omega

/-- Helper: if `p` is a shortest `a`–`v` walk, then every vertex `x ∈ p.support.tail`
satisfies `G.dist x v + 1 ≤ p.length`. -/
lemma dist_add_one_le_of_mem_tail {a v : V} (p : G.Walk a v)
    (hp : p.length = G.dist a v) {x : V} (hx : x ∈ p.support.tail) :
    G.dist x v + 1 ≤ p.length := by
  have hx_mem : x ∈ p.support := List.mem_of_mem_tail hx
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx_mem
  have hkp : k ≤ p.length := by rw [p.length_support] at hk; omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have hp0 : p.support[0] = a := by simp
    rw [hp0] at hkx
    have hnodup : p.support.Nodup := (Walk.isPath_of_length_eq_dist _ hp).support_nodup
    have hptail : p.support = a :: p.support.tail := (p.cons_tail_support).symm
    rw [hptail, List.nodup_cons] at hnodup
    exact hnodup.1 (hkx ▸ hx)
  have hkx' : p.getVert k = x := by
    rw [Walk.getVert_eq_support_getElem (h := hkp), hkx]
  have hd : G.dist x v ≤ p.length - k := by
    rw [← hkx']
    simpa [Walk.drop_length] using G.dist_le (p.drop k)
  omega

/-- **Lemma 3 (Pursuer Geodesic Step):**
If `G` is connected and chordal and `d(u, w) + d(w, v) = d(u, v)` with `d(w, v) ≥ 2`,
then for every `u' ∈ N_G[u]`, there exists `w' ∈ N_G(w)` with `d(w', v) = d(w, v) - 1`
such that `d(u', w') + d(w', v) = d(u', v)`. -/
lemma pursuer_geodesic_step (hconn : G.Connected) (hchord : IsChordal G) :
    ∀ (k : ℕ), ∀ {u w v u' : V},
      G.dist u w = k →
      G.dist u w + G.dist w v = G.dist u v →
      2 ≤ G.dist w v →
      (u' = u ∨ G.Adj u u') →
      ∃ w' : V, G.Adj w w' ∧ G.dist w' v + 1 = G.dist w v ∧ G.dist u' w' + G.dist w' v = G.dist u' v := by
  intro k
  induction k with
  | zero =>
    intro u w v u' hkw hgeod hdwv hu'
    have huw : u = w := hconn.dist_eq_zero_iff.mp hkw
    subst huw
    rcases hu' with rfl | hadj
    · have hne : u' ≠ v := fun h => by rw [h, G.dist_self] at hdwv; omega
      obtain ⟨w', hw', hdw'⟩ := exists_step_closer hconn hne
      refine ⟨w', hw', hdw', ?_⟩
      rw [G.dist_eq_one_iff_adj.mpr hw']
      omega
    · have htri1 : G.dist u v ≤ 1 + G.dist u' v := by
        have := hconn.dist_triangle (u := u) (v := u') (w := v)
        rwa [G.dist_eq_one_iff_adj.mpr hadj] at this
      have htri2 : G.dist u' v ≤ 1 + G.dist u v := by
        have := hconn.dist_triangle (u := u') (v := u) (w := v)
        rwa [G.dist_eq_one_iff_adj.mpr hadj.symm] at this
      by_cases hgt : G.dist u' v = G.dist u v + 1
      · have hne : u ≠ v := fun h => by rw [h, G.dist_self] at hdwv; omega
        obtain ⟨w', hw', hdw'⟩ := exists_step_closer hconn hne
        refine ⟨w', hw', hdw', ?_⟩
        have h1 : G.dist u' w' ≤ 2 := by
          have := hconn.dist_triangle (u := u') (v := u) (w := w')
          rw [G.dist_eq_one_iff_adj.mpr hadj.symm, G.dist_eq_one_iff_adj.mpr hw'] at this
          exact this
        have h2 : G.dist u' v ≤ G.dist u' w' + G.dist w' v := hconn.dist_triangle
        omega
      · by_cases hlt : G.dist u' v + 1 = G.dist u v
        · refine ⟨u', hadj, hlt, ?_⟩
          rw [G.dist_self, zero_add]
        · have hdeq : G.dist u' v = G.dist u v := by omega
          have hne_u : u ≠ v := fun h => by rw [h, G.dist_self] at hdwv; omega
          have hne_u' : u' ≠ v := fun h => by rw [h, G.dist_self] at hdeq; omega
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
          obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u' v
          cases p with
          | nil =>
            simp only [Walk.length_nil] at hp
            omega
          | @cons _ p₁ _ hup₁ p' =>
            cases q with
            | nil =>
              simp only [Walk.length_nil] at hq
              omega
            | @cons _ q₁ _ hu'q₁ q' =>
              have hdp₁ : G.dist p₁ v + 1 = G.dist u v := by
                have h1 : G.dist p₁ v ≤ p'.length := G.dist_le p'
                have h2 : G.dist u v ≤ 1 + G.dist p₁ v := by
                  have := hconn.dist_triangle (u := u) (v := p₁) (w := v)
                  rwa [G.dist_eq_one_iff_adj.mpr hup₁] at this
                simp only [Walk.length_cons] at hp
                omega
              have hdq₁ : G.dist q₁ v + 1 = G.dist u v := by
                have h1 : G.dist q₁ v ≤ q'.length := G.dist_le q'
                have h2 : G.dist u' v ≤ 1 + G.dist q₁ v := by
                  have := hconn.dist_triangle (u := u') (v := q₁) (w := v)
                  rwa [G.dist_eq_one_iff_adj.mpr hu'q₁] at this
                simp only [Walk.length_cons] at hq
                omega
              by_cases hp₁u' : p₁ = u' ∨ G.Adj u' p₁
              · rcases hp₁u' with rfl | h_adj
                · omega
                · refine ⟨p₁, hup₁, hdp₁, ?_⟩
                  rw [G.dist_eq_one_iff_adj.mpr h_adj]
                  omega
              · push Not at hp₁u'
                have hp_tail : ∀ x ∈ p'.support.tail, 2 ≤ G.dist u x := by
                  intro x hx
                  have hx_le := dist_add_two_le_of_mem_tail_tail p' hp hx
                  have htri : G.dist u v ≤ G.dist u x + G.dist x v := hconn.dist_triangle
                  omega
                have hq₁_ne : q₁ ≠ u := fun h => by rw [h] at hdq₁; omega
                have hq'_tail : ∀ y ∈ q'.support.tail, 2 ≤ G.dist u y := by
                  intro y hy
                  have hy_le := dist_add_two_le_of_mem_tail_tail q' hq hy
                  have htri : G.dist u v ≤ G.dist u y + G.dist y v := hconn.dist_triangle
                  omega
                have huq₁ : G.Adj u q₁ := chordal_triangle_corner₂ hchord hup₁ hadj
                  (fun h => hp₁u'.1 h) (fun h => hp₁u'.2 h.symm) p' hu'q₁ q' (Or.inl rfl)
                  hp_tail hq₁_ne hq'_tail
                refine ⟨q₁, huq₁, hdq₁, ?_⟩
                rw [G.dist_eq_one_iff_adj.mpr hu'q₁]
                omega
  | succ k ih =>
    intro u w v u' hkw hgeod hdwv hu'
    have hD : G.dist u v = k + 1 + G.dist w v := by omega
    have hne_uw : u ≠ w := fun h => by rw [h, G.dist_self] at hkw; omega
    obtain ⟨x, hux, hdxw⟩ := exists_step_closer hconn hne_uw
    have hdxw' : G.dist x w = k := by omega
    have hdxv : G.dist x v + 1 = G.dist u v := by
      have h1 : G.dist x v ≤ G.dist x w + G.dist w v := hconn.dist_triangle
      have h2 : G.dist u v ≤ 1 + G.dist x v := by
        have := hconn.dist_triangle (u := u) (v := x) (w := v)
        rwa [G.dist_eq_one_iff_adj.mpr hux] at this
      omega
    have hx_geod : G.dist x w + G.dist w v = G.dist x v := by omega
    rcases hu' with rfl | hadj
    · have hne_wv : w ≠ v := fun h => by rw [h, G.dist_self] at hdwv; omega
      obtain ⟨w', hww', hdw'⟩ := exists_step_closer hconn hne_wv
      refine ⟨w', hww', hdw', ?_⟩
      have h1 : G.dist u' w' ≤ G.dist u' w + 1 := by
        have := hconn.dist_triangle (u := u') (v := w) (w := w')
        rwa [G.dist_eq_one_iff_adj.mpr hww'] at this
      have h2 : G.dist u' v ≤ G.dist u' w' + G.dist w' v := hconn.dist_triangle
      omega
    · have htri1 : G.dist u v ≤ 1 + G.dist u' v := by
        have := hconn.dist_triangle (u := u) (v := u') (w := v)
        rwa [G.dist_eq_one_iff_adj.mpr hadj] at this
      have htri2 : G.dist u' v ≤ 1 + G.dist u v := by
        have := hconn.dist_triangle (u := u') (v := u) (w := v)
        rwa [G.dist_eq_one_iff_adj.mpr hadj.symm] at this
      by_cases hgt : G.dist u' v = G.dist u v + 1
      · have hne_wv : w ≠ v := fun h => by rw [h, G.dist_self] at hdwv; omega
        obtain ⟨w', hww', hdw'⟩ := exists_step_closer hconn hne_wv
        refine ⟨w', hww', hdw', ?_⟩
        have h1 : G.dist u' w' ≤ k + 3 := by
          have := hconn.dist_triangle (u := u') (v := u) (w := w')
          have := hconn.dist_triangle (u := u) (v := w) (w := w')
          rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at *
          rw [G.dist_eq_one_iff_adj.mpr hww'] at *
          omega
        have h2 : G.dist u' v ≤ G.dist u' w' + G.dist w' v := hconn.dist_triangle
        omega
      · by_cases hlt : G.dist u' v + 1 = G.dist u v
        · have hu'_x : u' = x ∨ G.Adj x u' := by
            have := ball_convex_adj_of_common_neighbor hconn hchord (r := G.dist u v - 1)
              (w := v) (by omega) (by omega) (by omega) (by omega) hux hadj
            rcases this with h | h
            · exact Or.inl h.symm
            · exact Or.inr h
          exact ih hdxw' hx_geod hdwv hu'_x
        · have hdeq : G.dist u' v = G.dist u v := by omega
          by_cases hu'_x : u' = x ∨ G.Adj x u'
          · rcases hu'_x with rfl | hxu'
            · omega
            · have hne_wv : w ≠ v := fun h => by rw [h, G.dist_self] at hdwv; omega
              obtain ⟨w', hww', hdw'⟩ := exists_step_closer hconn hne_wv
              refine ⟨w', hww', hdw', ?_⟩
              have h1 : G.dist u' w' ≤ k + 2 := by
                have t1 := hconn.dist_triangle (u := u') (v := x) (w := w')
                have t2 := hconn.dist_triangle (u := x) (v := w) (w := w')
                rw [G.dist_eq_one_iff_adj.mpr hxu'.symm] at t1
                rw [G.dist_eq_one_iff_adj.mpr hww'] at t2
                omega
              have h2 : G.dist u' v ≤ G.dist u' w' + G.dist w' v := hconn.dist_triangle
              omega
          · push Not at hu'_x
            obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x v
            obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u' v
            cases q with
            | nil =>
              simp only [Walk.length_nil] at hq
              omega
            | @cons _ q₁ _ hu'q₁ q' =>
              have hdq₁ : G.dist q₁ v + 1 = G.dist u v := by
                have h1 : G.dist q₁ v ≤ q'.length := G.dist_le q'
                have h2 : G.dist u' v ≤ 1 + G.dist q₁ v := by
                  have := hconn.dist_triangle (u := u') (v := q₁) (w := v)
                  rwa [G.dist_eq_one_iff_adj.mpr hu'q₁] at this
                simp only [Walk.length_cons] at hq
                omega
              have hp_tail : ∀ y ∈ p.support.tail, 2 ≤ G.dist u y := by
                intro y hy
                have hy_le := dist_add_one_le_of_mem_tail p hp hy
                have htri : G.dist u v ≤ G.dist u y + G.dist y v := hconn.dist_triangle
                omega
              have hq₁_ne : q₁ ≠ u := fun h => by rw [h] at hdq₁; omega
              have hq'_tail : ∀ y ∈ q'.support.tail, 2 ≤ G.dist u y := by
                intro y hy
                have hy_le := dist_add_two_le_of_mem_tail_tail q' hq hy
                have htri : G.dist u v ≤ G.dist u y + G.dist y v := hconn.dist_triangle
                omega
              have huq₁ : G.Adj u q₁ := chordal_triangle_corner₂ hchord hux hadj
                (fun h => hu'_x.1 h.symm) hu'_x.2 p hu'q₁ q' (Or.inl rfl) hp_tail hq₁_ne hq'_tail
              have hq₁_x : q₁ = x ∨ G.Adj x q₁ := by
                have := ball_convex_adj_of_common_neighbor hconn hchord (r := G.dist u v - 1)
                  (w := v) (by omega) (by omega) (by omega) (by omega) hux huq₁
                rcases this with h | h
                · exact Or.inl h.symm
                · exact Or.inr h
              obtain ⟨w', hww', hdw', hq₁w'⟩ := ih hdxw' hx_geod hdwv hq₁_x
              refine ⟨w', hww', hdw', ?_⟩
              have h1 : G.dist u' w' ≤ 1 + G.dist q₁ w' := by
                have := hconn.dist_triangle (u := u') (v := q₁) (w := w')
                rwa [G.dist_eq_one_iff_adj.mpr hu'q₁] at this
              have h2 : G.dist u' v ≤ G.dist u' w' + G.dist w' v := hconn.dist_triangle
              omega

private lemma getElem_eq_of_idx {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i] = L[j] := by
  subst h; rfl

lemma mul_add_le_of_lt {a b a' b' M : ℕ} (hle : a' * M + b' ≤ a * M + b)
    (_hb' : b' < M) (hb : b < M) : a' < a ∨ (a' = a ∧ b' ≤ b) := by
  by_cases hlt : a' < a
  · exact Or.inl hlt
  · by_cases heq : a' = a
    · refine Or.inr ⟨heq, ?_⟩
      subst heq
      omega
    · have h1 : (a + 1) * M ≤ a' * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.succ_mul] at h1
      omega

private lemma no_zombie_dist_increase_pairs (hconn : G.Connected) (hchord : IsChordal G)
    {c s s' : V} {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hss' : G.Adj s s')
    {PL QL : List V} (hP_ind : IsInducedPath G PL) (hQ_ind : IsInducedPath G QL)
    (hPL_len : PL.length = k + d + 1) (hQL_len : QL.length = k + d)
    (hPL_0 : PL[0]'(by rw [hPL_len]; omega) = c)
    (hQL_0 : QL[0]'(by rw [hQL_len]; omega) = c)
    (hPL_end : PL[k + d]'(by rw [hPL_len]; omega) = s)
    (hQL_end : QL[k + d - 1]'(by rw [hQL_len]; omega) = s')
    (hPL_dist_c : ∀ (a : ℕ) (ha : a ≤ k + d), G.dist c (PL[a]'(by rw [hPL_len]; omega)) = a)
    (hQL_dist_c : ∀ (b : ℕ) (hb : b ≤ k + d - 1), G.dist c (QL[b]'(by rw [hQL_len]; omega)) = b)
    (h_no_eq : ∀ (a b : ℕ) (hak : k ≤ a) (ha : a ≤ k + d) (hb : b ≤ k + d - 1),
      PL[a]'(by rw [hPL_len]; omega) ≠ QL[b]'(by rw [hQL_len]; omega))
    (h_no_s' : ∀ (a : ℕ) (ha : a < k + d), ¬ G.Adj (PL[a]'(by rw [hPL_len]; omega)) s') :
    False := by
  classical
  have hPL_kd : k + d < PL.length := by rw [hPL_len]; omega
  let pairs : Finset (Fin (k + d) × Fin (k + d - 1)) :=
    Finset.univ.filter (fun p =>
      PL[p.1.val]'(by rw [hPL_len]; omega) = QL[p.2.val]'(by rw [hQL_len]; omega) ∨
      G.Adj (PL[p.1.val]'(by rw [hPL_len]; omega)) (QL[p.2.val]'(by rw [hQL_len]; omega)))
  have h00_mem : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ pairs := by
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    left
    rw [hPL_0, hQL_0]
  have hpairs_ne : pairs.Nonempty := ⟨_, h00_mem⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hmem_ab, hmax_ab⟩ :=
    Finset.exists_max_image pairs (fun p => p.1.val * (k + d) + p.2.val) hpairs_ne
  have hcond_ab := (Finset.mem_filter.mp hmem_ab).2
  dsimp only at hcond_ab hmax_ab
  have hmax_iff : ∀ a' b' (ha' : a' < k + d) (hb' : b' < k + d - 1),
      (PL[a']'(by rw [hPL_len]; omega) = QL[b']'(by rw [hQL_len]; omega) ∨
       G.Adj (PL[a']'(by rw [hPL_len]; omega)) (QL[b']'(by rw [hQL_len]; omega))) →
      a' < a ∨ (a' = a ∧ b' ≤ b) := by
    intro a' b' ha' hb' hcond'
    have hmem' : (⟨a', ha'⟩, ⟨b', hb'⟩) ∈ pairs := by simpa [pairs] using hcond'
    have hle := hmax_ab _ hmem'
    dsimp only at hle
    exact mul_add_le_of_lt hle (by omega) (by omega)
  by_cases heq_ab : PL[a]'(by rw [hPL_len]; omega) = QL[b]'(by rw [hQL_len]; omega)
  · have h_ab : a = b := by
      have hdc := hPL_dist_c a (by omega)
      rw [heq_ab, hQL_dist_c b (by omega)] at hdc
      exact hdc.symm
    have hak : a < k := by
      by_contra hge
      exact h_no_eq a b (by omega) (by omega) (by omega) heq_ab
    let A := PL.drop a
    let B := (QL.drop (a + 1)).reverse
    have hA : IsInducedPath G A := isInducedPath_drop hP_ind a
    have hB : IsInducedPath G B := isInducedPath_reverse (isInducedPath_drop hQ_ind (a + 1))
    have hAlen : A.length = k + d + 1 - a := by simp [A, hPL_len]
    have hBlen : B.length = k + d - (a + 1) := by simp [B, hQL_len]
    have hA_get (i : ℕ) (hi : i < A.length) :
        A[i] = PL[a + i]'(by rw [hPL_len]; omega) := List.getElem_drop
    have hB_get (j : ℕ) (hj : j < B.length) :
        B[j] = QL[k + d - 1 - j]'(by rw [hQL_len]; omega) := by
      simp only [B]
      rw [List.getElem_reverse, List.getElem_drop]
      congr 1
      rw [List.length_drop, hQL_len]
      omega
    have hdisj : A.Disjoint B := by
      intro q hqA hqB
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqA
      obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hqB
      rw [hA_get i hi, hB_get j hj] at hqj
      by_cases hi_end : a + i = k + d
      · have := hPL_dist_c (a + i) (by omega)
        rw [← hqj, hQL_dist_c (k + d - 1 - j) (by omega)] at this
        omega
      · by_cases hj0 : j = 0
        · have hidx : k + d - 1 - j = k + d - 1 := by omega
          have hqj' : PL[a + i]'(by rw [hPL_len]; omega) =
              QL[k + d - 1]'(by rw [hQL_len]; omega) :=
            hqj.symm.trans (getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega)
              (by rw [hQL_len]; omega) hidx)
          have := hPL_dist_c (a + i) (by omega)
          rw [hqj', hQL_dist_c (k + d - 1) (by omega)] at this
          have hge_k : k ≤ a + i := by omega
          exact h_no_eq (a + i) (k + d - 1) hge_k (by omega) (by omega) hqj'
        · have := hmax_iff (a + i) (k + d - 1 - j) (by omega) (by omega) (Or.inl hqj.symm)
          omega
    have hadj₁ : G.Adj (A[0]'(by omega)) (B[B.length - 1]'(by omega)) := by
      rw [hA_get 0 (by omega), hB_get (B.length - 1) (by omega)]
      have hL : PL[a + 0]'(by rw [hPL_len]; omega) = QL[a]'(by rw [hQL_len]; omega) :=
        (getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega) (by rw [hPL_len]; omega)
          (Nat.add_zero a)).trans
          (heq_ab.trans (getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega)
            (by rw [hQL_len]; omega) h_ab.symm))
      have hR : QL[k + d - 1 - (B.length - 1)]'(by rw [hQL_len]; omega) =
          QL[a + 1]'(by rw [hQL_len]; omega) :=
        getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega) (by rw [hQL_len]; omega) (by omega)
      rw [hL, hR]
      exact (hQ_ind.2 ⟨a, by rw [hQL_len]; omega⟩ ⟨a + 1, by rw [hQL_len]; omega⟩).mpr (Or.inl rfl)
    have hadj₂ : G.Adj (A[A.length - 1]'(by omega)) (B[0]'(by omega)) := by
      rw [hA_get (A.length - 1) (by omega), hB_get 0 (by omega)]
      rw [getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega) (by rw [hPL_len]; omega)
          (by omega : a + (A.length - 1) = k + d),
        getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega) (by rw [hQL_len]; omega)
          (by omega : k + d - 1 - 0 = k + d - 1),
        hPL_end, hQL_end]
      exact hss'
    have hcross : ∀ (i : Fin A.length) (j : Fin B.length),
        G.Adj A[i] B[j] →
          (i.val = 0 ∧ j.val = B.length - 1) ∨ (i.val = A.length - 1 ∧ j.val = 0) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
      simp only [Fin.getElem_fin] at hadj ⊢
      rw [hA_get i hi, hB_get j hj] at hadj
      by_cases hj0 : j = 0
      · by_cases hi_end : a + i = k + d
        · exact Or.inr ⟨by omega, hj0⟩
        · exfalso
          have hadj' : G.Adj (PL[a + i]'(by rw [hPL_len]; omega)) s' := by
            rw [getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega) (by rw [hQL_len]; omega)
                (by omega : k + d - 1 - j = k + d - 1), hQL_end] at hadj
            exact hadj
          exact h_no_s' (a + i) (by omega) hadj'
      · by_cases hi_end : a + i = k + d
        · exfalso
          have htri : G.dist c (PL[k + d]'(by rw [hPL_len]; omega)) ≤
              G.dist c (QL[k + d - 1 - j]'(by rw [hQL_len]; omega)) + 1 := by
            have := hconn.dist_triangle (u := c)
              (v := QL[k + d - 1 - j]'(by rw [hQL_len]; omega))
              (w := PL[k + d]'(by rw [hPL_len]; omega))
            have hadj' : G.Adj (QL[k + d - 1 - j]'(by rw [hQL_len]; omega))
                (PL[k + d]'(by rw [hPL_len]; omega)) := by
              have hpeq := getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega)
                (by rw [hPL_len]; omega) hi_end
              rw [← hpeq]
              exact hadj.symm
            rw [G.dist_eq_one_iff_adj.mpr hadj'] at this
            exact this
          rw [hPL_dist_c (k + d) le_rfl, hQL_dist_c (k + d - 1 - j) (by omega)] at htri
          omega
        · have hmax := hmax_iff (a + i) (k + d - 1 - j) (by omega) (by omega) (Or.inr hadj)
          exact Or.inl ⟨by omega, by omega⟩
    exact hchord (A ++ B) (by rw [List.length_append, hAlen, hBlen]; omega)
      (isInducedCycle_append hA hB (by omega) (by omega) (by omega) hdisj hadj₁ hadj₂ hcross)
  · have hadj_ab : G.Adj (PL[a]'(by rw [hPL_len]; omega)) (QL[b]'(by rw [hQL_len]; omega)) :=
      hcond_ab.resolve_left heq_ab
    let A := PL.drop a
    let B := (QL.drop b).reverse
    have hA : IsInducedPath G A := isInducedPath_drop hP_ind a
    have hB : IsInducedPath G B := isInducedPath_reverse (isInducedPath_drop hQ_ind b)
    have hAlen : A.length = k + d + 1 - a := by simp [A, hPL_len]
    have hBlen : B.length = k + d - b := by simp [B, hQL_len]
    have hA_get (i : ℕ) (hi : i < A.length) :
        A[i] = PL[a + i]'(by rw [hPL_len]; omega) := List.getElem_drop
    have hB_get (j : ℕ) (hj : j < B.length) :
        B[j] = QL[k + d - 1 - j]'(by rw [hQL_len]; omega) := by
      simp only [B]
      rw [List.getElem_reverse, List.getElem_drop]
      congr 1
      rw [List.length_drop, hQL_len]
      omega
    have hdisj : A.Disjoint B := by
      intro q hqA hqB
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqA
      obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hqB
      rw [hA_get i hi, hB_get j hj] at hqj
      by_cases hi_end : a + i = k + d
      · have := hPL_dist_c (a + i) (by omega)
        rw [← hqj, hQL_dist_c (k + d - 1 - j) (by omega)] at this
        omega
      · by_cases hj0 : j = 0
        · have hidx : k + d - 1 - j = k + d - 1 := by omega
          have hqj' : PL[a + i]'(by rw [hPL_len]; omega) =
              QL[k + d - 1]'(by rw [hQL_len]; omega) :=
            hqj.symm.trans (getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega)
              (by rw [hQL_len]; omega) hidx)
          have := hPL_dist_c (a + i) (by omega)
          rw [hqj', hQL_dist_c (k + d - 1) (by omega)] at this
          have hge_k : k ≤ a + i := by omega
          exact h_no_eq (a + i) (k + d - 1) hge_k (by omega) (by omega) hqj'
        · have hmax := hmax_iff (a + i) (k + d - 1 - j) (by omega) (by omega) (Or.inl hqj.symm)
          have ha_eq := getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega)
            (by rw [hPL_len]; omega) (by omega : a = a + i)
          have hb_eq := getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega)
            (by rw [hQL_len]; omega) (by omega : b = k + d - 1 - j)
          exact heq_ab (ha_eq.trans (hqj.symm.trans hb_eq.symm))
    have hadj₁ : G.Adj (A[0]'(by omega)) (B[B.length - 1]'(by omega)) := by
      rw [hA_get 0 (by omega), hB_get (B.length - 1) (by omega)]
      rw [getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega) (by rw [hPL_len]; omega)
          (Nat.add_zero a),
        getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega) (by rw [hQL_len]; omega)
          (by omega : k + d - 1 - (B.length - 1) = b)]
      exact hadj_ab
    have hadj₂ : G.Adj (A[A.length - 1]'(by omega)) (B[0]'(by omega)) := by
      rw [hA_get (A.length - 1) (by omega), hB_get 0 (by omega)]
      rw [getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega) (by rw [hPL_len]; omega)
          (by omega : a + (A.length - 1) = k + d),
        getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega) (by rw [hQL_len]; omega)
          (by omega : k + d - 1 - 0 = k + d - 1),
        hPL_end, hQL_end]
      exact hss'
    have hcross : ∀ (i : Fin A.length) (j : Fin B.length),
        G.Adj A[i] B[j] →
          (i.val = 0 ∧ j.val = B.length - 1) ∨ (i.val = A.length - 1 ∧ j.val = 0) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
      simp only [Fin.getElem_fin] at hadj ⊢
      rw [hA_get i hi, hB_get j hj] at hadj
      by_cases hj0 : j = 0
      · by_cases hi_end : a + i = k + d
        · exact Or.inr ⟨by omega, hj0⟩
        · exfalso
          have hadj' : G.Adj (PL[a + i]'(by rw [hPL_len]; omega)) s' := by
            rw [getElem_eq_of_idx (L := QL) (by rw [hQL_len]; omega) (by rw [hQL_len]; omega)
                (by omega : k + d - 1 - j = k + d - 1), hQL_end] at hadj
            exact hadj
          exact h_no_s' (a + i) (by omega) hadj'
      · by_cases hi_end : a + i = k + d
        · exfalso
          have htri : G.dist c (PL[k + d]'hPL_kd) ≤
              G.dist c (QL[k + d - 1 - j]'(by rw [hQL_len]; omega)) + 1 := by
            have := hconn.dist_triangle (u := c)
              (v := QL[k + d - 1 - j]'(by rw [hQL_len]; omega))
              (w := PL[k + d]'hPL_kd)
            have hadj' : G.Adj (QL[k + d - 1 - j]'(by rw [hQL_len]; omega))
                (PL[k + d]'hPL_kd) := by
              have hpeq := getElem_eq_of_idx (L := PL) (by rw [hPL_len]; omega) hPL_kd hi_end
              rw [← hpeq]
              exact hadj.symm
            rw [G.dist_eq_one_iff_adj.mpr hadj'] at this
            exact this
          rw [hPL_dist_c (k + d) le_rfl, hQL_dist_c (k + d - 1 - j) (by omega)] at htri
          omega
        · have hmax := hmax_iff (a + i) (k + d - 1 - j) (by omega) (by omega) (Or.inr hadj)
          exact Or.inl ⟨by omega, by omega⟩
    exact hchord (A ++ B) (by rw [List.length_append, hAlen, hBlen]; omega)
      (isInducedCycle_append hA hB (by omega) (by omega) (by omega) hdisj hadj₁ hadj₂ hcross)

/-- **Lemma 4 (No Zombie Distance Increase on Cop-Closer Survivor Moves):**
If `G` is connected and chordal, `d(c, z) + d(z, s) = d(c, s)` with `d(z, s) ≥ 1`, and
`s' ∈ N_G(s)` satisfies `d(c, s') = d(c, s) - 1`, then `d(z, s') ≤ d(z, s)`. -/
lemma no_zombie_dist_increase (hconn : G.Connected) (hchord : IsChordal G)
    {c z s s' : V} (hgeod : G.dist c z + G.dist z s = G.dist c s)
    (hdzs : 1 ≤ G.dist z s) (hss' : G.Adj s s') (hcs' : G.dist c s' + 1 = G.dist c s) :
    G.dist z s' ≤ G.dist z s := by
  classical
  set k := G.dist c z
  set d := G.dist z s
  by_cases hk0 : k = 0
  · have hcz : c = z := hconn.dist_eq_zero_iff.mp hk0
    rw [← hcz]
    omega
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hzs'_le : G.dist z s' ≤ d + 1 := by
    have := hconn.dist_triangle (u := z) (v := s) (w := s')
    rw [G.dist_eq_one_iff_adj.mpr hss'] at this
    exact this
  by_contra hnot
  have hzs' : G.dist z s' = d + 1 := by omega
  obtain ⟨P₁, hP₁⟩ := hconn.exists_walk_length_eq_dist c z
  obtain ⟨P₂, hP₂⟩ := hconn.exists_walk_length_eq_dist z s
  let P : G.Walk c s := P₁.append P₂
  have hP : P.length = G.dist c s := by
    rw [Walk.length_append, hP₁, hP₂, hgeod]
  have hP_len : P.length = k + d := by rw [hP, ← hgeod]
  obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist c s'
  have hQlen : Q.length = k + d - 1 := by omega
  obtain ⟨PL, hPL_eq⟩ : ∃ L : List V, L = P.support := ⟨_, rfl⟩
  obtain ⟨QL, hQL_eq⟩ : ∃ L : List V, L = Q.support := ⟨_, rfl⟩
  have hP_ind : IsInducedPath G PL := by rw [hPL_eq]; exact isInducedPath_of_dist P hP
  have hQ_ind : IsInducedPath G QL := by rw [hQL_eq]; exact isInducedPath_of_dist Q hQ
  have hPL_len : PL.length = k + d + 1 := by
    rw [hPL_eq, P.length_support, hP_len]
  have hQL_len : QL.length = k + d := by
    rw [hQL_eq, Q.length_support, hQlen]
    omega
  have hPL_get (a : ℕ) (ha : a ≤ k + d) : PL[a]'(by rw [hPL_len]; omega) = P.getVert a := by
    have hsup : ∀ (L : List V), L = P.support → ∀ (hlt : a < L.length), L[a]'hlt = P.getVert a := by
      rintro L rfl hlt
      exact (Walk.getVert_eq_support_getElem P (n := a) (h := by rw [hP_len]; exact ha)).symm
    exact hsup PL hPL_eq _
  have hQL_get (b : ℕ) (hb : b ≤ k + d - 1) : QL[b]'(by rw [hQL_len]; omega) = Q.getVert b := by
    have hsup : ∀ (L : List V), L = Q.support → ∀ (hlt : b < L.length), L[b]'hlt = Q.getVert b := by
      rintro L rfl hlt
      exact (Walk.getVert_eq_support_getElem Q (n := b) (h := by rw [hQlen]; exact hb)).symm
    exact hsup QL hQL_eq _
  have hPL_dist_c (a : ℕ) (ha : a ≤ k + d) :
      G.dist c (PL[a]'(by rw [hPL_len]; omega)) = a := by
    rw [hPL_get a ha]
    exact dist_getVert_eq_of_dist P hP (by rw [hP_len]; exact ha)
  have hPL_dist_z (a : ℕ) (hak : k ≤ a) (ha : a ≤ k + d) :
      G.dist z (PL[a]'(by rw [hPL_len]; omega)) = a - k := by
    rw [hPL_get a ha]
    have hget : P.getVert a = P₂.getVert (a - k) := by
      have hga := Walk.getVert_append P₁ P₂ a
      have ha1 : ¬ a < P₁.length := by omega
      change (P₁.append P₂).getVert a = P₂.getVert (a - k)
      rw [hga, if_neg ha1, hP₁]
    rw [hget]
    exact dist_getVert_eq_of_dist P₂ hP₂ (by omega)
  have hQL_dist_c (b : ℕ) (hb : b ≤ k + d - 1) :
      G.dist c (QL[b]'(by rw [hQL_len]; omega)) = b := by
    rw [hQL_get b hb]
    exact dist_getVert_eq_of_dist Q hQ (by rw [hQlen]; exact hb)
  have hQL_dist_s' (b : ℕ) (hb : b ≤ k + d - 1) :
      G.dist (QL[b]'(by rw [hQL_len]; omega)) s' = k + d - 1 - b := by
    rw [hQL_get b hb]
    have h := dist_getVert_right_eq_of_dist Q hQ (i := b) (by rw [hQlen]; exact hb)
    rw [hQlen] at h
    exact h
  have hPL_end : PL[k + d]'(by rw [hPL_len]; omega) = s := by
    rw [hPL_get (k + d) le_rfl]
    simpa [hP_len] using Walk.getVert_length P
  have hPL_z : PL[k]'(by rw [hPL_len]; omega) = z := by
    rw [hPL_get k (by omega)]
    have hget : P.getVert k = P₂.getVert 0 := by
      have hga := Walk.getVert_append P₁ P₂ k
      have ha1 : ¬ k < P₁.length := by omega
      change (P₁.append P₂).getVert k = P₂.getVert 0
      rw [hga, if_neg ha1, hP₁, Nat.sub_self]
    simp [hget]
  have hQL_end : QL[k + d - 1]'(by rw [hQL_len]; omega) = s' := by
    rw [hQL_get (k + d - 1) le_rfl]
    simpa [hQlen] using Walk.getVert_length Q
  have h_no_eq (a b : ℕ) (hak : k ≤ a) (ha : a ≤ k + d) (hb : b ≤ k + d - 1) :
      PL[a]'(by rw [hPL_len]; omega) ≠ QL[b]'(by rw [hQL_len]; omega) := by
    intro heq
    have hdc := hPL_dist_c a ha
    rw [heq, hQL_dist_c b hb] at hdc
    have htri : G.dist z s' ≤
        G.dist z (PL[a]'(by rw [hPL_len]; omega)) +
        G.dist (QL[b]'(by rw [hQL_len]; omega)) s' := by
      rw [← heq]
      exact hconn.dist_triangle
    rw [hPL_dist_z a hak ha, hQL_dist_s' b hb] at htri
    omega
  have h_edge (a b : ℕ) (hak : k ≤ a) (ha : a ≤ k + d) (hb : b ≤ k + d - 1)
      (hadj : G.Adj (PL[a]'(by rw [hPL_len]; omega)) (QL[b]'(by rw [hQL_len]; omega))) :
      b + 1 = a := by
    have h1 : G.dist c (PL[a]'(by rw [hPL_len]; omega)) ≤
        G.dist c (QL[b]'(by rw [hQL_len]; omega)) + 1 := by
      have := hconn.dist_triangle (u := c)
        (v := QL[b]'(by rw [hQL_len]; omega)) (w := PL[a]'(by rw [hPL_len]; omega))
      rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at this
      exact this
    rw [hPL_dist_c a ha, hQL_dist_c b hb] at h1
    have h2 : G.dist z s' ≤
        G.dist z (PL[a]'(by rw [hPL_len]; omega)) + 1 +
        G.dist (QL[b]'(by rw [hQL_len]; omega)) s' := by
      have t1 := hconn.dist_triangle (u := z) (v := PL[a]'(by rw [hPL_len]; omega)) (w := s')
      have t2 := hconn.dist_triangle (u := PL[a]'(by rw [hPL_len]; omega))
        (v := QL[b]'(by rw [hQL_len]; omega)) (w := s')
      rw [G.dist_eq_one_iff_adj.mpr hadj] at t2
      omega
    rw [hPL_dist_z a hak ha, hQL_dist_s' b hb] at h2
    omega
  have h_no_s' (a : ℕ) (ha : a < k + d) :
      ¬ G.Adj (PL[a]'(by rw [hPL_len]; omega)) s' := by
    intro hadj
    by_cases hak : k ≤ a
    · have hadj' : G.Adj (PL[a]'(by rw [hPL_len]; omega)) (QL[k + d - 1]'(by rw [hQL_len]; omega)) := by
        rw [hQL_end]; exact hadj
      have := h_edge a (k + d - 1) hak ha.le le_rfl hadj'
      omega
    · have h1 : G.dist c s' ≤ G.dist c (PL[a]'(by rw [hPL_len]; omega)) + 1 := by
        have := hconn.dist_triangle (u := c) (v := PL[a]'(by rw [hPL_len]; omega)) (w := s')
        rw [G.dist_eq_one_iff_adj.mpr hadj] at this
        exact this
      rw [hPL_dist_c a ha.le] at h1
      have hak1 : a = k - 1 := by omega
      have hd1 : d = 1 := by omega
      -- Induced 4-cycle: PL[k-1] - z - s - s' - PL[k-1]
      let A := (PL.drop (k - 1)).take 3
      have hA : IsInducedPath G A := isInducedPath_take (isInducedPath_drop hP_ind (k - 1)) 3
      have hAlen : A.length = 3 := by simp [A, hPL_len]; omega
      have hA0 : A[0]'(by omega) = PL[k - 1]'(by rw [hPL_len]; omega) := by
        simp [A]
      have hA1 : A[1]'(by omega) = z := by
        simp [A, ← hPL_z]
        congr 1; omega
      have hA2 : A[2]'(by omega) = s := by
        simp [A, ← hPL_end]
        congr 1; omega
      have hsing : IsInducedPath G [s'] := by
        refine ⟨by simp, ?_⟩
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        simp only [List.length_singleton] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; simp
      have hdisj : A.Disjoint [s'] := by
        intro q hqA hqs
        simp only [List.mem_singleton] at hqs
        obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hqA
        rw [hAlen] at hi
        rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [hA0] at hqi
          have hdq : G.dist c q = k - 1 := by
            rw [← hqi]
            exact hPL_dist_c (k - 1) (by omega)
          rw [hqs] at hdq
          omega
        · subst h1
          rw [hA1] at hqi
          have hz_eq : z = s' := hqi.trans hqs
          rw [hz_eq, G.dist_self] at hzs'
          omega
        · have hi2 : i = 2 := by omega
          subst hi2
          rw [hA2] at hqi
          have hs_eq : s = s' := hqi.trans hqs
          rw [hs_eq] at hss'
          exact G.loopless.irrefl _ hss'
      have hadj₁ : G.Adj (A[0]'(by omega)) ([s'][0]'(by simp)) := by
        rw [hA0]
        have : PL[k - 1]'(by rw [hPL_len]; omega) = PL[a]'(by rw [hPL_len]; omega) := by
          congr 1; omega
        rw [this]
        exact hadj
      have hadj₂ : G.Adj (A[A.length - 1]'(by omega)) ([s'][0]'(by simp)) := by
        have : A[A.length - 1]'(by omega) = A[2]'(by omega) := by congr 1; omega
        rw [this, hA2]
        exact hss'
      have hcross : ∀ (i : Fin A.length) (j : Fin ([s']).length),
          G.Adj A[i] ([s'])[j] →
            (i.val = 0 ∧ j.val = ([s']).length - 1) ∨ (i.val = A.length - 1 ∧ j.val = 0) := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩ h_adj
        simp only [Fin.getElem_fin, List.length_singleton, Nat.sub_self, List.getElem_singleton]
          at hi hj h_adj ⊢
        have hj0 : j = 0 := by omega
        by_cases hi0 : i = 0
        · exact Or.inl ⟨hi0, hj0⟩
        · by_cases hi2 : i = 2
          · exact Or.inr ⟨by omega, hj0⟩
          · have hi1 : i = 1 := by omega
            have hAi : A[i] = z := by
              have : A[i] = A[1] := by congr 1
              rw [this, hA1]
            rw [hAi] at h_adj
            have := G.dist_eq_one_iff_adj.mpr h_adj
            omega
      exact hchord (A ++ [s']) (by rw [List.length_append, List.length_singleton, hAlen])
        (isInducedCycle_append hA hsing (by omega) (by simp) (by simp [hAlen]) hdisj
          hadj₁ hadj₂ hcross)
  have hPL_0 : PL[0]'(by rw [hPL_len]; omega) = c := by
    rw [hPL_get 0 (by omega)]; exact Walk.getVert_zero P
  have hQL_0 : QL[0]'(by rw [hQL_len]; omega) = c := by
    rw [hQL_get 0 (by omega)]; exact Walk.getVert_zero Q
  exact no_zombie_dist_increase_pairs hconn hchord hk hdzs hss' hP_ind hQ_ind
    hPL_len hQL_len hPL_0 hQL_0 hPL_end hQL_end hPL_dist_c hQL_dist_c h_no_eq h_no_s'

/-- Consequence of Lemma 4: for every `s' ∈ N_G[s] \ N_G[z]`,
(1) `d(z, s') ≤ d(c, s')`, and (2) `d(c, z) + d(z, s') ≤ d(c, s') + 1`. -/
lemma no_zombie_dist_increase_conseq (hconn : G.Connected) (hchord : IsChordal G)
    {c z s s' : V} (hgeod : G.dist c z + G.dist z s = G.dist c s) (hdzs : 1 ≤ G.dist z s)
    (hs' : s' = s ∨ G.Adj s s') (hs'_nz : s' ≠ z ∧ ¬ G.Adj z s') :
    G.dist z s' ≤ G.dist c s' ∧ G.dist c z + G.dist z s' ≤ G.dist c s' + 1 := by
  rcases hs' with rfl | hss'
  · exact ⟨by omega, by omega⟩
  · have hzs'_ge : 2 ≤ G.dist z s' := hconn.one_lt_dist_of_ne_of_not_adj hs'_nz.1.symm
      (fun h => hs'_nz.2 h)
    have hzs'_le : G.dist z s' ≤ G.dist z s + 1 := by
      have := hconn.dist_triangle (u := z) (v := s) (w := s')
      rwa [G.dist_eq_one_iff_adj.mpr hss'] at this
    have hcs'_ge : G.dist c s ≤ G.dist c s' + 1 := by
      have := hconn.dist_triangle (u := c) (v := s') (w := s)
      rwa [G.dist_eq_one_iff_adj.mpr hss'.symm] at this
    by_cases hk0 : G.dist c z = 0
    · have hcz : c = z := hconn.dist_eq_zero_iff.mp hk0
      have hdz : G.dist z s' = G.dist c s' := by rw [hcz]
      omega
    · have hk : 1 ≤ G.dist c z := Nat.pos_of_ne_zero hk0
      by_cases hlt : G.dist c s' + 1 = G.dist c s
      · have hle := no_zombie_dist_increase hconn hchord hgeod hdzs hss' hlt
        omega
      · have hge : G.dist c s ≤ G.dist c s' := by omega
        omega

/-- **Lemma 5 (One-Step Restoration After Survivor Move):**
If `G` is connected and chordal, `d(c, z) + d(z, s) = d(c, s)` with `d(z, s) ≥ 1`,
`s' ∈ N_G[s] \ N_G[z]`, and `c' ∈ N_G[c]`, then there exists `z' ∈ N_G(z)` with
`d(z', s') = d(z, s') - 1` such that `d(c', z') + d(z', s') = d(c', s')`. -/
lemma one_step_restoration (hconn : G.Connected) (hchord : IsChordal G) :
    ∀ (k : ℕ), ∀ {c z s s' c' : V},
      G.dist c z = k →
      G.dist c z + G.dist z s = G.dist c s →
      1 ≤ G.dist z s →
      (s' = s ∨ G.Adj s s') →
      (s' ≠ z ∧ ¬ G.Adj z s') →
      (c' = c ∨ G.Adj c c') →
      ∃ z' : V, G.Adj z z' ∧ G.dist z' s' + 1 = G.dist z s' ∧
        G.dist c' z' + G.dist z' s' = G.dist c' s' := by
  intro k
  induction k with
  | zero =>
    intro c z s s' c' hk0 hgeod hdzs hs' hs'_nz hc'
    have hcz : c = z := hconn.dist_eq_zero_iff.mp hk0
    have hzs'_ge : 2 ≤ G.dist z s' :=
      hconn.one_lt_dist_of_ne_of_not_adj hs'_nz.1.symm hs'_nz.2
    have hce : G.dist c z + G.dist z s' = G.dist c s' := by rw [hcz, G.dist_self, zero_add]
    exact pursuer_geodesic_step hconn hchord 0 hk0 hce hzs'_ge hc'
  | succ k ih =>
    intro c z s s' c' hczk hgeod hdzs hs' hs'_nz hc'
    have hzs'_ge : 2 ≤ G.dist z s' :=
      hconn.one_lt_dist_of_ne_of_not_adj hs'_nz.1.symm hs'_nz.2
    obtain ⟨h_le1, h_le2⟩ := no_zombie_dist_increase_conseq hconn hchord hgeod hdzs hs' hs'_nz
    by_cases hex0 : s' = s ∨ G.dist c z + G.dist z s' = G.dist c s'
    · rcases hex0 with rfl | hce
      · exact pursuer_geodesic_step hconn hchord (k + 1) hczk hgeod hzs'_ge hc'
      · exact pursuer_geodesic_step hconn hchord (k + 1) hczk hce hzs'_ge hc'
    · push Not at hex0
      obtain ⟨hs'_ne, hex_ne⟩ := hex0
      have hss' : G.Adj s s' := hs'.resolve_left hs'_ne
      have htri_cs' : G.dist c s' ≤ G.dist c z + G.dist z s' := hconn.dist_triangle
      have hex1 : G.dist c z + G.dist z s' = G.dist c s' + 1 := by omega
      have hzs'_le : G.dist z s' ≤ G.dist z s + 1 := by
        have := hconn.dist_triangle (u := z) (v := s) (w := s')
        rwa [G.dist_eq_one_iff_adj.mpr hss'] at this
      have hcs'_ge : G.dist c s ≤ G.dist c s' + 1 := by
        have := hconn.dist_triangle (u := c) (v := s') (w := s)
        rwa [G.dist_eq_one_iff_adj.mpr hss'.symm] at this
      have hdzs'_ge_d : G.dist z s ≤ G.dist z s' := by omega
      -- Step x ∈ N(c) on shortest c-z path
      have hne_cz : c ≠ z := fun h => by rw [h, G.dist_self] at hczk; omega
      obtain ⟨x, hcx, hdxz⟩ := exists_step_closer hconn hne_cz
      have hdxz' : G.dist x z = k := by omega
      have hdxs : G.dist x s + 1 = G.dist c s := by
        have h1 : G.dist x s ≤ G.dist x z + G.dist z s := hconn.dist_triangle
        have h2 : G.dist c s ≤ 1 + G.dist x s := by
          have := hconn.dist_triangle (u := c) (v := x) (w := s)
          rwa [G.dist_eq_one_iff_adj.mpr hcx] at this
        omega
      have hx_geod : G.dist x z + G.dist z s = G.dist x s := by omega
      obtain ⟨hx_le1, hx_le2⟩ :=
        no_zombie_dist_increase_conseq hconn hchord hx_geod hdzs hs' hs'_nz
      -- Helper: if c' ∈ N[c] and d(c', s') = d(c, s') - 1, then c' ∈ N[x]
      have h_closer_nx : ∀ u : V, (u = c ∨ G.Adj c u) → G.dist u s' + 1 = G.dist c s' →
          (u = x ∨ G.Adj x u) := by
        intro u hu hus'
        have huc : u ≠ c := fun h => by rw [h] at hus'; omega
        have hcu : G.Adj c u := hu.resolve_left huc
        have hus_le : G.dist u s ≤ G.dist u s' + 1 := by
          have := hconn.dist_triangle (u := u) (v := s') (w := s)
          rwa [G.dist_eq_one_iff_adj.mpr hss'.symm] at this
        have hcs_le : G.dist c s ≤ 1 + G.dist u s := by
          have := hconn.dist_triangle (u := c) (v := u) (w := s)
          rwa [G.dist_eq_one_iff_adj.mpr hcu] at this
        by_cases hsub1 : G.dist z s' = G.dist z s
        · have h_ball := ball_convex_adj_of_common_neighbor hconn hchord (r := G.dist x s)
            (w := s) (by omega) le_rfl (by omega) (by omega) hcx hcu
          rcases h_ball with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        · have hzs'_eq : G.dist z s' = G.dist z s + 1 := by omega
          have hcs'_eq : G.dist c s' = G.dist c s := by omega
          by_cases hus_eq : G.dist u s = G.dist x s
          · have h_ball := ball_convex_adj_of_common_neighbor hconn hchord (r := G.dist x s)
              (w := s) (by omega) le_rfl (by omega) (by omega) hcx hcu
            rcases h_ball with h | h
            · exact Or.inl h.symm
            · exact Or.inr h
          · have hus_eq' : G.dist u s = G.dist c s := by omega
            have hux_ne : x ≠ u := fun h => by rw [← h] at hus_eq'; omega
            obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist x s
            obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist u s'
            have hP_tail : ∀ y ∈ P.support.tail, 2 ≤ G.dist c y := by
              intro y hy
              have hy_le := dist_add_one_le_of_mem_tail P hP hy
              have htri : G.dist c s ≤ G.dist c y + G.dist y s := hconn.dist_triangle
              omega
            have hQ_tail : ∀ y ∈ Q.support.tail, 2 ≤ G.dist c y := by
              intro y hy
              have hy_le := dist_add_one_le_of_mem_tail Q hQ hy
              have htri : G.dist c s' ≤ G.dist c y + G.dist y s' := hconn.dist_triangle
              omega
            exact Or.inr (chordal_triangle_corner₁ hchord hcx hcu hux_ne P Q (Or.inr hss')
              hP_tail hQ_tail)
      -- Now show d(x, s') ≤ d(c, s') in both Subcase 1 and Subcase 2
      have hxs'_le : G.dist x s' ≤ G.dist c s' := by
        by_cases hsub1 : G.dist z s' = G.dist z s
        · have hcs'_ge2 : 2 ≤ G.dist c s' := by omega
          obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist c s'
          cases Q with
          | nil => simp only [Walk.length_nil] at hQ; omega
          | @cons _ q₁ _ hcq₁ Q' =>
            have hdq₁ : G.dist q₁ s' + 1 = G.dist c s' := by
              have h1 : G.dist q₁ s' ≤ Q'.length := G.dist_le Q'
              have h2 : G.dist c s' ≤ 1 + G.dist q₁ s' := by
                have := hconn.dist_triangle (u := c) (v := q₁) (w := s')
                rwa [G.dist_eq_one_iff_adj.mpr hcq₁] at this
              simp only [Walk.length_cons] at hQ
              omega
            have hq₁_nx := h_closer_nx q₁ (Or.inr hcq₁) hdq₁
            rcases hq₁_nx with rfl | hxq₁
            · omega
            · have := hconn.dist_triangle (u := x) (v := q₁) (w := s')
              rw [G.dist_eq_one_iff_adj.mpr hxq₁] at this
              omega
        · have hzs'_eq : G.dist z s' = G.dist z s + 1 := by omega
          have := hconn.dist_triangle (u := x) (v := s) (w := s')
          rw [G.dist_eq_one_iff_adj.mpr hss'] at this
          omega
      -- Handle every c' ∈ N[c]
      by_cases hc'x : c' = x ∨ G.Adj x c'
      · exact ih hdxz' hx_geod hdzs hs' hs'_nz hc'x
      · have hc'_ne_c : c' ≠ c := fun h => by rw [h] at hc'x; exact hc'x (Or.inr hcx.symm)
        have hcc' : G.Adj c c' := hc'.resolve_left hc'_ne_c
        have hc's'_ge : G.dist c s' ≤ G.dist c' s' := by
          by_contra hlt
          have h1 : G.dist c s' ≤ 1 + G.dist c' s' := by
            have := hconn.dist_triangle (u := c) (v := c') (w := s')
            rwa [G.dist_eq_one_iff_adj.mpr hcc'] at this
          exact hc'x (h_closer_nx c' hc' (by omega))
        have hc's'_le : G.dist c' s' ≤ G.dist c s' + 1 := by
          have htri := hconn.dist_triangle (u := c') (v := c) (w := s')
          rw [G.dist_eq_one_iff_adj.mpr hcc'.symm] at htri
          omega
        by_cases hc's'_gt : G.dist c' s' = G.dist c s' + 1
        · obtain ⟨zStar, hzStar_adj, hzStar_d, hc_zStar⟩ :=
            ih hdxz' hx_geod hdzs hs' hs'_nz (Or.inr hcx.symm)
          refine ⟨zStar, hzStar_adj, hzStar_d, ?_⟩
          have h1 : G.dist c' zStar ≤ 1 + G.dist c zStar := by
            have := hconn.dist_triangle (u := c') (v := c) (w := zStar)
            rwa [G.dist_eq_one_iff_adj.mpr hcc'.symm] at this
          have h2 : G.dist c' s' ≤ G.dist c' zStar + G.dist zStar s' := hconn.dist_triangle
          omega
        · have hc's'_eq : G.dist c' s' = G.dist c s' := by omega
          have hxc'_ne : x ≠ c' := fun h => hc'x (Or.inl h.symm)
          have hxc'_nadj : ¬ G.Adj x c' := fun h => hc'x (Or.inr h)
          have hcs'_ge2 : 2 ≤ G.dist c' s' := by omega
          obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist x s
          obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist c' s'
          cases Q with
          | nil => simp only [Walk.length_nil] at hQ; omega
          | @cons _ q₁ _ hc'q₁ Q' =>
            have hdq₁ : G.dist q₁ s' + 1 = G.dist c s' := by
              have h1 : G.dist q₁ s' ≤ Q'.length := G.dist_le Q'
              have h2 : G.dist c' s' ≤ 1 + G.dist q₁ s' := by
                have := hconn.dist_triangle (u := c') (v := q₁) (w := s')
                rwa [G.dist_eq_one_iff_adj.mpr hc'q₁] at this
              simp only [Walk.length_cons] at hQ
              omega
            have hP_tail : ∀ y ∈ P.support.tail, 2 ≤ G.dist c y := by
              intro y hy
              have hy_le := dist_add_one_le_of_mem_tail P hP hy
              have htri : G.dist c s ≤ G.dist c y + G.dist y s := hconn.dist_triangle
              omega
            have hq₁_ne : q₁ ≠ c := fun h => by rw [h] at hdq₁; omega
            have hQ'_tail : ∀ y ∈ Q'.support.tail, 2 ≤ G.dist c y := by
              intro y hy
              have hy_le := dist_add_two_le_of_mem_tail_tail Q' hQ hy
              have htri : G.dist c' s' ≤ G.dist c y + G.dist y s' := by
                have := hconn.dist_triangle (u := c) (v := y) (w := s')
                omega
              omega
            have hcq₁ : G.Adj c q₁ :=
              chordal_triangle_corner₂ hchord hcx hcc' hxc'_ne hxc'_nadj P hc'q₁ Q'
                (Or.inr hss') hP_tail hq₁_ne hQ'_tail
            have hq₁_nx : q₁ = x ∨ G.Adj x q₁ := by
              by_cases hsub1 : G.dist z s' = G.dist z s
              · have := h_closer_nx q₁ (Or.inr hcq₁) hdq₁
                exact this
              · have hq₁_ne_x : x ≠ q₁ := fun h => by
                  rw [← h] at hc'q₁
                  exact hxc'_nadj hc'q₁.symm
                obtain ⟨Q'', hQ''⟩ := hconn.exists_walk_length_eq_dist q₁ s'
                have hQ''_tail : ∀ y ∈ Q''.support.tail, 2 ≤ G.dist c y := by
                  intro y hy
                  have hy_le := dist_add_one_le_of_mem_tail Q'' hQ'' hy
                  have htri : G.dist c s' ≤ G.dist c y + G.dist y s' := hconn.dist_triangle
                  omega
                exact Or.inr (chordal_triangle_corner₁ hchord hcx hcq₁ hq₁_ne_x P Q''
                  (Or.inr hss') hP_tail hQ''_tail)
            obtain ⟨z', hz'_adj, hz'_d, hq₁z'⟩ := ih hdxz' hx_geod hdzs hs' hs'_nz hq₁_nx
            refine ⟨z', hz'_adj, hz'_d, ?_⟩
            have h1 : G.dist c' z' ≤ 1 + G.dist q₁ z' := by
              have := hconn.dist_triangle (u := c') (v := q₁) (w := z')
              rwa [G.dist_eq_one_iff_adj.mpr hc'q₁] at this
            have h2 : G.dist c' s' ≤ G.dist c' z' + G.dist z' s' := hconn.dist_triangle
            omega

/-! ### Simulation Coupling and Proof of Theorem 1 -/

/-- Reconstruct the virtual cop's current vertex and history from the reverse-chronological
list of past survivor positions `[s_{t-1}, ..., s_0]`. -/
def simCopRev {V : Type*} {G : SimpleGraph V} (σ_cop : CopStrategy G) :
    List V → V × List (V × V)
  | [] => (σ_cop.init, [])
  | s :: prev =>
    let (c, h) := simCopRev σ_cop prev
    (σ_cop.move h c s, (c, s) :: h)

/-- Zombie strategy simulating an optimal cop strategy `σ_cop` via Lemmas 3 and 5. -/
noncomputable def coupledZombie {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (σ_cop : CopStrategy G) : ZombieStrategy G := by
  classical
  exact
    { init := σ_cop.init
      move := fun hist z s =>
        if hzs : z = s then z
        else
          let ch := simCopRev σ_cop (hist.map Prod.snd)
          let c' := σ_cop.move ch.2 ch.1 s
          if hex : ∃ z' : V, G.Adj z z' ∧ G.dist z' s + 1 = G.dist z s ∧
              G.dist c' z' + G.dist z' s = G.dist c' s then
            Classical.choose hex
          else
            Classical.choose (exists_step_closer hconn hzs)
      legal := fun hist z s => by
        dsimp only
        split_ifs with hzs hex
        · exact Or.inl ⟨hzs, rfl⟩
        · exact Or.inr ⟨hzs, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩
        · exact Or.inr ⟨hzs, Classical.choose_spec (exists_step_closer hconn hzs)⟩ }

/-- **Theorem 1 (`chordal_dmg_eq_zdmg`):**
For every finite simple connected chordal graph `G`, `dmg G = zdmg G`. -/
theorem chordal_dmg_eq_zdmg [Fintype V] [DecidableEq V]
    (hconn : G.Connected) (hchord : IsChordal G) :
    dmg G = zdmg G := by
  classical
  apply le_antisymm (dmg_le_zdmg hconn)
  obtain ⟨σ_cop, hσ_cop⟩ := exists_optimal_copStrategy hconn
  rw [← hσ_cop]
  let σ_z := coupledZombie hconn σ_cop
  refine zdmg_le_of_exists_strategy σ_z (worstDamage_le_of_forall σ_z.toCopStrategy fun τ => ?_)
  let τ_virt : EvaderStrategy G :=
    { init := fun _ => (play G σ_z.toCopStrategy τ 0).s
      move := fun h _ s _ =>
        let s' := (play G σ_z.toCopStrategy τ (h.length + 1)).s
        if LegalEvaderMove G s s' then s' else s
      legal := fun h _ s _ => by
        dsimp only
        split_ifs with hleg
        · exact hleg
        · exact Or.inl rfl }
  have hplay_step_legal : ∀ t : ℕ,
      LegalEvaderMove G (play G σ_z.toCopStrategy τ t).s
        (play G σ_z.toCopStrategy τ (t + 1)).s := by
    intro t
    change LegalEvaderMove G (play G σ_z.toCopStrategy τ t).s
      (playStep G σ_z.toCopStrategy τ (play G σ_z.toCopStrategy τ t)).s
    unfold playStep
    dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact τ.legal _ _ _ _
  -- Main simulation invariant for all rounds `t` while zombie has not captured
  have hinv : ∀ t : ℕ, (play G σ_z.toCopStrategy τ t).captured = false →
      (play G σ_cop τ_virt t).captured = false ∧
      (play G σ_cop τ_virt t).s = (play G σ_z.toCopStrategy τ t).s ∧
      (play G σ_cop τ_virt t).damaged = (play G σ_z.toCopStrategy τ t).damaged ∧
      (play G σ_cop τ_virt t).hist.length = t ∧
      simCopRev σ_cop ((play G σ_z.toCopStrategy τ t).hist.map Prod.snd) =
        ((play G σ_cop τ_virt t).p, (play G σ_cop τ_virt t).hist) ∧
      (G.dist (play G σ_z.toCopStrategy τ t).p (play G σ_z.toCopStrategy τ t).s ≤ 1 ∨
       (G.dist (play G σ_z.toCopStrategy τ t).p (play G σ_z.toCopStrategy τ t).s ≤
          G.dist (play G σ_cop τ_virt t).p (play G σ_cop τ_virt t).s ∧
        ((t = 0 ∧ (play G σ_cop τ_virt t).p = (play G σ_z.toCopStrategy τ t).p) ∨
         (1 ≤ t ∧ ∃ s_prev : V,
           ((play G σ_z.toCopStrategy τ t).s = s_prev ∨
            G.Adj s_prev (play G σ_z.toCopStrategy τ t).s) ∧
           ((play G σ_z.toCopStrategy τ t).s ≠ (play G σ_z.toCopStrategy τ t).p ∧
            ¬ G.Adj (play G σ_z.toCopStrategy τ t).p (play G σ_z.toCopStrategy τ t).s) ∧
           G.dist (play G σ_cop τ_virt t).p (play G σ_z.toCopStrategy τ t).p +
             G.dist (play G σ_z.toCopStrategy τ t).p s_prev =
               G.dist (play G σ_cop τ_virt t).p s_prev ∧
           1 ≤ G.dist (play G σ_z.toCopStrategy τ t).p s_prev)))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    | succ t ih =>
      intro hnc_succ
      have hnc_t : (play G σ_z.toCopStrategy τ t).captured = false :=
        play_captured_false_le σ_z.toCopStrategy τ (Nat.le_succ t) hnc_succ
      obtain ⟨hcap_c, hs_eq, hdam_eq, hlen_c, hsim, hdisj⟩ := ih hnc_t
      set st_z := play G σ_z.toCopStrategy τ t
      set st_c := play G σ_cop τ_virt t
      set z := st_z.p
      set c := st_c.p
      set s := st_z.s
      have hsc_eq : st_c.s = s := hs_eq
      set z' := σ_z.move st_z.hist z s
      have hz'_ne_s : z' ≠ s := by
        intro hz's
        have hcap' : (play G σ_z.toCopStrategy τ (t + 1)).captured = true := by
          change (playStep G σ_z.toCopStrategy τ st_z).captured = true
          unfold playStep
          rw [if_neg (by simp [hnc_t])]
          change (if z' = s then (⟨z', s, true, st_z.damaged, st_z.hist⟩ : PlayState V)
            else _).captured = true
          rw [if_pos hz's]
        rw [hcap'] at hnc_succ
        contradiction
      have hdzs : 2 ≤ G.dist z s := by
        by_contra hlt
        have hle1 : G.dist z s ≤ 1 := by omega
        have hstep := σ_z.legal st_z.hist z s
        change LegalZombieMove G z s z' at hstep
        rcases hstep with ⟨hzs, hz'⟩ | ⟨_, _, hdz'⟩
        · exact hz'_ne_s (hz'.trans hzs)
        · have hz'0 : G.dist z' s = 0 := by omega
          exact hz'_ne_s (hconn.dist_eq_zero_iff.mp hz'0)
      have hsecond := hdisj.resolve_left (by omega)
      obtain ⟨hdist_le, hcase⟩ := hsecond
      have hdcs : 2 ≤ G.dist c s := by rw [← hsc_eq]; omega
      set c' := σ_cop.move st_c.hist c st_c.s
      have hc's : c' ≠ s := by
        intro heq
        have hleg := σ_cop.legal st_c.hist c st_c.s
        change LegalCopMove G c c' at hleg
        rcases hleg with hcc | hadj
        · rw [heq] at hcc; rw [← hcc, G.dist_self] at hdcs; omega
        · rw [heq] at hadj; rw [G.dist_eq_one_iff_adj.mpr hadj] at hdcs; omega
      have hstep_z : play G σ_z.toCopStrategy τ (t + 1) =
          ⟨z', τ.move st_z.hist z s z', false, insert s st_z.damaged, (z, s) :: st_z.hist⟩ := by
        change playStep G σ_z.toCopStrategy τ st_z = _
        unfold playStep
        rw [if_neg (by simp [hnc_t])]
        dsimp only [ZombieStrategy.toCopStrategy]
        change (if z' = s then _ else _) = _
        rw [if_neg hz'_ne_s]
      have hstep_c : play G σ_cop τ_virt (t + 1) =
          ⟨c', τ_virt.move st_c.hist c st_c.s c', false, insert st_c.s st_c.damaged,
            (c, st_c.s) :: st_c.hist⟩ := by
        change playStep G σ_cop τ_virt st_c = _
        unfold playStep
        rw [if_neg (by simp [hcap_c])]
        change (if c' = st_c.s then _ else _) = _
        rw [if_neg (by rw [hsc_eq]; exact hc's)]
      set s' := τ.move st_z.hist z s z'
      have hs'_eq_succ : (play G σ_z.toCopStrategy τ (t + 1)).s = s' := by
        rw [hstep_z]
      have hvirt_s' : τ_virt.move st_c.hist c st_c.s c' = s' := by
        dsimp only [τ_virt]
        rw [hlen_c, hs'_eq_succ, hsc_eq]
        have hleg : LegalEvaderMove G s s' := by
          simpa [hs'_eq_succ] using hplay_step_legal t
        rw [if_pos hleg]
      have hzs_ne : z ≠ s := fun h => by rw [h, G.dist_self] at hdzs; omega
      have hc'z' : G.Adj z z' ∧ G.dist z' s + 1 = G.dist z s ∧
          G.dist c' z' + G.dist z' s = G.dist c' s := by
        have hch : simCopRev σ_cop (st_z.hist.map Prod.snd) = (c, st_c.hist) := hsim
        have hc'_eq : σ_cop.move (simCopRev σ_cop (st_z.hist.map Prod.snd)).2
            (simCopRev σ_cop (st_z.hist.map Prod.snd)).1 s = c' := by
          rw [hch, ← hsc_eq]
        have hc_leg : c' = c ∨ G.Adj c c' := σ_cop.legal st_c.hist c st_c.s
        have hex : ∃ w' : V, G.Adj z w' ∧ G.dist w' s + 1 = G.dist z s ∧
            G.dist c' w' + G.dist w' s = G.dist c' s := by
          rcases hcase with ⟨_, hcz⟩ | ⟨_, s_prev, hs_prev, hsnz, hgeod_p, hdzp⟩
          · have hgeod0 : G.dist c z + G.dist z s = G.dist c s := by
              rw [hcz, G.dist_self, zero_add]
            exact pursuer_geodesic_step hconn hchord 0 (by rw [hcz, G.dist_self]) hgeod0 hdzs hc_leg
          · exact one_step_restoration hconn hchord (G.dist c z) rfl hgeod_p hdzp
              hs_prev hsnz hc_leg
        have hz'_def : z' = Classical.choose hex := by
          change σ_z.move st_z.hist z s = _
          unfold σ_z coupledZombie
          dsimp only
          rw [dif_neg hzs_ne]
          have hex' : ∃ w' : V, G.Adj z w' ∧ G.dist w' s + 1 = G.dist z s ∧
              G.dist (σ_cop.move (simCopRev σ_cop (st_z.hist.map Prod.snd)).2
                (simCopRev σ_cop (st_z.hist.map Prod.snd)).1 s) w' + G.dist w' s =
              G.dist (σ_cop.move (simCopRev σ_cop (st_z.hist.map Prod.snd)).2
                (simCopRev σ_cop (st_z.hist.map Prod.snd)).1 s) s := by
            simpa only [hc'_eq] using hex
          rw [dif_pos hex']
          congr 1
          simp only [hc'_eq]
        rw [hz'_def]
        exact Classical.choose_spec hex
      rw [hstep_z, hstep_c, hvirt_s', hsc_eq]
      refine ⟨rfl, rfl, by rw [hdam_eq], by simp [hlen_c], ?_, ?_⟩
      · simp only [List.map_cons, simCopRev, hsim]
        rw [← hsc_eq]
      · by_cases hs'_nz' : s' ≠ z' ∧ ¬ G.Adj z' s'
        · right
          have hdz's : 1 ≤ G.dist z' s := by omega
          have hs'_ev : s' = s ∨ G.Adj s s' := τ.legal st_z.hist z s z'
          have hconseq := no_zombie_dist_increase_conseq hconn hchord hc'z'.2.2 hdz's hs'_ev hs'_nz'
          exact ⟨hconseq.1, Or.inr ⟨by omega, s, hs'_ev, hs'_nz', hc'z'.2.2, hdz's⟩⟩
        · left
          by_cases heq : s' = z'
          · rw [heq, G.dist_self]; omega
          · push Not at hs'_nz'
            exact (G.dist_eq_one_iff_adj.mpr (hs'_nz' heq)).le
  -- Bound totalDamaged σ_z τ by totalDamaged σ_cop τ_virt
  apply le_trans (totalDamaged_le_of_forall σ_z.toCopStrategy τ fun t => ?_)
    (totalDamaged_le_worstDamage σ_cop τ_virt)
  by_cases hnc : (play G σ_z.toCopStrategy τ t).captured = false
  · obtain ⟨_, _, hdam_eq, _⟩ := hinv t hnc
    rw [← hdam_eq]
    exact le_totalDamaged_of_exists σ_cop τ_virt ⟨t, le_rfl⟩
  · have hex_cap : ∃ u : ℕ, (play G σ_z.toCopStrategy τ u).captured = true :=
      ⟨t, Bool.eq_true_of_not_eq_false hnc⟩
    let t₀ := Nat.find hex_cap
    have ht₀_cap : (play G σ_z.toCopStrategy τ t₀).captured = true := Nat.find_spec hex_cap
    have ht₀_le : t₀ ≤ t := Nat.find_le (Bool.eq_true_of_not_eq_false hnc)
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra h0
      have ht₀0 : t₀ = 0 := by omega
      have : (play G σ_z.toCopStrategy τ 0).captured = false := rfl
      rw [← ht₀0, ht₀_cap] at this
      contradiction
    have hprev_nc : (play G σ_z.toCopStrategy τ (t₀ - 1)).captured = false := by
      by_contra hprev
      have : t₀ ≤ t₀ - 1 := Nat.find_min' hex_cap (Bool.eq_true_of_not_eq_false hprev)
      omega
    have hdam_t : (play G σ_z.toCopStrategy τ t).damaged =
        (play G σ_z.toCopStrategy τ (t₀ - 1)).damaged := by
      rw [play_captured_mono σ_z.toCopStrategy τ ht₀_cap t ht₀_le]
      have hsucc : play G σ_z.toCopStrategy τ t₀ =
          playStep G σ_z.toCopStrategy τ (play G σ_z.toCopStrategy τ (t₀ - 1)) := by
        rw [← Nat.sub_add_cancel ht₀_pos]
        rfl
      rw [hsucc]
      unfold playStep
      rw [if_neg (by simp [hprev_nc])]
      dsimp only
      split_ifs with hcap_step
      · rfl
      · exfalso
        have hcap_false : (play G σ_z.toCopStrategy τ t₀).captured = false := by
          rw [hsucc]
          unfold playStep
          rw [if_neg (by simp [hprev_nc]), if_neg hcap_step]
        rw [ht₀_cap] at hcap_false
        contradiction
    rw [hdam_t]
    obtain ⟨_, _, hdam_eq, _⟩ := hinv (t₀ - 1) hprev_nc
    rw [← hdam_eq]
    exact le_totalDamaged_of_exists σ_cop τ_virt ⟨t₀ - 1, le_rfl⟩

end Theorem1

/-! ## Section 5: Lemma 6 and Theorem 2 (`chordal_zdmg_le_gamma_c_sub_one`) -/

section Theorem2

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected dominating set `D`, if `c ∈ D` and `s ∉ N_G[c]`, then `s` has a neighbor in `D`. -/
lemma exists_cds_neighbor_of_not_closed_nbr {D : Finset V}
    (hD : IsConnectedDominatingSet G D) {c s : V} (hc : c ∈ D) (hs : s ≠ c ∧ ¬ G.Adj c s) :
    ∃ y : V, y ∈ D ∧ G.Adj y s := by
  by_cases hsD : s ∈ D
  · obtain ⟨p⟩ := hD.2.1 ⟨s, hsD⟩ ⟨c, hc⟩
    cases p with
    | nil => exact absurd rfl hs.1
    | @cons _ y _ hsy _ => exact ⟨y.1, y.2, hsy.symm⟩
  · obtain ⟨y, hy, hsy⟩ := (hD.2.2 s).resolve_left hsD
    exact ⟨y, hy, hsy.symm⟩

/-- **Lemma 6 (Chordal CDS Separation Lemma):**
If `D` is a CDS of a connected chordal graph `G`, `c ∈ D`, `s ∉ N_G[c]`, `y ∈ D ∩ N_G(s)`
minimizes `d_{G[D]}(c, y)`, `c'` is the first step of a shortest `c`–`y` path in `G[D]`,
and `s' ∈ N_G[s] \ N_G[c']`, then every vertex reachable from `s'` in `G - N_G[c']` lies
outside `N_G[c]`. -/
lemma chordal_cds_separation (hchord : IsChordal G) {D : Finset V}
    {c y s s' w : V} (hc : c ∈ D) (hy : y ∈ D)
    (hs : s ≠ c ∧ ¬ G.Adj c s) (hys : G.Adj y s)
    (hy_min : ∀ y' : V, (hy' : y' ∈ D) → G.Adj y' s →
      (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y, hy⟩ ≤
      (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y', hy'⟩)
    (P : (G.induce (D : Set V)).Walk ⟨c, hc⟩ ⟨y, hy⟩)
    (hP : P.length = (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y, hy⟩)
    (hP_pos : 1 ≤ P.length)
    (hs' : s' = s ∨ G.Adj s s')
    (hs'_nc' : s' ≠ (P.getVert 1).1 ∧ ¬ G.Adj (P.getVert 1).1 s')
    {hw_mem : w ∈ { z : V | z ≠ (P.getVert 1).1 ∧ ¬ G.Adj (P.getVert 1).1 z }}
    (hreach : (G.induce { z : V | z ≠ (P.getVert 1).1 ∧ ¬ G.Adj (P.getVert 1).1 z }).Reachable
      ⟨s', hs'_nc'⟩ ⟨w, hw_mem⟩) :
    w ≠ c ∧ ¬ G.Adj c w := by
  classical
  let H := G.induce (D : Set V)
  let c' : V := (P.getVert 1).1
  let S_comp : Set V := { z : V | z ≠ c' ∧ ¬ G.Adj c' z }
  have hcc' : G.Adj c c' := by
    have h := P.adj_getVert_succ (i := 0) (by omega)
    simpa [c'] using h
  have hc_not_S : c ∉ S_comp := fun h => h.2 hcc'.symm
  have hP_no_s : ∀ a : ℕ, a < P.length →
      (P.getVert a).1 ≠ s ∧ ¬ G.Adj (P.getVert a).1 s := by
    intro a ha
    have ha_dist : (G.induce (D : Set V)).dist ⟨c, hc⟩ (P.getVert a) = a :=
      dist_getVert_eq_of_dist P hP ha.le
    have hnadj : ¬ G.Adj (P.getVert a).1 s := by
      intro hadj
      have := hy_min (P.getVert a).1 (P.getVert a).2 hadj
      rw [← hP, ha_dist] at this
      omega
    refine ⟨?_, hnadj⟩
    intro heq
    by_cases ha0 : a = 0
    · have : (P.getVert a).1 = c := by subst ha0; simp
      exact hs.1 (heq.symm.trans this)
    · have hadj_prev : (G.induce (D : Set V)).Adj (P.getVert (a - 1)) (P.getVert a) := by
        have := P.adj_getVert_succ (i := a - 1) (by omega)
        rwa [show a - 1 + 1 = a by omega] at this
      have hadj_s : G.Adj (P.getVert (a - 1)).1 s := by
        rw [← heq]
        exact hadj_prev
      have hdist_prev : (G.induce (D : Set V)).dist ⟨c, hc⟩ (P.getVert (a - 1)) = a - 1 :=
        dist_getVert_eq_of_dist P hP (by omega)
      have := hy_min (P.getVert (a - 1)).1 (P.getVert (a - 1)).2 hadj_s
      rw [← hP, hdist_prev] at this
      omega
  by_contra h_contra
  have hw_ne_c : w ≠ c := fun h => hc_not_S (h ▸ hw_mem)
  have hcw : G.Adj c w := by
    by_cases hweq : w = c
    · exact absurd hweq hw_ne_c
    · push Not at h_contra
      exact h_contra hweq
  obtain ⟨Q, hQ⟩ := hreach.exists_walk_length_eq_dist
  -- Find first vertex on Q adjacent to c
  let cIdxs : Finset (Fin (Q.length + 1)) := Finset.univ.filter (fun i => G.Adj c (Q.getVert i.val).1)
  have hQend_mem : (⟨Q.length, Nat.lt_succ_self _⟩ : Fin (Q.length + 1)) ∈ cIdxs := by
    simp only [cIdxs, Finset.mem_filter, Finset.mem_univ, true_and, Walk.getVert_length]
    exact hcw
  have hcIdxs_ne : cIdxs.Nonempty := ⟨_, hQend_mem⟩
  let kqf := cIdxs.min' hcIdxs_ne
  let kq := kqf.val
  have hkq_mem : kqf ∈ cIdxs := Finset.min'_mem cIdxs hcIdxs_ne
  have hkq_le : kq ≤ Q.length := Nat.lt_succ_iff.mp kqf.isLt
  have hkq_adj : G.Adj c (Q.getVert kq).1 := (Finset.mem_filter.mp hkq_mem).2
  have hkq_min : ∀ i, i < kq → ¬ G.Adj c (Q.getVert i).1 := by
    intro i hik hadj
    have hi_mem : (⟨i, by omega⟩ : Fin (Q.length + 1)) ∈ cIdxs := by
      simpa [cIdxs] using hadj
    have := Finset.min'_le cIdxs ⟨i, by omega⟩ hi_mem
    change kq ≤ i at this
    omega
  let Qp := Q.take kq
  let qr := (Q.getVert kq).1
  have hqr_S : qr ∈ S_comp := (Q.getVert kq).2
  let Qp_map : G.Walk s' qr := Qp.map ⟨Subtype.val, fun h => h⟩
  let S_W : Set V := { z : V | z ∈ Qp_map.support ∨ z = s }
  have hs_W : s ∈ S_W := Or.inr rfl
  have hqr_W : qr ∈ S_W := Or.inl Qp_map.end_mem_support
  have hreach_W : (G.induce S_W).Reachable ⟨s, hs_W⟩ ⟨qr, hqr_W⟩ := by
    let wQp : (G.induce S_W).Walk ⟨s', Or.inl Qp_map.start_mem_support⟩ ⟨qr, hqr_W⟩ :=
      walkInduce Qp_map (fun z hz => Or.inl hz)
    rcases hs' with rfl | hss'
    · exact ⟨wQp⟩
    · exact ⟨Walk.cons (show (G.induce S_W).Adj ⟨s, hs_W⟩
        ⟨s', Or.inl Qp_map.start_mem_support⟩ from hss') wQp⟩
  obtain ⟨W, hW⟩ := hreach_W.exists_walk_length_eq_dist
  obtain ⟨WL, hWL_eq⟩ : ∃ L : List V, L = W.support.map Subtype.val := ⟨_, rfl⟩
  have hWL : IsInducedPath G WL := by rw [hWL_eq]; exact isInducedPath_of_induce_dist W hW
  have hWL_len : WL.length = W.length + 1 := by rw [hWL_eq, List.length_map, W.length_support]
  have hWL_0 : WL[0]'(by omega) = s := by
    have h0 : ∀ (L : List V), L = W.support.map Subtype.val → ∀ hlt : 0 < L.length, L[0]'hlt = s := by
      rintro L rfl _; simp
    exact h0 WL hWL_eq _
  have hWL_end : WL[WL.length - 1]'(by omega) = qr := by
    have hWend : W.support[W.length]'(by rw [W.length_support]; omega) = ⟨qr, hqr_W⟩ := by
      simp [← Walk.getVert_eq_support_getElem W (n := W.length) le_rfl]
    have hend : ∀ (L : List V), L = W.support.map Subtype.val →
        ∀ (hlt : W.length < L.length), L[W.length]'hlt = qr := by
      rintro L rfl _; simp [hWend]
    have hidx : WL.length - 1 = W.length := by omega
    exact (getElem_eq_of_idx (L := WL) (by omega) (by rw [hWL_len]; omega) hidx).trans
      (hend WL hWL_eq _)
  have hW_pos : 1 ≤ W.length := by
    by_contra h0
    have hW0 : W.length = 0 := by omega
    have hsqr : (⟨s, hs_W⟩ : S_W) = ⟨qr, hqr_W⟩ := Walk.eq_of_length_eq_zero hW0
    have heq : s = qr := congrArg Subtype.val hsqr
    exact hs.2 (heq.symm ▸ hkq_adj)
  have hWL_ge2 : 2 ≤ WL.length := by omega
  have hWL_tail_S : ∀ (i : ℕ), 1 ≤ i → (hi : i < WL.length) →
      WL[i]'hi ∈ Qp_map.support ∧ WL[i]'hi ∈ S_comp := by
    intro i hi1 hil
    have hne_s : WL[i]'hil ≠ WL[0]'(by omega) := by
      intro heq
      have := hWL.1.getElem_inj_iff.mp heq
      omega
    rw [hWL_0] at hne_s
    have hmemS : WL[i]'hil ∈ S_W := by
      have hsup : ∀ (L : List V), L = W.support.map Subtype.val →
          ∀ hlt : i < L.length, L[i]'hlt ∈ S_W := by
        rintro L rfl hlt
        rw [List.length_map, W.length_support] at hlt
        simp only [List.getElem_map]
        exact (W.support[i]'(by rw [W.length_support]; exact hlt)).2
      exact hsup WL hWL_eq hil
    have hmemQp : WL[i]'hil ∈ Qp_map.support := hmemS.resolve_right hne_s
    refine ⟨hmemQp, ?_⟩
    simp only [Qp_map, Walk.support_map, List.mem_map] at hmemQp
    rcases hmemQp with ⟨z, _, hzw⟩
    change z.1 = WL[i]'hil at hzw
    rw [← hzw]
    exact z.2
  have hc_not_WL : c ∉ WL := by
    intro hcWL
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hcWL
    by_cases hi0 : i = 0
    · subst hi0; rw [hWL_0] at hci; exact hs.1 hci
    · have hS := (hWL_tail_S i (by omega) hi).2
      rw [hci] at hS
      exact hc_not_S hS
  have hWL_no_c_adj : ∀ (i : ℕ), i < WL.length - 1 →
      ∀ (hi : i < WL.length), ¬ G.Adj c (WL[i]'hi) := by
    intro i hil hi hadj
    by_cases hi0 : i = 0
    · subst hi0; rw [hWL_0] at hadj; exact hs.2 hadj
    · have hQp := (hWL_tail_S i (by omega) hi).1
      simp only [Qp_map, Walk.support_map, List.mem_map] at hQp
      rcases hQp with ⟨z, hz, hzw⟩
      obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
      have hQp_len : Qp.length = kq := by simp [Qp, Walk.take_length, min_eq_left hkq_le]
      have hj_le : j ≤ Qp.length := by rw [Qp.length_support] at hj; omega
      have hjz' : Q.getVert j = z := by
        have := Walk.getVert_eq_support_getElem Qp (n := j) (h := hj_le)
        rw [Walk.take_getVert, min_eq_right (by rw [← hQp_len]; exact hj_le)] at this
        exact this.trans hjz
      have hne_qr : WL[i]'hi ≠ WL[WL.length - 1]'(by omega) := by
        intro heq
        have := hWL.1.getElem_inj_iff.mp heq
        omega
      rw [hWL_end] at hne_qr
      have hj_lt : j < kq := by
        by_contra hge
        have hjeq : j = kq := by omega
        subst hjeq
        change z.1 = WL[i]'hi at hzw
        exact hne_qr (hzw.symm.trans (congrArg Subtype.val hjz'.symm))
      apply hkq_min j hj_lt
      change z.1 = WL[i]'hi at hzw
      rw [hjz', hzw]
      exact hadj
  -- Now split on P.length = 1 vs 2 ≤ P.length
  obtain ⟨PL, hPL_eq⟩ : ∃ L : List V, L = P.support.map Subtype.val := ⟨_, rfl⟩
  have hPL : IsInducedPath G PL := by rw [hPL_eq]; exact isInducedPath_of_induce_dist P hP
  have hPL_len : PL.length = P.length + 1 := by rw [hPL_eq, List.length_map, P.length_support]
  have hPL_0 : PL[0]'(by omega) = c := by
    have h0 : ∀ (L : List V), L = P.support.map Subtype.val → ∀ hlt : 0 < L.length, L[0]'hlt = c := by
      rintro L rfl _; simp
    exact h0 PL hPL_eq _
  have hPL_1 : PL[1]'(by omega) = c' := by
    have h1 : ∀ (L : List V), L = P.support.map Subtype.val → ∀ hlt : 1 < L.length, L[1]'hlt = c' := by
      rintro L rfl _
      have := Walk.getVert_eq_support_getElem P (n := 1) hP_pos
      simp [c', ← this]
    exact h1 PL hPL_eq _
  have hPL_end : PL[PL.length - 1]'(by omega) = y := by
    have hPend : P.support[P.length]'(by rw [P.length_support]; omega) = ⟨y, hy⟩ := by
      simp [← Walk.getVert_eq_support_getElem P (n := P.length) le_rfl]
    have hend : ∀ (L : List V), L = P.support.map Subtype.val →
        ∀ hlt : P.length < L.length, L[P.length]'hlt = y := by
      rintro L rfl _; simp [hPend]
    have hidx : PL.length - 1 = P.length := by omega
    exact (getElem_eq_of_idx (L := PL) (by omega) (by rw [hPL_len]; omega) hidx).trans
      (hend PL hPL_eq _)
  by_cases hP1 : P.length = 1
  · -- Case l = 1: c' = y, cycle c' - WL - c - c'
    have hc'y : c' = y := by
      have hlen2 : PL.length = 2 := by omega
      have h1 : PL[1]'(by omega) = PL[PL.length - 1]'(by omega) :=
        getElem_eq_of_idx (by omega) (by omega) (by omega)
      rw [hPL_1, hPL_end] at h1
      exact h1
    have hc's : G.Adj c' s := hc'y ▸ hys
    have hc'_not_WL : c' ∉ WL := by
      intro hmem
      obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hmem
      by_cases hi0 : i = 0
      · subst hi0; rw [hWL_0] at hci; exact G.loopless.irrefl _ (hci ▸ hc's)
      · exact (hWL_tail_S i (by omega) hi).2.1 hci
    have hc'_adj_WL : ∀ j : Fin WL.length, G.Adj c' WL[j] ↔ j.val = 0 := by
      rintro ⟨j, hj⟩
      simp only [Fin.getElem_fin]
      constructor
      · intro hadj
        by_contra hj0
        exact (hWL_tail_S j (by omega) hj).2.2 hadj
      · intro hj0; subst hj0; rw [hWL_0]; exact hc's
    let A := c' :: WL
    have hA : IsInducedPath G A := isInducedPath_cons hWL hc'_not_WL hc'_adj_WL
    have hAlen : A.length = WL.length + 1 := rfl
    have hsing : IsInducedPath G [c] := by
      refine ⟨by simp, ?_⟩
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [List.length_singleton] at hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simp
    have hc_not_A : c ∉ A := by
      simp only [A, List.mem_cons]
      rintro (hc'c | hmem)
      · exact G.loopless.irrefl _ (hc'c ▸ hcc')
      · exact hc_not_WL hmem
    have hadj₁ : G.Adj (A[0]'(by omega)) ([c][0]'(by simp)) := by
      change G.Adj c' c
      exact hcc'.symm
    have hadj₂ : G.Adj (A[A.length - 1]'(by omega)) ([c][0]'(by simp)) := by
      have hlast : A[A.length - 1]'(by omega) = WL[WL.length - 1]'(by omega) := by
        have hidx : A.length - 1 = (WL.length - 1) + 1 := by omega
        exact (getElem_eq_of_idx (L := A) (by omega) (by rw [hAlen]; omega) hidx).trans rfl
      rw [hlast, hWL_end]
      exact hkq_adj.symm
    have hcross : ∀ (i : Fin A.length) (j : Fin ([c]).length),
        G.Adj A[i] ([c])[j] →
          (i.val = 0 ∧ j.val = ([c]).length - 1) ∨ (i.val = A.length - 1 ∧ j.val = 0) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
      simp only [Fin.getElem_fin, List.length_singleton, Nat.sub_self, List.getElem_singleton]
        at hi hj hadj ⊢
      have hj0 : j = 0 := by omega
      by_cases hi0 : i = 0
      · exact Or.inl ⟨hi0, hj0⟩
      · by_cases hiend : i = A.length - 1
        · exact Or.inr ⟨hiend, hj0⟩
        · exfalso
          have hAi : A[i] = WL[i - 1]'(by omega) := by
            simp only [A]
            cases i with
            | zero => contradiction
            | succ i' => rfl
          rw [hAi] at hadj
          exact hWL_no_c_adj (i - 1) (by omega) (by omega) hadj.symm
    exact hchord (A ++ [c]) (by rw [List.length_append, List.length_singleton, hAlen]; omega)
      (isInducedCycle_append hA hsing (by omega) (by simp) (by simp [hAlen]; omega)
        (by simp [hc_not_A]) hadj₁ hadj₂ hcross)
  · -- Case 2 ≤ P.length
    have hP2 : 2 ≤ P.length := by omega
    have hPL_ge3 : 3 ≤ PL.length := by omega
    have hPL_no_s : ∀ (a : ℕ) (ha : a < PL.length),
        PL[a]'ha ≠ s ∧ (a < PL.length - 1 → ¬ G.Adj (PL[a]'ha) s) := by
      intro a ha
      by_cases ha_end : a = PL.length - 1
      · refine ⟨?_, fun hlt => absurd ha_end (by omega)⟩
        rw [getElem_eq_of_idx (L := PL) ha (by omega) ha_end, hPL_end]
        exact hys.ne
      · have hap : a < P.length := by omega
        have hpa : PL[a]'ha = (P.getVert a).1 := by
          have hget : ∀ (L : List V), L = P.support.map Subtype.val →
              ∀ hlt : a < L.length, L[a]'hlt = (P.getVert a).1 := by
            rintro L rfl hlt
            simp only [List.getElem_map]
            exact congrArg Subtype.val (Walk.getVert_eq_support_getElem P (n := a) (h := hap.le)).symm
          exact hget PL hPL_eq ha
        rw [hpa]
        have hns := hP_no_s a hap
        exact ⟨hns.1, fun _ => hns.2⟩
    have hPL_not_adj_c' : ∀ (i : ℕ) (hi : i < WL.length),
        WL[i]'hi ≠ c' ∧ ¬ G.Adj c' (WL[i]'hi) := by
      intro i hi
      by_cases hi0 : i = 0
      · have hwi : WL[i]'hi = s :=
          (getElem_eq_of_idx (L := WL) hi (by omega) hi0).trans hWL_0
        rw [hwi]
        have h1 : PL[1]'(by omega) ≠ s ∧ ¬ G.Adj (PL[1]'(by omega)) s := by
          have := hPL_no_s 1 (by omega)
          exact ⟨this.1, this.2 (by omega)⟩
        rw [hPL_1] at h1
        exact ⟨h1.1.symm, h1.2⟩
      · exact (hWL_tail_S i (by omega) hi).2
    let contacts : Finset (Fin WL.length × Fin PL.length) :=
      Finset.univ.filter (fun p =>
        1 ≤ p.1.val ∧ 2 ≤ p.2.val ∧
        (WL[p.1.val]'(p.1.isLt) = PL[p.2.val]'(p.2.isLt) ∨
         G.Adj (WL[p.1.val]'(p.1.isLt)) (PL[p.2.val]'(p.2.isLt))))
    by_cases hcon_em : contacts = ∅
    · -- Disjoint paths PL and WL form induced cycle PL ++ WL of length ≥ 5
      have h_no_contact : ∀ (i : ℕ) (hi : i < WL.length) (a : ℕ) (ha : a < PL.length),
          1 ≤ i → 2 ≤ a →
          WL[i]'(hi) ≠ PL[a]'(ha) ∧ ¬ G.Adj (WL[i]'(hi)) (PL[a]'(ha)) := by
        intro i hi a ha hi1 ha2
        constructor <;> intro hbad
        · have hmem : (⟨i, hi⟩, ⟨a, ha⟩) ∈ contacts := by
            simpa [contacts] using ⟨hi1, ha2, Or.inl hbad⟩
          rw [hcon_em] at hmem
          exact Finset.notMem_empty _ hmem
        · have hmem : (⟨i, hi⟩, ⟨a, ha⟩) ∈ contacts := by
            simpa [contacts] using ⟨hi1, ha2, Or.inr hbad⟩
          rw [hcon_em] at hmem
          exact Finset.notMem_empty _ hmem
      have hdisj : PL.Disjoint WL := by
        intro z hzP hzW
        obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hzP
        obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hzW
        by_cases hi0 : i = 0
        · have hwi : WL[i]'hi = s :=
            (getElem_eq_of_idx (L := WL) hi (by omega) hi0).trans hWL_0
          rw [hwi] at hzi
          exact (hPL_no_s a ha).1 hzi.symm
        · by_cases ha0 : a = 0
          · have hpa : PL[a]'ha = c :=
              (getElem_eq_of_idx (L := PL) ha (by omega) ha0).trans hPL_0
            rw [hpa] at hzi
            exact hc_not_WL (hzi ▸ List.getElem_mem hi)
          · by_cases ha1 : a = 1
            · have hpa : PL[a]'ha = c' :=
                (getElem_eq_of_idx (L := PL) ha (by omega) ha1).trans hPL_1
              rw [hpa] at hzi
              exact (hPL_not_adj_c' i hi).1 hzi
            · exact (h_no_contact i hi a ha (by omega) (by omega)).1 hzi
      have hadj₁ : G.Adj (PL[0]'(by omega)) (WL[WL.length - 1]'(by omega)) := by
        rw [hPL_0, hWL_end]; exact hkq_adj
      have hadj₂ : G.Adj (PL[PL.length - 1]'(by omega)) (WL[0]'(by omega)) := by
        rw [hPL_end, hWL_0]; exact hys
      have hcross : ∀ (a : Fin PL.length) (i : Fin WL.length),
          G.Adj PL[a] WL[i] →
            (a.val = 0 ∧ i.val = WL.length - 1) ∨ (a.val = PL.length - 1 ∧ i.val = 0) := by
        rintro ⟨a, ha⟩ ⟨i, hi⟩ hadj
        simp only [Fin.getElem_fin] at hadj ⊢
        by_cases ha0 : a = 0
        · refine Or.inl ⟨ha0, ?_⟩
          by_contra hiend
          have : PL[a]'(ha) = c := by
            rw [getElem_eq_of_idx (L := PL) ha (by omega) ha0, hPL_0]
          rw [this] at hadj
          exact hWL_no_c_adj i (by omega) hi hadj
        · by_cases ha1 : a = 1
          · exfalso
            have : PL[a]'(ha) = c' := by
              rw [getElem_eq_of_idx (L := PL) ha (by omega) ha1, hPL_1]
            rw [this] at hadj
            exact (hPL_not_adj_c' i hi).2 hadj
          · by_cases hi0 : i = 0
            · refine Or.inr ⟨?_, hi0⟩
              by_contra haend
              have hwi : WL[i]'(hi) = s := by
                rw [getElem_eq_of_idx (L := WL) hi (by omega) hi0, hWL_0]
              rw [hwi] at hadj
              exact (hPL_no_s a ha).2 (by omega) hadj
            · exfalso
              exact (h_no_contact i hi a ha (by omega) (by omega)).2 hadj.symm
      exact hchord (PL ++ WL) (by rw [List.length_append]; omega)
        (isInducedCycle_append hPL hWL (by omega) (by omega) (by omega) hdisj hadj₁ hadj₂ hcross)
    · -- Contacts nonempty: maximize i, then minimize a
      have hcon_ne : contacts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hcon_em
      obtain ⟨⟨⟨i, hi⟩, ⟨a, ha⟩⟩, hmem_ia, hmax_ia⟩ :=
        Finset.exists_max_image contacts (fun p => p.1.val * PL.length + (PL.length - 1 - p.2.val))
          hcon_ne
      have hcond_ia := (Finset.mem_filter.mp hmem_ia).2
      dsimp only at hcond_ia hmax_ia
      obtain ⟨hi1, ha2, hia_rel⟩ := hcond_ia
      have ha_lt : a < PL.length := ha
      have hmax_iff : ∀ i' a' (hi' : i' < WL.length) (ha' : a' < PL.length),
          1 ≤ i' → 2 ≤ a' →
          (WL[i']'(hi') = PL[a']'(ha') ∨ G.Adj (WL[i']'(hi')) (PL[a']'(ha'))) →
          i' < i ∨ (i' = i ∧ a ≤ a') := by
        intro i' a' hi' ha' hi'1 ha'2 hrel'
        have hmem' : (⟨i', hi'⟩, ⟨a', ha'⟩) ∈ contacts := by
          simpa [contacts] using ⟨hi'1, ha'2, hrel'⟩
        have hle := hmax_ia _ hmem'
        dsimp only at hle
        have h1 := mul_add_le_of_lt hle (by omega) (by omega)
        omega
      by_cases heq_ia : WL[i]'(hi) = PL[a]'(ha)
      · -- Case w_i = c_a
        have hi_lt : i < WL.length - 1 := by
          by_contra hge
          have hiend : i = WL.length - 1 := by omega
          have h1 := getElem_eq_of_idx (L := WL) hi (by omega) hiend
          rw [hWL_end] at h1
          have hca : G.Adj c (PL[a]'(ha)) := by
            rw [← heq_ia, h1]; exact hkq_adj
          have hca_adj := (hPL.2 ⟨0, by omega⟩ ⟨a, ha⟩).mp (by simpa [Fin.getElem_fin, hPL_0] using hca)
          dsimp only at hca_adj
          omega
        let A := PL.take (a + 1)
        let B := WL.drop (i + 1)
        have hA : IsInducedPath G A := isInducedPath_take hPL (a + 1)
        have hB : IsInducedPath G B := isInducedPath_drop hWL (i + 1)
        have hAlen : A.length = a + 1 := by simp [A]; omega
        have hBlen : B.length = WL.length - (i + 1) := by simp [B]
        have hA_get (b : ℕ) (hb : b < A.length) : A[b] = PL[b]'(by omega) := List.getElem_take
        have hB_get (j : ℕ) (hj : j < B.length) : B[j] = WL[i + 1 + j]'(by omega) :=
          List.getElem_drop
        have hdisj : A.Disjoint B := by
          intro z hzA hzB
          obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hzA
          obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hzB
          rw [hA_get b hb, hB_get j hj] at hzj
          by_cases hb0 : b = 0
          · rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb0, hPL_0] at hzj
            exact hc_not_WL (hzj ▸ List.getElem_mem (by omega))
          · by_cases hb1 : b = 1
            · rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb1, hPL_1] at hzj
              exact (hPL_not_adj_c' (i + 1 + j) (by omega)).1 hzj
            · have := hmax_iff (i + 1 + j) b (by omega) (by omega) (by omega) (by omega)
                (Or.inl hzj)
              omega
        have hadj₁ : G.Adj (A[0]'(by omega)) (B[B.length - 1]'(by omega)) := by
          rw [hA_get 0 (by omega), hB_get (B.length - 1) (by omega)]
          have hidx : i + 1 + (B.length - 1) = WL.length - 1 := by omega
          rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) rfl, hPL_0,
            getElem_eq_of_idx (L := WL) (by omega) (by omega) hidx, hWL_end]
          exact hkq_adj
        have hadj₂ : G.Adj (A[A.length - 1]'(by omega)) (B[0]'(by omega)) := by
          rw [hA_get (A.length - 1) (by omega), hB_get 0 (by omega)]
          have hidxA : A.length - 1 = a := by omega
          have hidxB : i + 1 + 0 = i + 1 := Nat.add_zero _
          have hAend' : PL[A.length - 1]'(by omega) = WL[i]'(hi) := by
            rw [getElem_eq_of_idx (L := PL) (by omega) ha hidxA, ← heq_ia]
          rw [hAend', getElem_eq_of_idx (L := WL) (by omega) (by omega) hidxB]
          exact (hWL.2 ⟨i, hi⟩ ⟨i + 1, by omega⟩).mpr (Or.inl rfl)
        have hcross : ∀ (b : Fin A.length) (j : Fin B.length),
            G.Adj A[b] B[j] →
              (b.val = 0 ∧ j.val = B.length - 1) ∨ (b.val = A.length - 1 ∧ j.val = 0) := by
          rintro ⟨b, hb⟩ ⟨j, hj⟩ hadj
          simp only [Fin.getElem_fin] at hadj ⊢
          rw [hA_get b hb, hB_get j hj] at hadj
          by_cases hb0 : b = 0
          · refine Or.inl ⟨hb0, ?_⟩
            by_contra hjend
            have hPb : PL[b]'(by omega) = c := by
              rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb0, hPL_0]
            rw [hPb] at hadj
            exact hWL_no_c_adj (i + 1 + j) (by omega) (by omega) hadj
          · by_cases hb1 : b = 1
            · exfalso
              have hPb : PL[b]'(by omega) = c' := by
                rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb1, hPL_1]
              rw [hPb] at hadj
              exact (hPL_not_adj_c' (i + 1 + j) (by omega)).2 hadj
            · have := hmax_iff (i + 1 + j) b (by omega) (by omega) (by omega) (by omega)
                (Or.inr hadj.symm)
              omega
        exact hchord (A ++ B) (by rw [List.length_append, hAlen, hBlen]; omega)
          (isInducedCycle_append hA hB (by omega) (by omega) (by omega) hdisj hadj₁ hadj₂ hcross)
      · -- Case G.Adj w_i c_a
        have hadj_ia : G.Adj (WL[i]'(hi)) (PL[a]'(ha)) := hia_rel.resolve_left heq_ia
        let A := PL.take (a + 1)
        let B := WL.drop i
        have hA : IsInducedPath G A := isInducedPath_take hPL (a + 1)
        have hB : IsInducedPath G B := isInducedPath_drop hWL i
        have hAlen : A.length = a + 1 := by simp [A]; omega
        have hBlen : B.length = WL.length - i := by simp [B]
        have hA_get (b : ℕ) (hb : b < A.length) : A[b] = PL[b]'(by omega) := List.getElem_take
        have hB_get (j : ℕ) (hj : j < B.length) : B[j] = WL[i + j]'(by omega) :=
          List.getElem_drop
        have hdisj : A.Disjoint B := by
          intro z hzA hzB
          obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hzA
          obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hzB
          rw [hA_get b hb, hB_get j hj] at hzj
          by_cases hb0 : b = 0
          · rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb0, hPL_0] at hzj
            exact hc_not_WL (hzj ▸ List.getElem_mem (by omega))
          · by_cases hb1 : b = 1
            · rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb1, hPL_1] at hzj
              exact (hPL_not_adj_c' (i + j) (by omega)).1 hzj
            · have hmax := hmax_iff (i + j) b (by omega) (by omega) (by omega) (by omega)
                (Or.inl hzj)
              have hj0 : j = 0 := by omega
              have hba : b = a := by omega
              have h1 := getElem_eq_of_idx (L := WL) (i := i + j) (j := i) (by omega) hi (by omega)
              have h2 := getElem_eq_of_idx (L := PL) (i := b) (j := a) (by omega) ha hba
              exact heq_ia (h1.symm.trans (hzj.trans h2))
        have hadj₁ : G.Adj (A[0]'(by omega)) (B[B.length - 1]'(by omega)) := by
          rw [hA_get 0 (by omega), hB_get (B.length - 1) (by omega)]
          have hidx : i + (B.length - 1) = WL.length - 1 := by omega
          rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) rfl, hPL_0,
            getElem_eq_of_idx (L := WL) (by omega) (by omega) hidx, hWL_end]
          exact hkq_adj
        have hadj₂ : G.Adj (A[A.length - 1]'(by omega)) (B[0]'(by omega)) := by
          rw [hA_get (A.length - 1) (by omega), hB_get 0 (by omega)]
          have hidxA : A.length - 1 = a := by omega
          have hidxB : i + 0 = i := Nat.add_zero _
          rw [getElem_eq_of_idx (L := PL) (by omega) ha hidxA,
            getElem_eq_of_idx (L := WL) (by omega) hi hidxB]
          exact hadj_ia.symm
        have hcross : ∀ (b : Fin A.length) (j : Fin B.length),
            G.Adj A[b] B[j] →
              (b.val = 0 ∧ j.val = B.length - 1) ∨ (b.val = A.length - 1 ∧ j.val = 0) := by
          rintro ⟨b, hb⟩ ⟨j, hj⟩ hadj
          simp only [Fin.getElem_fin] at hadj ⊢
          rw [hA_get b hb, hB_get j hj] at hadj
          by_cases hb0 : b = 0
          · refine Or.inl ⟨hb0, ?_⟩
            by_contra hjend
            have hPb : PL[b]'(by omega) = c := by
              rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb0, hPL_0]
            rw [hPb] at hadj
            exact hWL_no_c_adj (i + j) (by omega) (by omega) hadj
          · by_cases hb1 : b = 1
            · exfalso
              have hPb : PL[b]'(by omega) = c' := by
                rw [getElem_eq_of_idx (L := PL) (by omega) (by omega) hb1, hPL_1]
              rw [hPb] at hadj
              exact (hPL_not_adj_c' (i + j) (by omega)).2 hadj
            · have hmax := hmax_iff (i + j) b (by omega) (by omega) (by omega) (by omega)
                (Or.inr hadj.symm)
              exact Or.inr ⟨by omega, by omega⟩
        exact hchord (A ++ B) (by rw [List.length_append, hAlen, hBlen]; omega)
          (isInducedCycle_append hA hB (by omega) (by omega) (by omega) hdisj hadj₁ hadj₂ hcross)

/-- Greedy cop strategy moving along a connected dominating set `D`. -/
noncomputable def cdsCopStrategy {D : Finset V} (hD : IsConnectedDominatingSet G D) :
    CopStrategy G := by
  classical
  exact
    { init := Classical.choose hD.1
      move := fun _ c s =>
        if hcs : c = s ∨ G.Adj c s then s
        else if hcD : c ∈ D then
          let ys := D.filter (fun y => G.Adj y s)
          if hys : ys.Nonempty then
            let y := Classical.choose (Finset.exists_min_image ys
              (fun y => if hy : y ∈ D then (G.induce (D : Set V)).dist ⟨c, hcD⟩ ⟨y, hy⟩ else 0) hys)
            if hyD : y ∈ D then
              if hyc : y = c then c
              else (Classical.choose (exists_step_closer hD.2.1 (u := ⟨c, hcD⟩) (v := ⟨y, hyD⟩)
                (fun h => hyc (congrArg Subtype.val h.symm)))).1
            else c
          else c
        else c
      legal := fun _ c s => by
        dsimp only
        split_ifs with hcs hcD hys hyD hyc
        · rcases hcs with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj
        · exact Or.inl rfl
        · exact Or.inr (Classical.choose_spec (exists_step_closer hD.2.1 (u := ⟨c, hcD⟩) (v := ⟨_, hyD⟩)
            (fun h => hyc (congrArg Subtype.val h.symm)))).1
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl }

private lemma cdsCopStrategy_move_of_adj {D : Finset V} (hD : IsConnectedDominatingSet G D)
    {hist : List (V × V)} {c s : V} (h : c = s ∨ G.Adj c s) :
    (cdsCopStrategy hD).move hist c s = s := by
  classical
  change (if hcs : c = s ∨ G.Adj c s then s else _) = s
  exact dif_pos h

private lemma cdsCopStrategy_step {D : Finset V} (hD : IsConnectedDominatingSet G D)
    {hist : List (V × V)} {c s : V} (hc : c ∈ D) (hs : s ≠ c ∧ ¬ G.Adj c s) :
    let c' := (cdsCopStrategy hD).move hist c s
    c' ∈ D ∧
    ∃ (y : V) (hy : y ∈ D) (P : (G.induce (D : Set V)).Walk ⟨c, hc⟩ ⟨y, hy⟩),
      G.Adj y s ∧
      (∀ y' : V, (hy' : y' ∈ D) → G.Adj y' s →
        (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y, hy⟩ ≤
        (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y', hy'⟩) ∧
      P.length = (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y, hy⟩ ∧
      1 ≤ P.length ∧ (P.getVert 1).1 = c' := by
  classical
  have hnot_cs : ¬ (c = s ∨ G.Adj c s) := fun h =>
    h.elim (fun heq => hs.1 heq.symm) hs.2
  let ys := D.filter (fun y => G.Adj y s)
  have hys : ys.Nonempty := by
    obtain ⟨y, hy, hys_adj⟩ := exists_cds_neighbor_of_not_closed_nbr hD hc hs
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hys_adj⟩⟩
  let f : V → ℕ := fun y =>
    if hy : y ∈ D then (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y, hy⟩ else 0
  let y := Classical.choose (Finset.exists_min_image ys f hys)
  have hy_spec := Classical.choose_spec (Finset.exists_min_image ys f hys)
  have hy_mem : y ∈ ys := hy_spec.1
  have hyD : y ∈ D := (Finset.mem_filter.mp hy_mem).1
  have hys_adj : G.Adj y s := (Finset.mem_filter.mp hy_mem).2
  have hy_min : ∀ y' : V, (hy' : y' ∈ D) → G.Adj y' s →
      (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y, hyD⟩ ≤
      (G.induce (D : Set V)).dist ⟨c, hc⟩ ⟨y', hy'⟩ := by
    intro y' hy' hy's
    have hmem' : y' ∈ ys := Finset.mem_filter.mpr ⟨hy', hy's⟩
    have hle : f y ≤ f y' := hy_spec.2 y' hmem'
    simpa [f, hyD, hy'] using hle
  have hyc : y ≠ c := fun heq => hs.2 (heq ▸ hys_adj)
  have hc'_eq : (cdsCopStrategy hD).move hist c s =
      (Classical.choose (exists_step_closer hD.2.1 (u := ⟨c, hc⟩) (v := ⟨y, hyD⟩)
        (fun h => hyc (congrArg Subtype.val h.symm)))).1 := by
    change (if hcs : c = s ∨ G.Adj c s then s
      else if hcD : c ∈ D then
        if hys' : ys.Nonempty then
          let y₀ := Classical.choose (Finset.exists_min_image ys _ hys')
          if hyD' : y₀ ∈ D then
            if hyc' : y₀ = c then c
            else (Classical.choose (exists_step_closer hD.2.1 (u := ⟨c, hcD⟩) (v := ⟨y₀, hyD'⟩)
              (fun h => hyc' (congrArg Subtype.val h.symm)))).1
          else c
        else c
      else c) = _
    rw [dif_neg hnot_cs, dif_pos hc, dif_pos hys, dif_pos hyD, dif_neg hyc]
  let u' := Classical.choose (exists_step_closer hD.2.1 (u := ⟨c, hc⟩) (v := ⟨y, hyD⟩)
    (fun h => hyc (congrArg Subtype.val h.symm)))
  have hu'_spec := Classical.choose_spec (exists_step_closer hD.2.1 (u := ⟨c, hc⟩) (v := ⟨y, hyD⟩)
    (fun h => hyc (congrArg Subtype.val h.symm)))
  refine ⟨hc'_eq ▸ u'.2, y, hyD, ?_⟩
  obtain ⟨P₂, hP₂⟩ := hD.2.1.exists_walk_length_eq_dist u' ⟨y, hyD⟩
  let P : (G.induce (D : Set V)).Walk ⟨c, hc⟩ ⟨y, hyD⟩ := Walk.cons hu'_spec.1 P₂
  refine ⟨P, hys_adj, hy_min, ?_, ?_, ?_⟩
  · rw [Walk.length_cons, hP₂]
    exact hu'_spec.2
  · simp [P]
  · simp [P, hc'_eq, u']

/-- For any connected dominating set `D`, `dmg G ≤ D.card - 1`. -/
lemma dmg_le_cds_card_sub_one [Fintype V] [DecidableEq V]
    (hchord : IsChordal G) {D : Finset V} (hD : IsConnectedDominatingSet G D) :
    dmg G ≤ D.card - 1 := by
  classical
  let σ := cdsCopStrategy hD
  refine dmg_le_of_exists_strategy σ (worstDamage_le_of_forall σ fun τ => ?_)
  let H := G.induce (D : Set V)
  have hinv : ∀ t : ℕ, (play G σ τ t).captured = false →
      (∀ i ≤ t, (play G σ τ i).p ∈ D) ∧
      (∀ i j, i < j → j ≤ t → (play G σ τ i).p ≠ (play G σ τ j).p) ∧
      (play G σ τ t).damaged.card ≤ t ∧
      (∀ (hs_nc : (play G σ τ t).s ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p (play G σ τ t).s),
        ∀ w : V, ∀ hw : w ∈ { z : V | z ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p z },
          (G.induce { z : V | z ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p z }).Reachable
            ⟨(play G σ τ t).s, hs_nc⟩ ⟨w, hw⟩ →
          ∀ i ≤ t, w ≠ (play G σ τ i).p ∧ ¬ G.Adj (play G σ τ i).p w) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0p : (play G σ τ 0).p ∈ D := Classical.choose_spec hD.1
      refine ⟨fun i hi => (Nat.le_zero.mp hi) ▸ h0p,
        fun i j hij hj0 => by omega, by simp [play], ?_⟩
      intro _ w hw _ i hi
      exact (Nat.le_zero.mp hi) ▸ hw
    | succ t ih =>
      intro hnc1
      have hnc : (play G σ τ t).captured = false :=
        play_captured_false_le σ τ (Nat.le_succ t) hnc1
      have hnc_f : ¬ (play G σ τ t).captured = true := by simp [hnc]
      obtain ⟨ih_D, ih_inj, ih_dmg, ih_reach⟩ := ih hnc
      have hstep : play G σ τ (t + 1) = playStep G σ τ (play G σ τ t) := rfl
      have hst_p1 : (play G σ τ (t + 1)).p =
          σ.move (play G σ τ t).hist (play G σ τ t).p (play G σ τ t).s := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only
        split_ifs <;> rfl
      have hne_cap : σ.move (play G σ τ t).hist (play G σ τ t).p (play G σ τ t).s ≠
          (play G σ τ t).s := by
        intro hcap
        rw [hstep] at hnc1; unfold playStep at hnc1
        rw [if_neg hnc_f] at hnc1; dsimp only at hnc1
        rw [if_pos hcap] at hnc1
        simp at hnc1
      have hst_s1 : (play G σ τ (t + 1)).s =
          τ.move (play G σ τ t).hist (play G σ τ t).p (play G σ τ t).s
            (play G σ τ (t + 1)).p := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only
        rw [if_neg hne_cap, ← hst_p1]
      have hst_dmg1 : (play G σ τ (t + 1)).damaged =
          insert (play G σ τ t).s (play G σ τ t).damaged := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only
        rw [if_neg hne_cap]
      have hcD : (play G σ τ t).p ∈ D := ih_D t le_rfl
      have hs_nc : (play G σ τ t).s ≠ (play G σ τ t).p ∧
          ¬ G.Adj (play G σ τ t).p (play G σ τ t).s := by
        by_contra hcs
        have hcs' : (play G σ τ t).p = (play G σ τ t).s ∨
            G.Adj (play G σ τ t).p (play G σ τ t).s := by
          by_cases h1 : (play G σ τ t).p = (play G σ τ t).s
          · exact Or.inl h1
          · exact Or.inr (by_contra fun hn => hcs ⟨Ne.symm h1, hn⟩)
        have hm : σ.move (play G σ τ t).hist (play G σ τ t).p (play G σ τ t).s =
            (play G σ τ t).s :=
          cdsCopStrategy_move_of_adj hD hcs'
        exact hne_cap hm
      obtain ⟨hc'D, y, hyD, P, hys, hy_min, hP, hP_pos, hP1⟩ :=
        cdsCopStrategy_step hD hcD hs_nc
      rw [← hst_p1] at hc'D hP1
      have hs_not_Npi : ∀ i ≤ t,
          (play G σ τ t).s ≠ (play G σ τ i).p ∧
          ¬ G.Adj (play G σ τ i).p (play G σ τ t).s :=
        fun i hi => ih_reach hs_nc (play G σ τ t).s hs_nc (Reachable.refl _) i hi
      have hp_dist : ∀ i ≤ t, (play G σ τ i).p ≠ (play G σ τ (t + 1)).p := by
        intro i hi heq
        by_cases hit : i = t
        · subst hit
          have hadj : G.Adj (play G σ τ i).p (P.getVert 1).1 := by
            simpa using P.adj_getVert_succ (i := 0) (by omega)
          rw [hP1, ← heq] at hadj
          exact G.loopless.irrefl _ hadj
        · have hy_ne_pi : y ≠ (play G σ τ i).p := by
            intro hyeq
            exact (hs_not_Npi i hi).2 (hyeq ▸ hys)
          by_cases hyK : y ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p y
          · have hP_ge2 : 2 ≤ P.length := by
              by_contra h1
              have hlen1 : P.length = 1 := by omega
              have h1e : P.getVert 1 = P.getVert P.length := by rw [hlen1]
              have hyc' : y = (play G σ τ (t + 1)).p := by
                have := congrArg Subtype.val h1e
                simp only [Walk.getVert_length] at this
                rw [hP1] at this
                exact this.symm
              exact hy_ne_pi (hyc'.trans heq.symm)
            let K_t : Set V := { z : V | z ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p z }
            have hy_reach : (G.induce K_t).Reachable ⟨(play G σ τ t).s, hs_nc⟩ ⟨y, hyK⟩ :=
              ⟨Walk.cons (show (G.induce K_t).Adj ⟨(play G σ τ t).s, hs_nc⟩ ⟨y, hyK⟩ from hys.symm)
                .nil⟩
            have hy_not_Npi : ∀ m ≤ t, y ≠ (play G σ τ m).p ∧ ¬ G.Adj (play G σ τ m).p y :=
              ih_reach hs_nc y hyK hy_reach
            let badIdxs : Finset (Fin (P.length + 1)) :=
              Finset.univ.filter (fun j => 2 ≤ j.val ∧
                ∃ hjK : (P.getVert j.val).1 ∈ K_t,
                  (G.induce K_t).Reachable ⟨(play G σ τ t).s, hs_nc⟩ ⟨(P.getVert j.val).1, hjK⟩)
            have hPend_mem : (⟨P.length, Nat.lt_succ_self _⟩ : Fin (P.length + 1)) ∈ badIdxs := by
              simp only [badIdxs, Finset.mem_filter, Finset.mem_univ, true_and, Walk.getVert_length]
              exact ⟨hP_ge2, hyK, hy_reach⟩
            have hbad_ne : badIdxs.Nonempty := ⟨_, hPend_mem⟩
            let jf := badIdxs.min' hbad_ne
            have hjf_mem : jf ∈ badIdxs := Finset.min'_mem badIdxs hbad_ne
            obtain ⟨hj_ge2, hjK, hj_reach⟩ := (Finset.mem_filter.mp hjf_mem).2
            have hj_ne2 : jf.val ≠ 2 := by
              intro hj2
              have hadj2 : G.Adj (play G σ τ i).p (P.getVert jf.val).1 := by
                have h12 : G.Adj (P.getVert 1).1 (P.getVert 2).1 :=
                  P.adj_getVert_succ (i := 1) (by omega)
                rw [← hj2, hP1, ← heq] at h12
                exact h12
              exact (ih_reach hs_nc (P.getVert jf.val).1 hjK hj_reach i hi).2 hadj2
            have hj_ge3 : 3 ≤ jf.val := by omega
            have hj_le : jf.val ≤ P.length := Nat.lt_succ_iff.mp jf.isLt
            have hu_adj_j : G.Adj (P.getVert (jf.val - 1)).1 (P.getVert jf.val).1 := by
              have h := P.adj_getVert_succ (i := jf.val - 1) (by omega)
              rwa [show jf.val - 1 + 1 = jf.val by omega] at h
            have hu_not_K : (P.getVert (jf.val - 1)).1 ∉ K_t := by
              intro huK
              have hu_reach : (G.induce K_t).Reachable ⟨(play G σ τ t).s, hs_nc⟩
                  ⟨(P.getVert (jf.val - 1)).1, huK⟩ :=
                hj_reach.trans ⟨Walk.cons (show (G.induce K_t).Adj ⟨(P.getVert jf.val).1, hjK⟩
                  ⟨(P.getVert (jf.val - 1)).1, huK⟩ from hu_adj_j.symm) .nil⟩
              have hmem_u : (⟨jf.val - 1, by omega⟩ : Fin (P.length + 1)) ∈ badIdxs := by
                simp only [badIdxs, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by omega, huK, hu_reach⟩
              have hle := Finset.min'_le badIdxs ⟨jf.val - 1, by omega⟩ hmem_u
              change jf.val ≤ jf.val - 1 at hle
              omega
            have hu_ne_c : P.getVert (jf.val - 1) ≠ ⟨(play G σ τ t).p, hcD⟩ := by
              intro hueq
              have hpath : P.IsPath := P.isPath_of_length_eq_dist hP
              have h1 : jf.val - 1 ∈ {k | k ≤ P.length} := show jf.val - 1 ≤ P.length by omega
              have h2 : (0 : ℕ) ∈ {k | k ≤ P.length} := show (0 : ℕ) ≤ P.length by omega
              have hinj := hpath.getVert_injOn h1 h2
              have h0 : P.getVert 0 = ⟨(play G σ τ t).p, hcD⟩ := Walk.getVert_zero P
              have := hinj (hueq.trans h0.symm)
              omega
            have hu_adj_c : H.Adj ⟨(play G σ τ t).p, hcD⟩ (P.getVert (jf.val - 1)) := by
              have hnot_and : ¬ ((P.getVert (jf.val - 1)).1 ≠ (play G σ τ t).p ∧
                  ¬ G.Adj (play G σ τ t).p (P.getVert (jf.val - 1)).1) := hu_not_K
              by_contra hnadj
              exact hnot_and ⟨fun h => hu_ne_c (Subtype.ext h), hnadj⟩
            have hdist_le1 : H.dist ⟨(play G σ τ t).p, hcD⟩ (P.getVert (jf.val - 1)) ≤ 1 := by
              simpa using SimpleGraph.dist_le (Walk.cons hu_adj_c .nil)
            have hdist_eq : H.dist ⟨(play G σ τ t).p, hcD⟩ (P.getVert (jf.val - 1)) = jf.val - 1 :=
              dist_getVert_eq_of_dist P hP (by omega)
            omega
          · have hy_ne_c : y ≠ (play G σ τ t).p := fun h => hs_nc.2 (h ▸ hys)
            have hcy : (G.induce (D : Set V)).Adj ⟨(play G σ τ t).p, hcD⟩ ⟨y, hyD⟩ := by
              by_contra hnadj
              exact hyK ⟨hy_ne_c, hnadj⟩
            have hdist_le1 : (G.induce (D : Set V)).dist ⟨(play G σ τ t).p, hcD⟩ ⟨y, hyD⟩ ≤ 1 := by
              simpa using SimpleGraph.dist_le (Walk.cons hcy .nil)
            have hP_len1 : P.length = 1 := by omega
            have h1e : P.getVert 1 = P.getVert P.length := by rw [hP_len1]
            have hyc' : y = (play G σ τ (t + 1)).p := by
              have := congrArg Subtype.val h1e
              simp only [Walk.getVert_length] at this
              rw [hP1] at this
              exact this.symm
            exact hy_ne_pi (hyc'.trans heq.symm)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hi1 : i = t + 1
        · subst hi1; exact hc'D
        · exact ih_D i (by omega)
      · intro i j hij hj1
        by_cases hj_t : j = t + 1
        · subst hj_t; exact hp_dist i (by omega)
        · exact ih_inj i j hij (by omega)
      · rw [hst_dmg1]
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih_dmg)
      · intro hs'_nc' w hw hreach' i hi
        have hs' : (play G σ τ (t + 1)).s = (play G σ τ t).s ∨
            G.Adj (play G σ τ t).s (play G σ τ (t + 1)).s := by
          rw [hst_s1]; exact τ.legal _ _ _ _
        have hP1' : (P.getVert 1).1 = (play G σ τ (t + 1)).p := hP1
        let S_c' : Set V := { z : V | z ≠ (P.getVert 1).1 ∧ ¬ G.Adj (P.getVert 1).1 z }
        have hs'_nc1 : (play G σ τ (t + 1)).s ∈ S_c' := by
          simp [S_c', hP1', hs'_nc']
        have hreach_Sc' : ∀ u (hu_mem : u ∈ { z : V | z ≠ (play G σ τ (t + 1)).p ∧
              ¬ G.Adj (play G σ τ (t + 1)).p z }),
            (G.induce { z : V | z ≠ (play G σ τ (t + 1)).p ∧
              ¬ G.Adj (play G σ τ (t + 1)).p z }).Reachable
              ⟨(play G σ τ (t + 1)).s, hs'_nc'⟩ ⟨u, hu_mem⟩ →
            u ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p u := by
          intro u hu_mem hru
          obtain ⟨Qu⟩ := hru
          have hu1 : u ∈ S_c' := by simpa [S_c', hP1'] using hu_mem
          have hQu_in : ∀ z ∈ (Qu.map ⟨Subtype.val, fun h => h⟩).support, z ∈ S_c' := by
            intro z hz
            simp only [Walk.support_map, List.mem_map] at hz
            rcases hz with ⟨zv, _, rfl⟩
            simp [S_c', hP1', zv.2]
          have hru1 : (G.induce S_c').Reachable ⟨(play G σ τ (t + 1)).s, hs'_nc1⟩ ⟨u, hu1⟩ :=
            ⟨walkInduce (Qu.map ⟨Subtype.val, fun h => h⟩) hQu_in⟩
          exact chordal_cds_separation hchord hcD hyD hs_nc hys hy_min P hP hP_pos hs'
            hs'_nc1 hru1
        have hw_K : w ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p w :=
          hreach_Sc' w hw hreach'
        by_cases hi1 : i = t + 1
        · subst hi1; exact hw
        · let K_t : Set V := { z : V | z ≠ (play G σ τ t).p ∧ ¬ G.Adj (play G σ τ t).p z }
          let K_t1 : Set V := { z : V | z ≠ (play G σ τ (t + 1)).p ∧ ¬ G.Adj (play G σ τ (t + 1)).p z }
          obtain ⟨Q'⟩ := hreach'
          have hQ'_in_Kt : ∀ z ∈ (Q'.map ⟨Subtype.val, fun h => h⟩).support, z ∈ K_t := by
            intro z hz
            simp only [Walk.support_map, List.mem_map] at hz
            rcases hz with ⟨zv, hzv_mem, rfl⟩
            exact hreach_Sc' zv.1 zv.2 ⟨Q'.takeUntil zv hzv_mem⟩
          have hs'_K : (play G σ τ (t + 1)).s ∈ K_t :=
            hQ'_in_Kt _ (Walk.start_mem_support _)
          have hreach_s'w : (G.induce K_t).Reachable ⟨(play G σ τ (t + 1)).s, hs'_K⟩ ⟨w, hw_K⟩ :=
            ⟨walkInduce (Q'.map ⟨Subtype.val, fun h => h⟩) hQ'_in_Kt⟩
          have hreach_ss' : (G.induce K_t).Reachable ⟨(play G σ τ t).s, hs_nc⟩
              ⟨(play G σ τ (t + 1)).s, hs'_K⟩ := by
            rcases hs' with heq | hadj
            · exact ⟨Walk.nil.copy rfl (Subtype.ext heq.symm)⟩
            · exact ⟨Walk.cons (show (G.induce K_t).Adj ⟨(play G σ τ t).s, hs_nc⟩
                ⟨(play G σ τ (t + 1)).s, hs'_K⟩ from hadj) .nil⟩
          exact ih_reach hs_nc w hw_K (hreach_ss'.trans hreach_s'w) i (by omega)
  refine totalDamaged_le_of_forall σ τ fun t => ?_
  have hle_of_nc : ∀ u : ℕ, (play G σ τ u).captured = false →
      (play G σ τ u).damaged.card ≤ D.card - 1 := by
    intro u hnc
    obtain ⟨huD, hu_inj, hu_dmg, _⟩ := hinv u hnc
    have hinj : Function.Injective (fun i : Fin (u + 1) =>
        (⟨(play G σ τ i.val).p, huD i.val (Nat.lt_succ_iff.mp i.isLt)⟩ : D)) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have heq : (play G σ τ i).p = (play G σ τ j).p := congrArg Subtype.val hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (hu_inj i j hlt (Nat.lt_succ_iff.mp hj))
      · rfl
      · exact absurd heq.symm (hu_inj j i hgt (Nat.lt_succ_iff.mp hi))
    have hcard : u + 1 ≤ D.card := by
      have h := Fintype.card_le_of_injective _ hinj
      simpa using h
    omega
  by_cases hct : (play G σ τ t).captured = false
  · exact hle_of_nc t hct
  · have hct_true : (play G σ τ t).captured = true := Bool.eq_true_of_not_eq_false hct
    let capSet : Finset (Fin (t + 1)) :=
      Finset.univ.filter (fun u => (play G σ τ u.val).captured = true)
    have ht_mem : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) ∈ capSet := by
      simpa [capSet] using hct_true
    let u0 := capSet.min' ⟨_, ht_mem⟩
    have hu0_mem : u0 ∈ capSet := Finset.min'_mem capSet ⟨_, ht_mem⟩
    have hu0_cap : (play G σ τ u0.val).captured = true := (Finset.mem_filter.mp hu0_mem).2
    have hu0_pos : 1 ≤ u0.val := by
      by_contra h0
      have hu00 : u0.val = 0 := by omega
      have h0c : (play G σ τ 0).captured = false := rfl
      rw [← hu00] at h0c
      rw [h0c] at hu0_cap
      contradiction
    have hu0_prev_nc : (play G σ τ (u0.val - 1)).captured = false := by
      by_contra hc
      have hct' : (play G σ τ (u0.val - 1)).captured = true := Bool.eq_true_of_not_eq_false hc
      have hmem' : (⟨u0.val - 1, by omega⟩ : Fin (t + 1)) ∈ capSet := by
        simpa [capSet] using hct'
      have hle := Finset.min'_le capSet ⟨u0.val - 1, by omega⟩ hmem'
      change u0.val ≤ u0.val - 1 at hle
      omega
    have heq_t : play G σ τ t = play G σ τ u0.val :=
      play_captured_mono σ τ hu0_cap t (Nat.lt_succ_iff.mp u0.isLt)
    have hu0_prev_nc_f : ¬ (play G σ τ (u0.val - 1)).captured = true := by
      simp [hu0_prev_nc]
    have hdmg_eq : (play G σ τ u0.val).damaged = (play G σ τ (u0.val - 1)).damaged := by
      have hstep : play G σ τ u0.val = playStep G σ τ (play G σ τ (u0.val - 1)) := by
        have h1 : u0.val = (u0.val - 1) + 1 := by omega
        conv_lhs => rw [h1]
        rfl
      rw [hstep]
      unfold playStep
      rw [if_neg hu0_prev_nc_f]
      dsimp only
      split_ifs with hcap
      · rfl
      · exfalso
        have hu0_f : (play G σ τ u0.val).captured = false := by
          rw [hstep]; unfold playStep; rw [if_neg hu0_prev_nc_f]; dsimp only; rw [if_neg hcap]
        rw [hu0_cap] at hu0_f
        contradiction
    rw [heq_t, hdmg_eq]
    exact hle_of_nc (u0.val - 1) hu0_prev_nc

theorem chordal_dmg_le_gamma_c_sub_one [Fintype V] [DecidableEq V]
    (hconn : G.Connected) (hchord : IsChordal G) :
    dmg G ≤ gamma_c G - 1 := by
  have hne : { k : ℕ | ∃ D : Finset V, IsConnectedDominatingSet G D ∧ D.card = k }.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
    refine ⟨⟨Classical.choice hconn.nonempty, Finset.mem_univ _⟩, ?_, fun v => Or.inl (Finset.mem_univ v)⟩
    have hne_univ : Nonempty ((Finset.univ : Finset V) : Set V) :=
      ⟨⟨Classical.choice hconn.nonempty, Finset.mem_univ _⟩⟩
    exact {
      preconnected := fun ⟨u, _⟩ ⟨v, _⟩ => by
        obtain ⟨p⟩ := hconn u v
        exact ⟨walkInduce p (fun _ _ => Finset.mem_univ _)⟩
      nonempty := hne_univ }
  obtain ⟨D, hD, hcard⟩ := Nat.sInf_mem hne
  unfold gamma_c
  rw [← hcard]
  exact dmg_le_cds_card_sub_one hchord hD

/-- **Theorem 2 (`chordal_zdmg_le_gamma_c_sub_one`):**
For every finite simple connected chordal graph `G`, `zdmg G ≤ gamma_c G - 1`. -/
theorem chordal_zdmg_le_gamma_c_sub_one [Fintype V] [DecidableEq V]
    (hconn : G.Connected) (hchord : IsChordal G) :
    zdmg G ≤ gamma_c G - 1 := by
  rw [← chordal_dmg_eq_zdmg hconn hchord]
  exact chordal_dmg_le_gamma_c_sub_one hconn hchord

end Theorem2

/-! ## Section 6: Theorem 3 (Infinite Chordal Counterexample Family `G_t`) -/

section Theorem3

/-- Vertices of the chordal counterexample graph `G_t` (`t ≥ 3`):
- `base x` for `x ∈ [t]`, forming a clique `K_t`, and
- `node r f` representing `v(S_1, ..., S_{r+1})` where `S_j = [t] \ {f(0), ..., f(j-1)}`
  for `0 ≤ r < t - 1` and `f : Fin (r + 1) ↪ Fin t`. -/
inductive GtVert (t : ℕ) : Type
  | base (x : Fin t)
  | node (r : Fin (t - 1)) (f : { f : Fin (r.val + 1) → Fin t // Function.Injective f })
  deriving DecidableEq

/-- Equivalence between `GtVert t` and a finite sum-sigma type. -/
def gtVertEquiv (t : ℕ) :
    GtVert t ≃ Fin t ⊕ Σ r : Fin (t - 1), { f : Fin (r.val + 1) → Fin t // Function.Injective f } where
  toFun
    | .base x => Sum.inl x
    | .node r f => Sum.inr ⟨r, f⟩
  invFun
    | Sum.inl x => .base x
    | Sum.inr ⟨r, f⟩ => .node r f
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with x | ⟨r, f⟩ <;> rfl

noncomputable instance instFintypeGtVert (t : ℕ) : Fintype (GtVert t) :=
  Fintype.ofEquiv _ (gtVertEquiv t).symm

lemma gtVert_card_eq (t : ℕ) :
    Fintype.card (GtVert t) = t + ∑ r : Fin (t - 1), t.descFactorial (r.val + 1) := by
  classical
  rw [Fintype.card_congr (gtVertEquiv t), Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  let e : { f : Fin (r.val + 1) → Fin t // Function.Injective f } ≃ (Fin (r.val + 1) ↪ Fin t) :=
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun g => ⟨g.1, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := @Fintype.card_embedding_eq (Fin (r.val + 1)) (Fin t) _ _ (Fintype.ofEquiv _ e)
  rw [@Fintype.card_congr _ _ _ (Fintype.ofEquiv _ e) e, hc, Fintype.card_fin, Fintype.card_fin]

lemma gtVert_card_three : Fintype.card (GtVert 3) = 12 := by
  rw [gtVert_card_eq 3, Fin.sum_univ_two]
  norm_num [Nat.descFactorial]

/-- Adjacency relation of `G_t`. -/
def GtAdj {t : ℕ} : GtVert t → GtVert t → Prop
  | .base x, .base y => x ≠ y
  | .base x, .node _ f => x ∉ Set.range f.1
  | .node _ f, .base x => x ∉ Set.range f.1
  | .node r₁ f₁, .node r₂ f₂ =>
      (∃ _ : r₁.val + 1 = r₂.val, ∀ i : Fin (r₁.val + 1), f₂.1 ⟨i.val, by omega⟩ = f₁.1 i) ∨
      (∃ _ : r₂.val + 1 = r₁.val, ∀ i : Fin (r₂.val + 1), f₁.1 ⟨i.val, by omega⟩ = f₂.1 i)

/-- The finite simple graph `G_t`. -/
def Gt (t : ℕ) : SimpleGraph (GtVert t) where
  Adj := GtAdj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [GtAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u with
    | base x => exact h rfl
    | node r f =>
      simp only [GtAdj] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

lemma Gt_exists_not_mem_range {t k : ℕ} (hk : k < t) (f : Fin k → Fin t) :
    ∃ x : Fin t, x ∉ Set.range f := by
  classical
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin t)).card := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ < t := hk
      _ = (Finset.univ : Finset (Fin t)).card := (Finset.card_fin t).symm
  obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨x, ?_⟩
  rintro ⟨i, rfl⟩
  exact hx.2 (Finset.mem_image_of_mem f (Finset.mem_univ i))

lemma Gt_connected {t : ℕ} (ht : 3 ≤ t) : (Gt t).Connected := by
  let b₀ : GtVert t := GtVert.base ⟨0, by omega⟩
  have hreach_b₀ : ∀ u : GtVert t, (Gt t).Reachable b₀ u := by
    intro u
    cases u with
    | base x =>
      by_cases hx : x = ⟨0, by omega⟩
      · subst hx; exact Reachable.refl _
      · exact ⟨Walk.cons (show (Gt t).Adj b₀ (GtVert.base x) from Ne.symm hx) .nil⟩
    | node r f =>
      obtain ⟨x, hx⟩ := Gt_exists_not_mem_range (t := t) (k := r.val + 1) (by omega) f.1
      have hxb : (Gt t).Reachable b₀ (GtVert.base x) := by
        by_cases hx0 : x = ⟨0, by omega⟩
        · subst hx0; exact Reachable.refl _
        · exact ⟨Walk.cons (show (Gt t).Adj b₀ (GtVert.base x) from Ne.symm hx0) .nil⟩
      exact hxb.trans ⟨Walk.cons (show (Gt t).Adj (GtVert.base x) (GtVert.node r f) from hx) .nil⟩
  exact { preconnected := fun u v => (hreach_b₀ u).symm.trans (hreach_b₀ v), nonempty := ⟨b₀⟩ }

/-- Elimination rank for PEO-free chordality proof on `G_t`:
`base` vertices have highest rank `t`; `node r f` has rank `t - 1 - r.val ∈ [1, t - 1]`. -/
def gtRank {t : ℕ} : GtVert t → ℕ
  | .base _ => t
  | .node r _ => t - 1 - r.val

private lemma Gt_rank_clique {t : ℕ} {u v w : GtVert t}
    (huv : (Gt t).Adj u v) (huw : (Gt t).Adj u w) (hvw : v ≠ w)
    (hrv : gtRank u ≤ gtRank v) (hrw : gtRank u ≤ gtRank w) :
    (Gt t).Adj v w := by
  cases u with
  | base x =>
    cases v with
    | node rv fv => simp [gtRank] at hrv; omega
    | base y =>
      cases w with
      | node rw fw => simp [gtRank] at hrw; omega
      | base z => exact fun h => hvw (congrArg GtVert.base h)
  | node ru fu =>
    cases v with
    | base y =>
      cases w with
      | base z => exact fun h => hvw (congrArg GtVert.base h)
      | node rw fw =>
        simp only [Gt, GtAdj, gtRank] at huv huw hrv hrw ⊢
        rcases huw with ⟨hru, hfw⟩ | ⟨hrw1, hfu⟩
        · omega
        · rintro ⟨i, hi⟩
          apply huv
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          rw [hfu i, hi]
    | node rv fv =>
      simp only [Gt, GtAdj, gtRank] at huv hrv
      rcases huv with ⟨hru, _⟩ | ⟨hrv1, hfv⟩
      · omega
      · cases w with
        | base z =>
          simp only [Gt, GtAdj] at huw ⊢
          rintro ⟨i, hi⟩
          apply huw
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          rw [hfv i, hi]
        | node rw fw =>
          simp only [Gt, GtAdj, gtRank] at huw hrw
          rcases huw with ⟨hru, _⟩ | ⟨hrw1, hfw⟩
          · omega
          · exfalso
            have hr_eq : rv = rw := Fin.ext (by omega)
            subst hr_eq
            apply hvw
            congr 1
            apply Subtype.ext
            funext i
            rw [← hfv i, ← hfw i]

lemma Gt_chordal {t : ℕ} : IsChordal (Gt t) := by
  intro c hlen hcyc
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨⟨i, hi⟩, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin c.length))
      (fun p => gtRank (c[p.val]'(p.isLt))) hne
  dsimp only at hmin
  let j₁ := (i + 1) % c.length
  let j₂ := (i + c.length - 1) % c.length
  have hj₁ : j₁ < c.length := Nat.mod_lt _ (by omega)
  have hj₂ : j₂ < c.length := Nat.mod_lt _ (by omega)
  have hj₁_ne : j₁ ≠ j₂ := by
    by_cases h1 : i + 1 < c.length <;> by_cases h2 : i = 0
    · simp [j₁, j₂, h2, Nat.mod_eq_of_lt (by omega : 1 < c.length),
        Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
      omega
    · have h1m : j₁ = i + 1 := Nat.mod_eq_of_lt h1
      have h2m : j₂ = i - 1 := by
        dsimp [j₂]
        rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
    · have h1m : j₁ = 0 := by
        have : i + 1 = c.length := by omega
        simp [j₁, this]
      have h2m : j₂ = i - 1 := by
        dsimp [j₂]
        rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  have hne_vw : c[j₁]'hj₁ ≠ c[j₂]'hj₂ := fun heq =>
    hj₁_ne ((hcyc.2.1.getElem_inj_iff).mp heq)
  have hadj₁ : (Gt t).Adj (c[i]'hi) (c[j₁]'hj₁) := by
    have h := (hcyc.2.2 ⟨i, hi⟩ ⟨j₁, hj₁⟩).mpr
    apply h
    left
    simp [j₁]
  have hadj₂ : (Gt t).Adj (c[i]'hi) (c[j₂]'hj₂) := by
    have h := (hcyc.2.2 ⟨i, hi⟩ ⟨j₂, hj₂⟩).mpr
    apply h
    right
    dsimp [j₂]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length),
        show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
    · rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i - 1 < c.length),
        Nat.mod_eq_of_lt (by omega : i - 1 + 1 < c.length)]
      omega
  have hbad : (Gt t).Adj (c[j₁]'hj₁) (c[j₂]'hj₂) :=
    Gt_rank_clique hadj₁ hadj₂ hne_vw (hmin ⟨j₁, hj₁⟩ (Finset.mem_univ _))
      (hmin ⟨j₂, hj₂⟩ (Finset.mem_univ _))
  have hcyc_adj := (hcyc.2.2 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩).mp hbad
  dsimp only [Fin.getElem_fin] at hcyc_adj
  rcases hcyc_adj with h12 | h21
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [j₁, j₂, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < c.length)] at h12
      rw [Nat.mod_eq_of_lt (by omega : 2 < c.length),
        Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)] at h12
      omega
    · by_cases hi1 : i + 1 < c.length
      · have h1m : j₁ = i + 1 := Nat.mod_eq_of_lt hi1
        have h2m : j₂ = i - 1 := by
          dsimp [j₂]
          rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m] at h12
        by_cases hi2 : i + 2 < c.length
        · rw [Nat.mod_eq_of_lt hi2] at h12; omega
        · have : i + 2 = c.length := by omega
          rw [this, Nat.mod_self] at h12; omega
      · have hiend : i + 1 = c.length := by omega
        have h1m : j₁ = 0 := by simp [j₁, hiend]
        have h2m : j₂ = i - 1 := by
          dsimp [j₂]
          rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < c.length)] at h12
        omega
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [j₁, j₂, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < c.length)] at h21
      rw [Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length),
        show c.length - 1 + 1 = c.length by omega, Nat.mod_self] at h21
      omega
    · by_cases hi1 : i + 1 < c.length
      · have h1m : j₁ = i + 1 := Nat.mod_eq_of_lt hi1
        have h2m : j₂ = i - 1 := by
          dsimp [j₂]
          rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi] at h21
        omega
      · have hiend : i + 1 = c.length := by omega
        have h1m : j₁ = 0 := by simp [j₁, hiend]
        have h2m : j₂ = i - 1 := by
          dsimp [j₂]
          rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi] at h21
        omega

lemma Gt_cds_base {t : ℕ} (ht : 3 ≤ t) :
    IsConnectedDominatingSet (Gt t) (Finset.univ.image GtVert.base) := by
  let D := Finset.univ.image (GtVert.base (t := t))
  have hb0 : GtVert.base ⟨0, by omega⟩ ∈ D :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨⟨_, hb0⟩, ?_, ?_⟩
  · have hne : Nonempty (D : Set (GtVert t)) := ⟨⟨_, hb0⟩⟩
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, nonempty := hne }
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · rcases Finset.mem_image.mp hu with ⟨xu, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨xv, _, rfl⟩
      have hne_x : xu ≠ xv := fun h => huv (congrArg GtVert.base h)
      exact ⟨Walk.cons (show ((Gt t).induce (D : Set (GtVert t))).Adj ⟨GtVert.base xu, hu⟩
        ⟨GtVert.base xv, hv⟩ from hne_x) .nil⟩
  · intro u
    cases u with
    | base x => exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    | node r f =>
      right
      obtain ⟨x, hx⟩ := Gt_exists_not_mem_range (t := t) (k := r.val + 1) (by omega) f.1
      exact ⟨GtVert.base x, Finset.mem_image_of_mem _ (Finset.mem_univ x), hx⟩

private lemma Gt_leaf_exists {t : ℕ} (ht : 3 ≤ t) (x₀ y₀ : Fin t) (hxy : y₀ ≠ x₀) :
    ∃ f : { f : Fin (t - 2 + 1) → Fin t // Function.Injective f },
      f.1 ⟨0, by omega⟩ = y₀ ∧ x₀ ∉ Set.range f.1 := by
  let S : Finset (Fin t) := (Finset.univ.erase x₀).erase y₀
  have hy_in : y₀ ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩
  have hS_card : S.card = t - 2 := by
    rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_fin]
    omega
  let L : List (Fin t) := y₀ :: S.toList
  have hL_len : L.length = t - 2 + 1 := by
    simp only [L, List.length_cons, S.length_toList, hS_card]
  have hL_nodup : L.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, S.nodup_toList⟩
    simp [S, Finset.mem_toList]
  let f : Fin (t - 2 + 1) → Fin t := fun i => L[i.val]'(by rw [hL_len]; exact i.isLt)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have heq := hL_nodup.getElem_inj_iff.mp hij
    exact Fin.ext heq
  refine ⟨⟨f, hf_inj⟩, rfl, ?_⟩
  rintro ⟨i, hi⟩
  have hmem : x₀ ∈ L := hi ▸ List.getElem_mem _
  simp only [L, List.mem_cons, Finset.mem_toList, S, Finset.mem_erase,
    Finset.mem_univ, and_true, ne_eq, not_true_eq_false, and_false, or_false] at hmem
  exact hxy hmem.symm

lemma Gt_cds_card_ge {t : ℕ} (ht : 3 ≤ t) {D : Finset (GtVert t)}
    (hD : IsConnectedDominatingSet (Gt t) D) : t ≤ D.card := by
  classical
  let D_base := D.filter (fun u => match u with | .base _ => true | .node _ _ => false)
  let T : Fin t → Finset (GtVert t) := fun y₀ =>
    D.filter (fun u => match u with
      | .base _ => false
      | .node _ f => f.1 ⟨0, by omega⟩ = y₀)
  have hT_sub : ∀ y₀, T y₀ ⊆ D := fun y₀ => Finset.filter_subset _ _
  have hDb_sub : D_base ⊆ D := Finset.filter_subset _ _
  have hT_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) T := by
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [T, Finset.mem_filter] at hu₁ hu₂
    cases u with
    | base _ => simp at hu₁
    | node r f =>
      exact hne (hu₁.2.symm.trans hu₂.2)
  have hDb_disj : ∀ y₀ : Fin t, Disjoint D_base (T y₀) := by
    intro y₀
    rw [Finset.disjoint_left]
    intro u huB huT
    simp only [D_base, T, Finset.mem_filter] at huB huT
    cases u <;> simp at huB huT
  have hsum_le : D_base.card + ∑ y₀ : Fin t, (T y₀).card ≤ D.card := by
    have hdisj_all : Disjoint D_base (Finset.univ.biUnion T) := by
      rw [Finset.disjoint_left]
      intro u huB huU
      rcases Finset.mem_biUnion.mp huU with ⟨y₀, _, huT⟩
      exact Finset.disjoint_left.mp (hDb_disj y₀) huB huT
    have hunion_sub : D_base ∪ Finset.univ.biUnion T ⊆ D :=
      Finset.union_subset hDb_sub (Finset.biUnion_subset.mpr fun y₀ _ => hT_sub y₀)
    have hcard := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_biUnion hT_disj] at hcard
    exact hcard
  let A : Finset (Fin t) := Finset.univ.filter (fun x => GtVert.base x ∉ D)
  have hDb_card : D_base.card = t - A.card := by
    let B : Finset (Fin t) := Finset.univ.filter (fun x => GtVert.base x ∈ D)
    have hAB : B.card + A.card = t := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
        (p := fun x => GtVert.base x ∈ D)
      simpa [B, A] using h
    have hBDb : B.card = D_base.card := by
      refine Finset.card_bij (fun x _ => GtVert.base x) ?_ ?_ ?_
      · intro x hx
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [D_base, hx]
      · intro x₁ _ x₂ _ h; exact GtVert.base.inj h
      · intro u hu
        simp only [D_base, Finset.mem_filter] at hu
        cases u with
        | base x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hu.1⟩, rfl⟩
        | node _ _ => simp at hu
    omega
  have h_leaf_dom : ∀ x₀ ∈ A, ∀ y₀ : Fin t, y₀ ≠ x₀ → (T y₀).Nonempty := by
    intro x₀ hx₀ y₀ hxy
    have hx₀_notD : GtVert.base x₀ ∉ D := (Finset.mem_filter.mp hx₀).2
    obtain ⟨f, hf0, hfx₀⟩ := Gt_leaf_exists ht x₀ y₀ hxy
    let w : GtVert t := GtVert.node ⟨t - 2, by omega⟩ f
    rcases hD.2.2 w with hwD | ⟨d, hdD, hwd⟩
    · refine ⟨w, ?_⟩
      simp only [T, Finset.mem_filter, w]
      exact ⟨hwD, hf0⟩
    · cases d with
      | base x =>
        exfalso
        simp only [Gt, GtAdj, w] at hwd
        have hx_eq : x = x₀ := by
          by_contra hne
          have hmem_range : x ∈ Set.range f.1 := by
            by_contra hnot
            -- f has range of size t - 1 and avoids x₀, so only x₀ is outside Set.range f.1
            have hinj_img : (Finset.univ.image f.1).card = t - 1 := by
              rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
              omega
            have hsub : insert x₀ (insert x (Finset.univ.image f.1)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hx_not_img : x ∉ Finset.univ.image f.1 := by
              intro hx'; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx'; exact hnot ⟨i, hi⟩
            have hx₀_not_img : x₀ ∉ Finset.univ.image f.1 := by
              intro hx'; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx'; exact hfx₀ ⟨i, hi⟩
            have hx₀_not_ins : x₀ ∉ insert x (Finset.univ.image f.1) := by
              simp [Ne.symm hne, hx₀_not_img]
            have hbig : t + 1 ≤ (Finset.univ : Finset (Fin t)).card := by
              have hle := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hx₀_not_ins,
                Finset.card_insert_of_notMem hx_not_img, hinj_img] at hle
              omega
            rw [Finset.card_fin] at hbig
            omega
          exact hwd hmem_range
        subst hx_eq
        exact hx₀_notD hdD
      | node r' f' =>
        simp only [Gt, GtAdj, w] at hwd
        rcases hwd with ⟨h1, _⟩ | ⟨h2, hrest⟩
        · have : r'.val < t - 1 := r'.isLt; change t - 2 + 1 = r'.val at h1; omega
        · refine ⟨GtVert.node r' f', ?_⟩
          have hf'0 : f'.1 ⟨0, by omega⟩ = y₀ := by
            have := hrest ⟨0, by omega⟩
            dsimp only at this
            rw [← this]
            exact hf0
          simp only [T, Finset.mem_filter]
          exact ⟨hdD, hf'0⟩
  by_cases hA0 : A.card = 0
  · omega
  · by_cases hA1 : A.card = 1
    · obtain ⟨x₀, hx₀A⟩ := Finset.card_eq_one.mp hA1
      have hx₀ : x₀ ∈ A := hx₀A ▸ Finset.mem_singleton_self x₀
      have hT_ge1 : ∀ y₀ ∈ (Finset.univ.erase x₀ : Finset (Fin t)), 1 ≤ (T y₀).card := by
        intro y₀ hy₀
        exact Finset.card_pos.mpr (h_leaf_dom x₀ hx₀ y₀ (Finset.mem_erase.mp hy₀).1)
      have hsum_sub : ∑ y₀ ∈ Finset.univ.erase x₀, (T y₀).card ≤ ∑ y₀ : Fin t, (T y₀).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hsum_er : t - 1 ≤ ∑ y₀ ∈ Finset.univ.erase x₀, (T y₀).card := by
        calc t - 1 = (Finset.univ.erase x₀ : Finset (Fin t)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_fin]
          _ = ∑ _y₀ ∈ Finset.univ.erase x₀, 1 := by simp
          _ ≤ ∑ y₀ ∈ Finset.univ.erase x₀, (T y₀).card := Finset.sum_le_sum hT_ge1
      omega
    · have hA2 : 2 ≤ A.card := by omega
      have hT_all : ∀ y₀ : Fin t, 1 ≤ (T y₀).card := by
        intro y₀
        have hsub_ne : (A.erase y₀).Nonempty := by
          have : 1 ≤ (A.erase y₀).card := by
            have := Finset.pred_card_le_card_erase (s := A) (a := y₀)
            omega
          exact Finset.card_pos.mp this
        obtain ⟨x₀, hx₀⟩ := hsub_ne
        exact Finset.card_pos.mpr (h_leaf_dom x₀ (Finset.mem_erase.mp hx₀).2 y₀
          (Finset.mem_erase.mp hx₀).1.symm)
      have hsum_all : t ≤ ∑ y₀ : Fin t, (T y₀).card := by
        calc t = (Finset.univ : Finset (Fin t)).card := (Finset.card_fin t).symm
          _ = ∑ _y₀ : Fin t, 1 := by simp
          _ ≤ ∑ y₀ : Fin t, (T y₀).card := Finset.sum_le_sum fun y₀ _ => hT_all y₀
      have hA_le : A.card ≤ t := by
        calc A.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ A
          _ = t := Finset.card_fin t
      omega

lemma Gt_gamma_c {t : ℕ} (ht : 3 ≤ t) : gamma_c (Gt t) = t := by
  apply le_antisymm
  · have hmem : (Finset.univ.image (GtVert.base (t := t))).card ∈
        { k : ℕ | ∃ D : Finset (GtVert t), IsConnectedDominatingSet (Gt t) D ∧ D.card = k } :=
      ⟨_, Gt_cds_base ht, rfl⟩
    have hle := Nat.sInf_le hmem
    rw [Finset.card_image_of_injective _ (fun _ _ h => GtVert.base.inj h), Finset.card_fin] at hle
    exact hle
  · have hne : { k : ℕ | ∃ D : Finset (GtVert t),
        IsConnectedDominatingSet (Gt t) D ∧ D.card = k }.Nonempty :=
      ⟨_, _, Gt_cds_base ht, rfl⟩
    apply le_csInf hne
    rintro _ ⟨D, hD, rfl⟩
    exact Gt_cds_card_ge ht hD

private lemma gt_node_eq_apply {t : ℕ} {r₁ r₂ : Fin (t - 1)}
    {f₁ : { f : Fin (r₁.val + 1) → Fin t // Function.Injective f }}
    {f₂ : { f : Fin (r₂.val + 1) → Fin t // Function.Injective f }}
    (heq : GtVert.node r₁ f₁ = GtVert.node r₂ f₂) :
    r₁.val = r₂.val ∧ ∀ (i : Fin (r₁.val + 1)), f₁.1 i = f₂.1 ⟨i.val, by
      have := congrArg Fin.val (GtVert.node.inj heq).1; omega⟩ := by
  cases heq
  exact ⟨rfl, fun _ => rfl⟩

private lemma Gt_extend_inj {t r : ℕ}
    (f : { f : Fin (r + 1) → Fin t // Function.Injective f }) {y : Fin t} (hy : y ∉ Set.range f.1) :
    ∃ f' : { f' : Fin (r + 2) → Fin t // Function.Injective f' },
      (∀ i : Fin (r + 1), f'.1 ⟨i.val, by omega⟩ = f.1 i) ∧
      f'.1 ⟨r + 1, by omega⟩ = y ∧
      Set.range f'.1 = insert y (Set.range f.1) := by
  let g : Fin (r + 2) → Fin t := fun i =>
    if h : i.val < r + 1 then f.1 ⟨i.val, h⟩ else y
  have hg_inj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) (f.2 hij))
    · exfalso; exact hy ⟨⟨i.val, hi⟩, hij⟩
    · exfalso; exact hy ⟨⟨j.val, hj⟩, hij.symm⟩
    · exact Fin.ext (by omega)
  refine ⟨⟨g, hg_inj⟩, ?_, ?_, ?_⟩
  · intro i; dsimp only [g]; rw [dif_pos i.isLt]
  · simp [g]
  · ext z
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [g]
      split_ifs with hi
      · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨r + 1, by omega⟩, by simp [g]⟩
      · exact ⟨⟨i.val, by omega⟩, by dsimp only [g]; rw [dif_pos i.isLt]⟩

private lemma Gt_init_choice {t : ℕ} (ht : 3 ≤ t) (c₀ : GtVert t) :
    ∃ y₀ : Fin t,
      let f₀ : { f : Fin 1 → Fin t // Function.Injective f } :=
        ⟨fun _ => y₀, fun _ _ _ => Fin.ext (by omega)⟩
      let s₀ : GtVert t := GtVert.node ⟨0, by omega⟩ f₀
      c₀ ≠ s₀ ∧ ¬ (Gt t).Adj c₀ s₀ := by
  cases c₀ with
  | base x₀ =>
    refine ⟨x₀, ?_⟩
    dsimp only
    refine ⟨by simp, ?_⟩
    simp [Gt, GtAdj]
  | node r₀ f₀ =>
    have hne : (Finset.univ.erase (f₀.1 ⟨0, by omega⟩) : Finset (Fin t)).Nonempty := by
      have : 1 ≤ (Finset.univ.erase (f₀.1 ⟨0, by omega⟩) : Finset (Fin t)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      exact Finset.card_pos.mp this
    obtain ⟨y₀, hy₀⟩ := hne
    have hy_ne : y₀ ≠ f₀.1 ⟨0, by omega⟩ := (Finset.mem_erase.mp hy₀).1
    refine ⟨y₀, ?_⟩
    dsimp only
    constructor
    · intro heq
      obtain ⟨_, hf_app⟩ := gt_node_eq_apply heq
      have := hf_app ⟨0, by omega⟩
      exact hy_ne this.symm
    · simp only [Gt, GtAdj]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · omega
      · have := h2 ⟨0, by omega⟩
        exact hy_ne this.symm

private lemma Gt_evader_choice {t r : ℕ} (hr : r + 1 < t - 1)
    (f : { f : Fin (r + 1) → Fin t // Function.Injective f }) (c' : GtVert t) :
    ∃ y : Fin t, y ∉ Set.range f.1 ∧
      (∀ x : Fin t, c' = GtVert.base x → x ∉ Set.range f.1 → y = x) ∧
      (∀ r' f' (hr' : r + 1 < r'.val + 1), c' = GtVert.node r' f' → y ≠ f'.1 ⟨r + 1, hr'⟩) := by
  classical
  let avail : Finset (Fin t) := Finset.univ.filter (fun z => z ∉ Set.range f.1)
  have hav_card : avail.card = t - (r + 1) := by
    have heq : avail = Finset.univ \ Finset.univ.image f.1 := by
      ext z; simp [avail]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_image_of_injective _ f.2, Finset.card_fin]
  have hav_ge2 : 2 ≤ avail.card := by omega
  cases c' with
  | base x =>
    by_cases hx : x ∈ Set.range f.1
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < avail.card)
      refine ⟨y, (Finset.mem_filter.mp hy).2, ?_, fun _ _ _ h => by cases h⟩
      intro x' hxx' hx'
      cases hxx'
      exact absurd hx hx'
    · refine ⟨x, hx, ?_, fun _ _ _ h => by cases h⟩
      intro x' hxx' _
      cases hxx'
      rfl
  | node r' f' =>
    by_cases hr' : r + 1 < r'.val + 1
    · have hne : (avail.erase (f'.1 ⟨r + 1, hr'⟩)).Nonempty := by
        have := Finset.pred_card_le_card_erase (s := avail) (a := f'.1 ⟨r + 1, hr'⟩)
        exact Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hne
      have hy_av := Finset.mem_filter.mp (Finset.mem_erase.mp hy).2
      have hy_ne := (Finset.mem_erase.mp hy).1
      refine ⟨y, hy_av.2, ?_, ?_⟩
      · intro _ h _; exact absurd h (by simp)
      · intro r'' f'' hr'' hnode
        obtain ⟨_, hf_app⟩ := gt_node_eq_apply hnode
        have hfeq := hf_app ⟨r + 1, hr'⟩
        dsimp only at hfeq
        rw [← hfeq]
        exact hy_ne
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < avail.card)
      refine ⟨y, (Finset.mem_filter.mp hy).2, ?_, ?_⟩
      · intro _ h _; exact absurd h (by simp)
      · intro r'' f'' hr'' hnode
        obtain ⟨hreq, _⟩ := gt_node_eq_apply hnode
        omega

/-- Positional evader strategy on `G_t` (`t ≥ 3`) guaranteeing `t - 1` damaged vertices. -/
noncomputable def gtEvaderStrategy (t : ℕ) (ht : 3 ≤ t) : EvaderStrategy (Gt t) where
  init c₀ :=
    let y₀ := Classical.choose (Gt_init_choice ht c₀)
    GtVert.node ⟨0, by omega⟩ ⟨fun _ => y₀, fun a b _ => Fin.ext (by
      have ha := a.isLt; have hb := b.isLt; dsimp only at ha hb; omega)⟩
  move _ _ s c' :=
    match s with
    | .base _ => s
    | .node r f =>
      if hr : r.val + 1 < t - 1 then
        let y := Classical.choose (Gt_evader_choice hr f c')
        let hy := (Classical.choose_spec (Gt_evader_choice hr f c')).1
        let f' := Classical.choose (Gt_extend_inj f hy)
        GtVert.node ⟨r.val + 1, hr⟩ f'
      else s
  legal _ _ s c' := by
    cases s with
    | base x => exact Or.inl rfl
    | node r f =>
      dsimp only
      split_ifs with hr
      · right
        let y := Classical.choose (Gt_evader_choice hr f c')
        let hy := (Classical.choose_spec (Gt_evader_choice hr f c')).1
        have hf' := Classical.choose_spec (Gt_extend_inj f hy)
        simp only [Gt, GtAdj]
        left
        exact ⟨trivial, hf'.1⟩
      · exact Or.inl rfl

lemma Gt_dmg_ge {t : ℕ} (ht : 3 ≤ t) : t - 1 ≤ dmg (Gt t) := by
  classical
  have hne_Gt : Nonempty (GtVert t) := ⟨GtVert.base ⟨0, by omega⟩⟩
  refine @le_dmg_of_forall_strategies (GtVert t) _ (Gt t) hne_Gt (t - 1) fun σ => ?_
  let τ := gtEvaderStrategy t ht
  refine le_worstDamage_of_exists σ ⟨τ, le_totalDamaged_of_exists σ τ ?_⟩
  have hinv : ∀ (k : ℕ) (hk : k ≤ t - 2),
      (play (Gt t) σ τ k).captured = false ∧
      (∃ f : { f : Fin (k + 1) → Fin t // Function.Injective f },
        (play (Gt t) σ τ k).s = GtVert.node ⟨k, by omega⟩ f) ∧
      ((play (Gt t) σ τ k).p ≠ (play (Gt t) σ τ k).s ∧
        ¬ (Gt t).Adj (play (Gt t) σ τ k).p (play (Gt t) σ τ k).s) ∧
      (play (Gt t) σ τ k).damaged.card = k ∧
      (∀ v ∈ (play (Gt t) σ τ k).damaged,
        ∃ (rv : Fin (t - 1)) (fv : _), v = GtVert.node rv fv ∧ rv.val < k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, ?_, ?_, by simp [play], by simp [play]⟩
      · refine ⟨⟨fun _ => Classical.choose (Gt_init_choice ht σ.init),
          fun _ _ _ => Fin.ext (by omega)⟩, rfl⟩
      · exact (Classical.choose_spec (Gt_init_choice ht σ.init))
    | succ k ih =>
      obtain ⟨hnc, ⟨f, hs_eq⟩, hnotN, hdmg_card, hdmg_lt⟩ := ih (by omega)
      have hnc_f : ¬ (play (Gt t) σ τ k).captured = true := by simp [hnc]
      let p' := σ.move (play (Gt t) σ τ k).hist (play (Gt t) σ τ k).p (play (Gt t) σ τ k).s
      have hp'_ne_s : p' ≠ (play (Gt t) σ τ k).s := by
        intro heq
        rcases σ.legal (play (Gt t) σ τ k).hist (play (Gt t) σ τ k).p
            (play (Gt t) σ τ k).s with h | h
        · exact hnotN.1 (h.symm.trans heq)
        · exact hnotN.2 (heq ▸ h)
      have hstep : play (Gt t) σ τ (k + 1) = playStep (Gt t) σ τ (play (Gt t) σ τ k) := rfl
      have hp1 : (play (Gt t) σ τ (k + 1)).p = p' := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only; rw [if_neg hp'_ne_s]
      have hcap1 : (play (Gt t) σ τ (k + 1)).captured = false := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only; rw [if_neg hp'_ne_s]
      have hdmg1 : (play (Gt t) σ τ (k + 1)).damaged =
          insert (play (Gt t) σ τ k).s (play (Gt t) σ τ k).damaged := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only; rw [if_neg hp'_ne_s]
      have hs1 : (play (Gt t) σ τ (k + 1)).s =
          τ.move (play (Gt t) σ τ k).hist (play (Gt t) σ τ k).p (play (Gt t) σ τ k).s p' := by
        rw [hstep]; unfold playStep; rw [if_neg hnc_f]; dsimp only; rw [if_neg hp'_ne_s]
      have hkr : k + 1 < t - 1 := by omega
      have hchoice := Classical.choose_spec (Gt_evader_choice hkr f p')
      set y := Classical.choose (Gt_evader_choice hkr f p')
      set hy := hchoice.1
      have hext := Classical.choose_spec (Gt_extend_inj f hy)
      set f' := Classical.choose (Gt_extend_inj f hy)
      have hs1_eq : (play (Gt t) σ τ (k + 1)).s = GtVert.node ⟨k + 1, by omega⟩ f' := by
        rw [hs1, hs_eq]
        dsimp only [τ, gtEvaderStrategy]
        rw [dif_pos hkr]
      have hs_not_mem : (play (Gt t) σ τ k).s ∉ (play (Gt t) σ τ k).damaged := by
        intro hmem
        obtain ⟨rv, fv, heqv, hrv⟩ := hdmg_lt _ hmem
        rw [hs_eq] at heqv
        have hkr' := congrArg Fin.val (GtVert.node.inj heqv).1
        simp only at hkr'
        omega
      have hnotN1 : (play (Gt t) σ τ (k + 1)).p ≠ (play (Gt t) σ τ (k + 1)).s ∧
          ¬ (Gt t).Adj (play (Gt t) σ τ (k + 1)).p (play (Gt t) σ τ (k + 1)).s := by
        rw [hp1, hs1_eq]
        cases hp' : p' with
        | base x =>
          refine ⟨by simp, ?_⟩
          simp only [Gt, GtAdj, hext.2.2, Set.mem_insert_iff]
          by_cases hx : x ∈ Set.range f.1
          · exact not_not.mpr (Or.inr hx)
          · exact not_not.mpr (Or.inl (hchoice.2.1 x hp' hx).symm)
        | node r' g' =>
          by_cases hr' : k + 1 < r'.val + 1
          · have hy_ne := hchoice.2.2 r' g' hr' hp'
            constructor
            · intro heq
              obtain ⟨_, hg_app⟩ := gt_node_eq_apply heq
              have := hg_app ⟨k + 1, hr'⟩
              dsimp only at this
              rw [hext.2.1] at this
              exact hy_ne this.symm
            · simp only [Gt, GtAdj]
              rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
              · change r'.val + 1 = k + 1 at h1; omega
              · have := h2 ⟨k + 1, by omega⟩
                dsimp only at this
                rw [hext.2.1] at this
                exact hy_ne this.symm
          · constructor
            · intro heq
              have h1 := congrArg Fin.val (GtVert.node.inj heq).1
              dsimp only at h1; omega
            · simp only [Gt, GtAdj]
              rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
              · change r'.val + 1 = k + 1 at h1
                have hrk : r' = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                have hnode_eq : ∀ {r₁ r₂ : Fin (t - 1)} (hr : r₁ = r₂)
                    (f₁ : { f : Fin (r₁.val + 1) → Fin t // Function.Injective f })
                    (f₂ : { f : Fin (r₂.val + 1) → Fin t // Function.Injective f }),
                    (∀ i : Fin (r₂.val + 1), f₁.1 ⟨i.val, by rw [hr]; exact i.isLt⟩ = f₂.1 i) →
                    GtVert.node r₁ f₁ = GtVert.node r₂ f₂ := by
                  rintro r₁ r₂ rfl f₁ f₂ hf
                  congr 1; exact Subtype.ext (funext hf)
                have hp'_eq : p' = GtVert.node ⟨k, by omega⟩ f := by
                  rw [hp']
                  refine hnode_eq hrk g' f (fun i => ?_)
                  have h2i := h2 ⟨i.val, by dsimp only at i; omega⟩
                  dsimp only at h2i
                  rw [hext.1 ⟨i.val, i.isLt⟩] at h2i
                  exact h2i.symm
                exact hp'_ne_s (hp'_eq.trans hs_eq.symm)
              · change k + 1 + 1 = r'.val at h1; omega
      refine ⟨hcap1, ⟨f', hs1_eq⟩, hnotN1, ?_, ?_⟩
      · rw [hdmg1, Finset.card_insert_of_notMem hs_not_mem, hdmg_card]
      · intro v hv
        rw [hdmg1, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact ⟨⟨k, by omega⟩, f, hs_eq, Nat.lt_succ_self k⟩
        · obtain ⟨rv, fv, heqv, hrv⟩ := hdmg_lt v hv
          exact ⟨rv, fv, heqv, Nat.lt_succ_of_lt hrv⟩
  obtain ⟨hnc, ⟨f, hs_eq⟩, hnotN, hdmg_card, hdmg_lt⟩ := hinv (t - 2) le_rfl
  have hnc_f : ¬ (play (Gt t) σ τ (t - 2)).captured = true := by simp [hnc]
  let p' := σ.move (play (Gt t) σ τ (t - 2)).hist (play (Gt t) σ τ (t - 2)).p
    (play (Gt t) σ τ (t - 2)).s
  have hp'_ne_s : p' ≠ (play (Gt t) σ τ (t - 2)).s := by
    intro heq
    rcases σ.legal (play (Gt t) σ τ (t - 2)).hist (play (Gt t) σ τ (t - 2)).p
        (play (Gt t) σ τ (t - 2)).s with h | h
    · exact hnotN.1 (h.symm.trans heq)
    · exact hnotN.2 (heq ▸ h)
  have hdmg_last : (play (Gt t) σ τ (t - 1)).damaged =
      insert (play (Gt t) σ τ (t - 2)).s (play (Gt t) σ τ (t - 2)).damaged := by
    have h1 : t - 1 = (t - 2) + 1 := by omega
    rw [h1]
    change (playStep (Gt t) σ τ (play (Gt t) σ τ (t - 2))).damaged = _
    unfold playStep
    rw [if_neg hnc_f]
    dsimp only
    rw [if_neg hp'_ne_s]
  have hs_not_mem : (play (Gt t) σ τ (t - 2)).s ∉ (play (Gt t) σ τ (t - 2)).damaged := by
    intro hmem
    obtain ⟨rv, fv, heqv, hrv⟩ := hdmg_lt _ hmem
    rw [hs_eq] at heqv
    have hkr' := congrArg Fin.val (GtVert.node.inj heqv).1
    change t - 2 = rv.val at hkr'
    omega
  refine ⟨t - 1, ?_⟩
  rw [hdmg_last, Finset.card_insert_of_notMem hs_not_mem, hdmg_card]
  omega

/-- **Theorem 3 (Infinite Chordal Counterexample Family `{G_t}_{t ≥ 3}`):**
For every `t ≥ 3`, `G_t` is finite, simple, connected, and chordal with
`gamma_c (G_t) = t` and `dmg (G_t) = zdmg (G_t) = t - 1`. -/
theorem chordal_family_Gt {t : ℕ} (ht : 3 ≤ t) :
    (Gt t).Connected ∧ IsChordal (Gt t) ∧
    gamma_c (Gt t) = t ∧ dmg (Gt t) = t - 1 ∧ zdmg (Gt t) = t - 1 := by
  have hconn : (Gt t).Connected := Gt_connected ht
  have hchord : IsChordal (Gt t) := Gt_chordal
  have hgam : gamma_c (Gt t) = t := Gt_gamma_c ht
  have hdmg_le : dmg (Gt t) ≤ t - 1 := by
    have h := chordal_dmg_le_gamma_c_sub_one hconn hchord
    rw [hgam] at h
    exact h
  have hdmg : dmg (Gt t) = t - 1 := le_antisymm hdmg_le (Gt_dmg_ge ht)
  have hzdmg : zdmg (Gt t) = t - 1 := by
    rw [← chordal_dmg_eq_zdmg hconn hchord, hdmg]
  exact ⟨hconn, hchord, hgam, hdmg, hzdmg⟩

/-- Explicit disproof of Conjecture 21 (`zdmg G ≤ gamma_c G / 2`) via the 12-vertex chordal
graph `G_3`. -/
theorem disproof_conj21_G3 :
    Fintype.card (GtVert 3) = 12 ∧ (Gt 3).Connected ∧ IsChordal (Gt 3) ∧
    gamma_c (Gt 3) = 3 ∧ dmg (Gt 3) = 2 ∧ zdmg (Gt 3) = 2 ∧
    gamma_c (Gt 3) / 2 < zdmg (Gt 3) := by
  obtain ⟨hconn, hchord, hgam, hdmg, hzdmg⟩ := chordal_family_Gt (t := 3) (by omega)
  refine ⟨gtVert_card_three, hconn, hchord, hgam, hdmg, hzdmg, ?_⟩
  omega

/-- Path graph `P_4` on 4 vertices (`t = 2` sharpness witness). -/
private def P4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma P4_connected : P4.Connected := by
  have h0 : ∀ i : Fin 4, P4.Reachable 0 i := by
    rintro ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Reachable.refl _
    · exact ⟨Walk.cons (v := 1) (by simp [P4]) .nil⟩
    · exact ⟨Walk.cons (v := 1) (by simp [P4]) (Walk.cons (v := 2) (by simp [P4]) .nil)⟩
    · exact ⟨Walk.cons (v := 1) (by simp [P4])
        (Walk.cons (v := 2) (by simp [P4]) (Walk.cons (v := 3) (by simp [P4]) .nil))⟩
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private lemma P4_chordal : IsChordal P4 := by
  intro c hlen hcyc
  have hlen_le : c.length ≤ Fintype.card (Fin 4) := hcyc.2.1.length_le_card
  have hlen4 : c.length = 4 := by simpa using le_antisymm hlen_le hlen
  have h12 : P4.Adj (c[0]'(by omega)) (c[1]'(by omega)) :=
    (hcyc.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (by left; simp [hlen4])
  have h23 : P4.Adj (c[1]'(by omega)) (c[2]'(by omega)) :=
    (hcyc.2.2 ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (by left; simp [hlen4])
  have h34 : P4.Adj (c[2]'(by omega)) (c[3]'(by omega)) :=
    (hcyc.2.2 ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (by left; simp [hlen4])
  have h41 : P4.Adj (c[3]'(by omega)) (c[0]'(by omega)) :=
    (hcyc.2.2 ⟨3, by omega⟩ ⟨0, by omega⟩).mpr (by left; simp [hlen4])
  have h02_nadj : ¬ P4.Adj (c[0]'(by omega)) (c[2]'(by omega)) := by
    intro h
    have := (hcyc.2.2 ⟨0, by omega⟩ ⟨2, by omega⟩).mp h
    simp [hlen4] at this
  have h13_nadj : ¬ P4.Adj (c[1]'(by omega)) (c[3]'(by omega)) := by
    intro h
    have := (hcyc.2.2 ⟨1, by omega⟩ ⟨3, by omega⟩).mp h
    simp [hlen4] at this
  have hnodup : c[0]'(by omega) ≠ c[1]'(by omega) ∧ c[0]'(by omega) ≠ c[2]'(by omega) ∧
      c[0]'(by omega) ≠ c[3]'(by omega) ∧ c[1]'(by omega) ≠ c[2]'(by omega) ∧
      c[1]'(by omega) ≠ c[3]'(by omega) ∧ c[2]'(by omega) ≠ c[3]'(by omega) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> have := hcyc.2.1.getElem_inj_iff.mp heq <;> omega
  dsimp only [P4] at h12 h23 h34 h41 h02_nadj h13_nadj
  omega

private lemma P4_gamma_c : gamma_c P4 = 2 := by
  let D₂ : Finset (Fin 4) := {1, 2}
  have hD₂ : IsConnectedDominatingSet P4 D₂ := by
    refine ⟨⟨1, by simp [D₂]⟩, ?_, ?_⟩
    · refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, nonempty := ⟨⟨1, by simp [D₂]⟩⟩ }
      fin_cases u <;> fin_cases v <;> simp [D₂] at hu hv
      · exact Reachable.refl _
      · exact ⟨Walk.cons (by simp [P4]) .nil⟩
      · exact ⟨Walk.cons (by simp [P4]) .nil⟩
      · exact Reachable.refl _
    · rintro ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨1, by simp [D₂], by simp [P4]⟩
      · exact Or.inl (by simp [D₂])
      · exact Or.inl (by simp [D₂])
      · exact Or.inr ⟨2, by simp [D₂], by simp [P4]⟩
  apply le_antisymm
  · exact le_trans (Nat.sInf_le ⟨D₂, hD₂, rfl⟩) (by decide)
  · have hne : { k : ℕ | ∃ D : Finset (Fin 4), IsConnectedDominatingSet P4 D ∧ D.card = k }.Nonempty :=
      ⟨_, D₂, hD₂, rfl⟩
    apply le_csInf hne
    rintro _ ⟨D, hD, rfl⟩
    by_contra hlt
    have hcard : D.card = 1 := by
      have hpos := Finset.card_pos.mpr hD.1
      omega
    obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hcard
    have h0 := hD.2.2 0
    have h3 := hD.2.2 3
    fin_cases d <;> simp [P4] at h0 h3

private lemma P4_dmg : dmg P4 = 1 := by
  apply le_antisymm
  · have h := chordal_dmg_le_gamma_c_sub_one P4_connected P4_chordal
    rw [P4_gamma_c] at h
    exact h
  · refine le_dmg_of_forall_strategies fun σ => ?_
    let τ : EvaderStrategy P4 :=
      { init := fun c => if c.val ≤ 1 then 3 else 0
        move := fun _ _ s _ => s
        legal := fun _ _ _ _ => Or.inl rfl }
    refine le_worstDamage_of_exists σ ⟨τ, le_totalDamaged_of_exists σ τ ⟨1, ?_⟩⟩
    have hne_cs : σ.move [] σ.init (τ.init σ.init) ≠ τ.init σ.init := by
      intro heq
      rcases σ.legal [] σ.init (τ.init σ.init) with h | h <;>
        · dsimp only [τ, P4] at h heq
          split_ifs at h heq <;> omega
    have hdmg1 : (play P4 σ τ 1).damaged = {τ.init σ.init} := by
      change (playStep P4 σ τ ⟨σ.init, τ.init σ.init, false, ∅, []⟩).damaged = _
      unfold playStep
      simp [hne_cs]
    rw [hdmg1, Finset.card_singleton]

/-- Theorem 2 is sharp for every `t ≥ 1` (`K_1` for `t = 1`, `P_4` for `t = 2`, `G_t` for `t ≥ 3`). -/
theorem sharpness_all_t :
    ∀ t : ℕ, 1 ≤ t →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
        G.Connected ∧ IsChordal G ∧ gamma_c G = t ∧ dmg G = t - 1 ∧ zdmg G = t - 1 := by
  intro t ht
  by_cases ht1 : t = 1
  · subst ht1
    let K1 : SimpleGraph (Fin 1) := ⊥
    have hconn : K1.Connected := ⟨fun u v => by
      have : u = v := Subsingleton.elim u v
      subst this; exact Reachable.refl _⟩
    have hchord : IsChordal K1 := fun c hlen hcyc => by
      have := hcyc.2.1.length_le_card
      simp only [Fintype.card_fin] at this
      omega
    have hgam : gamma_c K1 = 1 := by
      have hD1 : IsConnectedDominatingSet K1 (Finset.univ : Finset (Fin 1)) :=
        ⟨⟨0, Finset.mem_univ _⟩,
         { preconnected := fun ⟨u, _⟩ ⟨v, _⟩ => by
             have : u = v := Subsingleton.elim u v
             subst this; exact Reachable.refl _
           nonempty := ⟨⟨0, Finset.mem_univ _⟩⟩ },
         fun v => Or.inl (Finset.mem_univ v)⟩
      apply le_antisymm
      · exact le_trans (Nat.sInf_le ⟨Finset.univ, hD1, rfl⟩) (by simp)
      · refine le_csInf ⟨_, _, hD1, rfl⟩ ?_
        rintro _ ⟨D, hD, rfl⟩
        exact Finset.card_pos.mpr hD.1
    have hdmg : dmg K1 = 0 := by
      have h := chordal_dmg_le_gamma_c_sub_one hconn hchord
      rw [hgam] at h
      omega
    have hzdmg : zdmg K1 = 0 := by
      rw [← chordal_dmg_eq_zdmg hconn hchord, hdmg]
    exact ⟨Fin 1, inferInstance, inferInstance, K1, hconn, hchord, hgam, hdmg, hzdmg⟩
  · by_cases ht2 : t = 2
    · subst ht2
      have hzdmg : zdmg P4 = 1 := by
        rw [← chordal_dmg_eq_zdmg P4_connected P4_chordal, P4_dmg]
      exact ⟨Fin 4, inferInstance, inferInstance, P4, P4_connected, P4_chordal,
        P4_gamma_c, P4_dmg, hzdmg⟩
    · obtain ⟨hconn, hchord, hgam, hdmg, hzdmg⟩ := chordal_family_Gt (t := t) (by omega)
      exact ⟨GtVert t, inferInstance, inferInstance, Gt t, hconn, hchord, hgam, hdmg, hzdmg⟩

end Theorem3

end ZombieDamageChordal
