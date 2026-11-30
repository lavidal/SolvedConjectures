import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Exact Formula for the Zombie Damage Number of Cographs

This module formalizes the resolution of Conjecture 20 of Randy Davila,
*The Zombie Damage Number of a Graph* (`arXiv:2607.16382`, July 2026):

For every finite simple connected cograph ($P_4$-free graph) `G` with no universal
vertex, if `H₁, ..., Hₜ` (`t ≥ 2`) are its co-components ordered so that
`q(H_(1)) ≤ q(H_(2)) ≤ ... ≤ q(H_(t))` where `q(H) := n(H) - 1 - Δ(H)`, then
`zdmg G = q(H_(1)) + q(H_(2))`.

## Structure
1. Cograph and degree preliminaries, including Seinsche's theorem
   (`cograph_compl_not_connected`).
2. Co-component decomposition (`coComp`, `coCompQ`, `q₁`, `q₂`, `targetQ`) and Lemma 1.
3. Exact pre-damaged zombie damage game (`runGame`, `SurvivorCanWin`, `zdmg`) and
   inductive `SurvivorCanForce` with soundness (`SurvivorCanForce.to_survivorCanWin`).
4. Lemma 2 (`zdmg_le_q1_add_q2`, upper bound via alternating zombie strategy).
5. Lemmas 3 & 4 (component degree bound and induced sub-game inside a component).
6. Mutual strong induction (Theorems A and B) and the main theorem `cograph_zdmg_eq`.
-/

namespace ZombieDamageCograph

open SimpleGraph Finset

/-! ## 1. Cographs, Neighborhoods, and Seinsche's Theorem -/

section CographPrelim

/-- A graph is a cograph if it contains no induced path `P_4` on four distinct vertices. -/
def IsCograph {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

/-- A graph is universal-free if no vertex is adjacent to all other vertices. -/
def UniversalFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ¬ G.IsUniversal v

/-- The closed neighborhood `N_G[v] = N_G(v) ∪ {v}` as a finset. -/
noncomputable def closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Finset V :=
  letI := Classical.decRel G.Adj
  insert v (G.neighborFinset v)

/-- The parameter `q(G) := |V| - 1 - Δ(G)`. -/
noncomputable def qVal {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  letI := Classical.decRel G.Adj
  Fintype.card V - 1 - G.maxDegree

lemma mem_closedNhd_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v u : V} :
    u ∈ closedNhd G v ↔ u = v ∨ G.Adj v u := by
  classical
  simp [closedNhd, mem_neighborFinset]

lemma card_closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedNhd G v).card = G.degree v + 1 := by
  classical
  have h1 : (closedNhd G v).card = (insert v (G.neighborFinset v)).card := by
    congr 1; ext w; simp [closedNhd, mem_neighborFinset]
  rw [h1, card_insert_of_notMem (G.notMem_neighborFinset_self v), card_neighborFinset_eq_degree]

lemma card_univ_sdiff_closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ \ closedNhd G v).card = Fintype.card V - 1 - G.degree v := by
  have hsub : closedNhd G v ⊆ Finset.univ := subset_univ _
  rw [card_sdiff_of_subset hsub, card_univ, card_closedNhd G v]
  omega

lemma qVal_le_card_sdiff_closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    qVal G ≤ (Finset.univ \ closedNhd G v).card := by
  classical
  rw [card_univ_sdiff_closedNhd G v, qVal]
  have h := G.degree_le_maxDegree v
  have hmax : @SimpleGraph.maxDegree V G _ (Classical.decRel G.Adj) = G.maxDegree := by
    congr 1
  omega

lemma exists_vertex_card_sdiff_closedNhd_eq_qVal {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, (Finset.univ \ closedNhd G v).card = qVal G := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  refine ⟨v, ?_⟩
  rw [card_univ_sdiff_closedNhd G v, qVal, ← hv]

lemma isUniversal_iff_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.IsUniversal v ↔ G.degree v = Fintype.card V - 1 := by
  classical
  constructor
  · intro hv
    have hsub : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun hadj => hadj.ne.symm, fun hne => hv hne.symm⟩
    rw [← card_neighborFinset_eq_degree, hsub, card_erase_of_mem (mem_univ v), card_univ]
  · intro hdeg w hne
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro x hx
      rw [mem_neighborFinset] at hx
      exact mem_erase.mpr ⟨hx.ne.symm, mem_univ x⟩
    have hcard : (G.neighborFinset v).card = (Finset.univ.erase v).card := by
      rw [card_neighborFinset_eq_degree, hdeg, card_erase_of_mem (mem_univ v), card_univ]
    have heq : G.neighborFinset v = Finset.univ.erase v := eq_of_subset_of_card_le hsub hcard.ge
    have hw : w ∈ G.neighborFinset v := heq ▸ mem_erase.mpr ⟨hne.symm, mem_univ w⟩
    exact (mem_neighborFinset G v w).mp hw

lemma qVal_eq_zero_iff_exists_isUniversal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    qVal G = 0 ↔ ∃ v : V, G.IsUniversal v := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt : G.maxDegree < Fintype.card V := hv ▸ G.degree_lt_card_verts v
  have hmax : @SimpleGraph.maxDegree V G _ (Classical.decRel G.Adj) = G.maxDegree := by congr 1
  constructor
  · intro hq
    refine ⟨v, (isUniversal_iff_degree_eq G v).mpr ?_⟩
    rw [qVal, hmax] at hq
    omega
  · rintro ⟨w, hw⟩
    have hdeg := (isUniversal_iff_degree_eq G w).mp hw
    have hle := G.degree_le_maxDegree w
    rw [qVal, hmax]
    omega

lemma one_le_qVal_of_universalFree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (huf : UniversalFree G) :
    1 ≤ qVal G := by
  by_contra! h
  have h0 : qVal G = 0 := by omega
  obtain ⟨v, hv⟩ := (qVal_eq_zero_iff_exists_isUniversal G).mp h0
  exact huf v hv

lemma two_le_card_of_universalFree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (huf : UniversalFree G) :
    2 ≤ Fintype.card V := by
  by_contra! h
  obtain ⟨v⟩ := ‹Nonempty V›
  apply huf v
  intro w hne
  exfalso
  have : Fintype.card V ≤ 1 := by omega
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp this
  exact hne (Subsingleton.elim v w)

lemma isCograph_induce {V : Type*} {G : SimpleGraph V} (hc : IsCograph G) (S : Set V) :
    IsCograph (G.induce S) := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, n1, n2, n3⟩
  exact hc ⟨a.1, b.1, c.1, d.1,
    fun h => hab (Subtype.ext h), fun h => hac (Subtype.ext h), fun h => had (Subtype.ext h),
    fun h => hbc (Subtype.ext h), fun h => hbd (Subtype.ext h), fun h => hcd (Subtype.ext h),
    e1, e2, e3, n1, n2, n3⟩

lemma isCograph_compl {V : Type*} {G : SimpleGraph V} (hc : IsCograph G) :
    IsCograph Gᶜ := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, n1, n2, n3⟩
  rw [compl_adj] at e1 e2 e3 n1 n2 n3
  push Not at n1 n2 n3
  exact hc ⟨c, a, d, b, hac.symm, hcd, hbc.symm, had, hab, hbd.symm,
    (n1 hac).symm, n2 had, (n3 hbd).symm,
    e3.2, fun h => e2.2 h.symm, e1.2⟩

/-- In a finite connected graph on `≥ 2` vertices, there exists a non-cut vertex `v`. -/
lemma exists_vertex_connected_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, (G.induce {x : V | x ≠ v}).Connected := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (G.dist r) Finset.univ_nonempty
  have hvne : v ≠ r := by
    have h2 : ∃ u : V, u ≠ r := by
      by_contra! hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
      omega
    obtain ⟨u, hur⟩ := h2
    have hpos : 0 < G.dist r u := hconn.pos_dist_of_ne hur.symm
    have hvpos : 0 < G.dist r v := lt_of_lt_of_le hpos (hvmax u (mem_univ u))
    intro hvr
    rw [hvr, dist_self] at hvpos
    omega
  refine ⟨v, { preconnected := ?_, nonempty := ⟨⟨r, hvne.symm⟩⟩ }⟩
  rintro ⟨r', hr'⟩ ⟨u, hu⟩
  suffices hreach : ∀ x : V, (hx : x ≠ v) → (G.induce {y : V | y ≠ v}).Reachable ⟨r, hvne.symm⟩ ⟨x, hx⟩ by
    exact (hreach r' hr').symm.trans (hreach u hu)
  intro u hu
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r u
  have hv_not_mem : v ∉ p.support := by
    intro hvmem
    have hlen : (p.takeUntil v hvmem).length + (p.dropUntil v hvmem).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec p hvmem]
    have hdrop_pos : 0 < (p.dropUntil v hvmem).length := by
      by_contra! h0
      have h0' : (p.dropUntil v hvmem).length = 0 := by omega
      have heq := Walk.eq_of_length_eq_zero h0'
      exact hu heq.symm
    have h1 : G.dist r v ≤ (p.takeUntil v hvmem).length := dist_le _
    have h2 : G.dist r u ≤ G.dist r v := hvmax u (mem_univ u)
    omega
  have hind : ∀ w ∈ p.support, w ∈ ({y : V | y ≠ v} : Set V) := fun w hw hweq =>
    hv_not_mem (hweq ▸ hw)
  exact ⟨p.induce {y : V | y ≠ v} hind⟩

/-- Every connected component of `H` induces a connected subgraph. -/
lemma connected_induce_component {V : Type*} (H : SimpleGraph V) (c : H.ConnectedComponent) :
    (H.induce c.supp).Connected := by
  classical
  obtain ⟨z0, hz0⟩ := c.exists_rep
  have hz0_supp : z0 ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hz0
  refine { preconnected := ?_, nonempty := ⟨⟨z0, hz0_supp⟩⟩ }
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hreach : H.Reachable u v := by
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hreach
  have hp : ∀ w ∈ p.support, w ∈ c.supp := by
    intro w hw
    rw [ConnectedComponent.mem_supp_iff] at hu ⊢
    have hwu : H.Reachable u w := ⟨p.takeUntil w hw⟩
    exact (ConnectedComponent.sound hwu).symm.trans hu
  exact ⟨p.induce c.supp hp⟩

/-- Helper: along a walk from `a` to `x` in `H` where `P a` is false and `P x` is true,
there exists an adjacent pair `w, u` with `¬ P w` and `P u`. -/
private lemma exists_adj_switch_of_walk {V : Type*} {H : SimpleGraph V}
    {P : V → Prop} {a x : V} (p : H.Walk a x) (ha : ¬ P a) (hx : P x) :
    ∃ w u : V, H.Adj w u ∧ ¬ P w ∧ P u := by
  induction p with
  | nil => exact absurd hx ha
  | @cons a b c hadj p ih =>
    by_cases hb : P b
    · exact ⟨a, b, hadj, ha, hb⟩
    · exact ih hb hx

/-- **Seinsche's Theorem:** A finite simple connected cograph on at least 2 vertices
has a disconnected complement. -/
theorem cograph_compl_not_connected :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V ≤ n → IsCograph G → G.Connected → 2 ≤ Fintype.card V → ¬ Gᶜ.Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hcograph hconn hge2 hcompl
    have hcard_pos : 2 ≤ Fintype.card V := hge2
    by_cases h2 : Fintype.card V = 2
    · obtain ⟨u⟩ := hconn.nonempty
      have hex : ∃ w : V, w ≠ u := by
        by_contra! hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
        omega
      obtain ⟨w, hwu⟩ := hex
      have hadj : G.Adj u w := by
        obtain ⟨p, hpath, hlen⟩ := hconn.exists_path_of_dist u w
        have hnodup : p.support.Nodup := hpath.support_nodup
        have hlen_le : p.support.length ≤ Fintype.card V := by
          simpa using hnodup.length_le_card
        have hpos : 0 < G.dist u w := hconn.pos_dist_of_ne hwu.symm
        have h1 : p.length = 1 := by
          have := p.length_support
          omega
        exact p.adj_of_length_eq_one h1
      have hcadj : Gᶜ.Adj u w := by
        obtain ⟨p, hpath, hlen⟩ := hcompl.exists_path_of_dist u w
        have hnodup : p.support.Nodup := hpath.support_nodup
        have hlen_le : p.support.length ≤ Fintype.card V := by
          simpa using hnodup.length_le_card
        have hpos : 0 < Gᶜ.dist u w := hcompl.pos_dist_of_ne hwu.symm
        have h1 : p.length = 1 := by
          have := p.length_support
          omega
        exact p.adj_of_length_eq_one h1
      exact hcadj.2 hadj
    · have hge3 : 3 ≤ Fintype.card V := by omega
      obtain ⟨v, hvconn⟩ := exists_vertex_connected_delete G hconn hcard_pos
      let V' := {x : V // x ≠ v}
      let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
      have hcard' : Fintype.card V' = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hle' : Fintype.card V' < n := by omega
      have hge2' : 2 ≤ Fintype.card V' := by omega
      have hcograph' : IsCograph G' := isCograph_induce hcograph _
      have hnotcompl' : ¬ (G')ᶜ.Connected := ih (Fintype.card V') hle' G' le_rfl hcograph' hvconn hge2'
      have hnotcompl_ind : ¬ (Gᶜ.induce {x : V | x ≠ v}).Connected := by
        intro hcc
        apply hnotcompl'
        have heq : (G')ᶜ = Gᶜ.induce {x : V | x ≠ v} := by
          ext a b
          simp only [G', compl_adj, induce_adj, ne_eq]
          rw [Subtype.ext_iff]
        rwa [heq]
      have hex_adj : ∃ x : V, G.Adj v x := by
        have : ∃ x : V, x ≠ v := by
          by_contra! hall
          have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
          omega
        obtain ⟨x, hxv⟩ := this
        obtain ⟨p⟩ := hconn v x
        cases p with
        | nil => exact absurd rfl hxv.symm
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨x, hvx⟩ := hex_adj
      let Hc : SimpleGraph V' := Gᶜ.induce {y : V | y ≠ v}
      let K := Hc.connectedComponentMk ⟨x, hvx.ne.symm⟩
      have hex_notK : ∃ y' : V', y' ∉ K.supp := by
        by_contra! hall
        apply hnotcompl_ind
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨x, hvx.ne.symm⟩⟩ }
        have ha : a ∈ K.supp := hall a
        have hb : b ∈ K.supp := hall b
        rw [ConnectedComponent.mem_supp_iff] at ha hb
        exact ConnectedComponent.exact (ha.trans hb.symm)
      obtain ⟨y', hy'⟩ := hex_notK
      let K' := Hc.connectedComponentMk y'
      have hKK' : K ≠ K' := by
        intro h
        apply hy'
        rw [ConnectedComponent.mem_supp_iff, h]
      have h_vc_in : ∀ C : Hc.ConnectedComponent, ∃ a : V', a ∈ C.supp ∧ Gᶜ.Adj v a.1 := by
        intro C
        by_contra! hno
        obtain ⟨z, hzC⟩ := C.exists_rep
        have hz : z ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hzC
        have hstay : ∀ {u w : V} (p : Gᶜ.Walk u w),
            (∃ u' : V', u' ∈ C.supp ∧ u'.1 = u) → ∃ w' : V', w' ∈ C.supp ∧ w'.1 = w := by
          intro u w p hu
          induction p with
          | nil => exact hu
          | @cons a b c hadj p ih_w =>
            apply ih_w
            obtain ⟨a', ha'C, rfl⟩ := hu
            have hbv : b ≠ v := by
              intro hbv
              subst hbv
              exact hno a' ha'C hadj.symm
            refine ⟨⟨b, hbv⟩, ?_, rfl⟩
            rw [ConnectedComponent.mem_supp_iff] at ha'C ⊢
            exact (ConnectedComponent.sound ⟨Walk.cons (show Hc.Adj a' ⟨b, hbv⟩ from hadj) .nil⟩).symm.trans ha'C
        obtain ⟨p⟩ := hcompl z.1 v
        obtain ⟨v', _, hv'⟩ := hstay p ⟨z, hz, rfl⟩
        exact v'.2 hv'
      obtain ⟨a, haK, hva⟩ := h_vc_in K
      obtain ⟨b, hbK', hvb⟩ := h_vc_in K'
      have hxK : (⟨x, hvx.ne.symm⟩ : V') ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff]
      have hKconn := connected_induce_component Hc K
      obtain ⟨q⟩ := hKconn ⟨a, haK⟩ ⟨⟨x, hvx.ne.symm⟩, hxK⟩
      obtain ⟨w, u, hwu_adj, hvw_not, hvu⟩ :=
        exists_adj_switch_of_walk q (P := fun z => G.Adj v z.1.1) hva.2 hvx
      have hwK : w.1 ∈ K.supp := w.2
      have huK : u.1 ∈ K.supp := u.2
      have hub_ne : u.1 ≠ b := by
        intro h
        apply hKK'
        rw [ConnectedComponent.mem_supp_iff] at huK hbK'
        rw [← huK, ← hbK', h]
      have hwb_ne : w.1 ≠ b := by
        intro h
        apply hKK'
        rw [ConnectedComponent.mem_supp_iff] at hwK hbK'
        rw [← hwK, ← hbK', h]
      have hub_adj : G.Adj u.1.1 b.1 := by
        by_contra hno
        have hHc : Hc.Adj u.1 b := ⟨fun h => hub_ne (Subtype.ext h), hno⟩
        apply hKK'
        rw [ConnectedComponent.mem_supp_iff] at huK hbK'
        rw [← huK, ← hbK']
        exact ConnectedComponent.sound ⟨Walk.cons hHc .nil⟩
      have hbw_adj : G.Adj b.1 w.1.1 := by
        by_contra hno
        have hHc : Hc.Adj b w.1 := ⟨fun h => hwb_ne (Subtype.ext h.symm), hno⟩
        apply hKK'
        rw [ConnectedComponent.mem_supp_iff] at hwK hbK'
        rw [← hwK, ← hbK']
        exact (ConnectedComponent.sound ⟨Walk.cons hHc .nil⟩).symm
      have huw_not : ¬ G.Adj u.1.1 w.1.1 := fun h => hwu_adj.2 h.symm
      have hvu_ne : v ≠ u.1.1 := hvu.ne
      have hvb_ne : v ≠ b.1 := hvb.ne
      have hvw_ne : v ≠ w.1.1 := w.1.2.symm
      have huw_ne : u.1.1 ≠ w.1.1 := fun h => hwu_adj.ne (Subtype.ext (Subtype.ext h.symm))
      exact hcograph ⟨v, u.1.1, b.1, w.1.1,
        hvu_ne, hvb_ne, hvw_ne,
        fun h => hub_ne (Subtype.ext h),
        huw_ne,
        fun h => hwb_ne (Subtype.ext h.symm),
        hvu, hub_adj, hbw_adj, hvb.2, hvw_not, huw_not⟩

end CographPrelim

/-! ## 2. Co-Component Decomposition and Lemma 1 -/

section CoComponents

/-- A co-component of `G` is the induced subgraph on a connected component of `Gᶜ`. -/
def coComp {V : Type*} (G : SimpleGraph V) (c : Gᶜ.ConnectedComponent) : SimpleGraph c.supp :=
  G.induce c.supp

/-- `q(H_c)` for a co-component `c` of `G`. -/
noncomputable def coCompQ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Gᶜ.ConnectedComponent) : ℕ :=
  letI := Classical.decPred (· ∈ c.supp)
  qVal (coComp G c)

/-- Sorted list of `q(H_c)` across all co-components of `G`. -/
noncomputable def sortedCoCompQs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : List ℕ :=
  open Classical in
  (Finset.univ.val.map (coCompQ G)).sort (· ≤ ·)

/-- Smallest co-component parameter `q₁(G) = q(H_{(1)})`. -/
noncomputable def q₁ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  (sortedCoCompQs G).getD 0 0

/-- Second-smallest co-component parameter `q₂(G) = q(H_{(2)})`. -/
noncomputable def q₂ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  (sortedCoCompQs G).getD 1 0

/-- Target damaged count `T(G) := q₁(G) + q₂(G)`. -/
noncomputable def targetQ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  q₁ G + q₂ G

lemma length_sortedCoCompQs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (sortedCoCompQs G).length = Nat.card Gᶜ.ConnectedComponent := by
  classical
  simp only [sortedCoCompQs, Multiset.length_sort, Multiset.card_map]
  rw [← Finset.card_def, Finset.card_univ, ← Nat.card_eq_fintype_card]

lemma q₁_le_q₂ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : 2 ≤ Nat.card Gᶜ.ConnectedComponent) :
    q₁ G ≤ q₂ G := by
  classical
  have hlen : 2 ≤ (sortedCoCompQs G).length := by
    rw [length_sortedCoCompQs]; exact ht
  have hsorted : (sortedCoCompQs G).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  match hl : sortedCoCompQs G with
  | a :: b :: rest =>
    simp only [q₁, q₂, hl, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl, List.pairwise_cons] at hsorted
    exact hsorted.1 b (by simp)
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen

lemma q₁_le_coCompQ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Gᶜ.ConnectedComponent) :
    q₁ G ≤ coCompQ G c := by
  classical
  have hmem : coCompQ G c ∈ sortedCoCompQs G := by
    rw [sortedCoCompQs, Multiset.mem_sort]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ c)
  have hsorted : (sortedCoCompQs G).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  match hl : sortedCoCompQs G with
  | [] => simp [hl] at hmem
  | a :: rest =>
    simp only [q₁, hl, List.getD_cons_zero]
    rw [hl] at hmem hsorted
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsorted).1 _ hrest

lemma q₁_add_q₂_le_coCompQ_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c₁ c₂ : Gᶜ.ConnectedComponent} (hne : c₁ ≠ c₂) :
    q₁ G + q₂ G ≤ coCompQ G c₁ + coCompQ G c₂ := by
  classical
  have hm_eq : (sortedCoCompQs G : Multiset ℕ) = Finset.univ.val.map (coCompQ G) := by
    simp only [sortedCoCompQs, Multiset.sort_eq]
  have hpair : c₁ ::ₘ {c₂} ≤ (Finset.univ.val : Multiset Gᶜ.ConnectedComponent) := by
    refine (Multiset.le_iff_count).mpr fun x => ?_
    by_cases hx1 : x = c₁
    · subst hx1
      simp [hne]
    · by_cases hx2 : x = c₂
      · subst hx2
        simp [hne.symm]
      · simp [hx1, hx2]
  have hmap : coCompQ G c₁ ::ₘ {coCompQ G c₂} ≤ (sortedCoCompQs G : Multiset ℕ) := by
    rw [hm_eq]
    simpa [Multiset.map_cons, Multiset.map_singleton] using Multiset.map_le_map hpair
  have hlen : 2 ≤ (sortedCoCompQs G).length := by
    have hcard : (coCompQ G c₁ ::ₘ {coCompQ G c₂}).card ≤ (sortedCoCompQs G : Multiset ℕ).card :=
      Multiset.card_le_card hmap
    simpa using hcard
  have hsorted : (sortedCoCompQs G).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  match hl : sortedCoCompQs G with
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen
  | a :: b :: rest =>
    simp only [q₁, q₂, hl, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl] at hsorted hmap
    have hmem1 : coCompQ G c₁ ∈ a :: b :: rest := by
      have : coCompQ G c₁ ∈ (a :: b :: rest : Multiset ℕ) :=
        Multiset.mem_of_le hmap (by simp)
      simpa using this
    have hmem2 : coCompQ G c₂ ∈ a :: b :: rest := by
      have : coCompQ G c₂ ∈ (a :: b :: rest : Multiset ℕ) :=
        Multiset.mem_of_le hmap (by simp)
      simpa using this
    have ha_le : ∀ z ∈ a :: b :: rest, a ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsorted).1 z hz'
    have hsorted_tail : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsorted).2
    have hb_le : ∀ z ∈ b :: rest, b ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsorted_tail).1 z hz'
    have hbc : b ≤ coCompQ G c₁ ∨ b ≤ coCompQ G c₂ := by
      by_contra! hboth
      have hf1 : ((coCompQ G c₁ ::ₘ {coCompQ G c₂}).filter (· < b)).card = 2 := by
        rw [Multiset.filter_cons_of_pos (p := (· < b)) _ hboth.1, Multiset.filter_singleton,
          if_pos hboth.2]
        simp
      have hf2 : (((a :: b :: rest : List ℕ) : Multiset ℕ).filter (· < b)).card ≤ 1 := by
        have htail0 : ((b :: rest : List ℕ).filter (· < b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          simpa using not_lt.mpr (hb_le z hz)
        have hlist : ((a :: b :: rest : List ℕ).filter (· < b)).length ≤ 1 := by
          rw [List.filter_cons]
          split_ifs <;> simp [htail0]
        simpa using hlist
      have hf_le := Multiset.card_le_card (Multiset.filter_le_filter (· < b) hmap)
      omega
    have h1 := ha_le _ hmem1
    have h2 := ha_le _ hmem2
    omega

lemma exists_coComp_pair_eq_q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : 2 ≤ Nat.card Gᶜ.ConnectedComponent) :
    ∃ c₁ c₂ : Gᶜ.ConnectedComponent, c₁ ≠ c₂ ∧ coCompQ G c₁ = q₁ G ∧ coCompQ G c₂ = q₂ G := by
  classical
  have hlen : 2 ≤ (sortedCoCompQs G).length := by
    rw [length_sortedCoCompQs]; exact ht
  have hm_eq : (sortedCoCompQs G : Multiset ℕ) = Finset.univ.val.map (coCompQ G) := by
    simp only [sortedCoCompQs, Multiset.sort_eq]
  match hl : sortedCoCompQs G with
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen
  | a :: b :: rest =>
    simp only [q₁, q₂, hl, List.getD_cons_zero, List.getD_cons_succ]
    rw [hl] at hm_eq
    have ha_mem : a ∈ Finset.univ.val.map (coCompQ G) := by
      rw [← hm_eq]; simp
    obtain ⟨c₁, hc₁_univ, hc₁_eq⟩ := Multiset.mem_map.mp ha_mem
    have hsplit : (Finset.univ.val : Multiset Gᶜ.ConnectedComponent) = c₁ ::ₘ Finset.univ.val.erase c₁ :=
      (Multiset.cons_erase hc₁_univ).symm
    have hmap_erase : ((b :: rest : List ℕ) : Multiset ℕ) = (Finset.univ.val.erase c₁).map (coCompQ G) := by
      have h1 : (a ::ₘ ((b :: rest : List ℕ) : Multiset ℕ)) = coCompQ G c₁ ::ₘ (Finset.univ.val.erase c₁).map (coCompQ G) := by
        calc (a ::ₘ ((b :: rest : List ℕ) : Multiset ℕ))
            = ↑(a :: b :: rest) := rfl
          _ = Finset.univ.val.map (coCompQ G) := hm_eq
          _ = (c₁ ::ₘ Finset.univ.val.erase c₁).map (coCompQ G) := by rw [← hsplit]
          _ = coCompQ G c₁ ::ₘ (Finset.univ.val.erase c₁).map (coCompQ G) := Multiset.map_cons _ _ _
      rw [hc₁_eq] at h1
      exact (Multiset.cons_inj_right a).mp h1
    have hb_mem : b ∈ (Finset.univ.val.erase c₁).map (coCompQ G) := by
      rw [← hmap_erase]; simp
    obtain ⟨c₂, hc₂_erase, hc₂_eq⟩ := Multiset.mem_map.mp hb_mem
    have hc₂_ne : c₂ ≠ c₁ := Finset.ne_of_mem_erase hc₂_erase
    exact ⟨c₁, c₂, hc₂_ne.symm, hc₁_eq, hc₂_eq⟩

/-! ### Lemma 1: Co-component structure and geodesics -/

section Lemma1

lemma lemma1_adj_of_ne_coComp {V : Type*} (G : SimpleGraph V)
    {c₁ c₂ : Gᶜ.ConnectedComponent} (hne : c₁ ≠ c₂)
    {u v : V} (hu : u ∈ c₁.supp) (hv : v ∈ c₂.supp) :
    G.Adj u v := by
  have huv_ne : u ≠ v := by
    intro heq
    apply hne
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    rw [← hu, ← hv, heq]
  by_contra hnot
  have hcomp : Gᶜ.Adj u v := ⟨huv_ne, hnot⟩
  apply hne
  rw [ConnectedComponent.mem_supp_iff] at hu hv
  rw [← hu, ← hv]
  exact ConnectedComponent.sound ⟨Walk.cons hcomp .nil⟩

lemma lemma1_not_compl_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G) :
    ¬ Gᶜ.Connected := by
  have : Nonempty V := hconn.nonempty
  have hge2 : 2 ≤ Fintype.card V := two_le_card_of_universalFree G huf
  exact cograph_compl_not_connected (Fintype.card V) G le_rfl hcog hconn hge2

lemma lemma1_two_le_coComp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G) :
    2 ≤ Nat.card Gᶜ.ConnectedComponent := by
  classical
  have hnot := lemma1_not_compl_connected G hcog hconn huf
  have hneV : Nonempty V := hconn.nonempty
  have : Nonempty Gᶜ.ConnectedComponent := ⟨Gᶜ.connectedComponentMk (Classical.arbitrary V)⟩
  by_contra! hlt
  rw [Nat.card_eq_fintype_card] at hlt
  have hsub : Subsingleton Gᶜ.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply hnot
  refine { preconnected := fun u v => ?_, nonempty := hneV }
  exact ConnectedComponent.exact (Subsingleton.elim (Gᶜ.connectedComponentMk u) (Gᶜ.connectedComponentMk v))

lemma lemma1_coComp_disconnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (c : Gᶜ.ConnectedComponent) :
    ¬ (coComp G c).Connected := by
  classical
  have ht := lemma1_two_le_coComp G hcog hconn huf
  intro hcc
  by_cases h1 : Fintype.card c.supp ≤ 1
  · obtain ⟨v, hv⟩ := c.exists_rep
    have hv_supp : v ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
    apply huf v
    intro w hvw
    have hw_not : w ∉ c.supp := by
      intro hw_supp
      have hsub : Subsingleton c.supp := Fintype.card_le_one_iff_subsingleton.mp h1
      have heq : (⟨v, hv_supp⟩ : c.supp) = ⟨w, hw_supp⟩ := Subsingleton.elim _ _
      exact hvw (congrArg Subtype.val heq)
    have hc_ne : c ≠ Gᶜ.connectedComponentMk w := by
      intro heq
      apply hw_not
      rw [ConnectedComponent.mem_supp_iff, heq]
    exact lemma1_adj_of_ne_coComp G hc_ne hv_supp (by rw [ConnectedComponent.mem_supp_iff])
  · have hge2 : 2 ≤ Fintype.card c.supp := by omega
    have hcog_c : IsCograph (coComp G c) := isCograph_induce hcog c.supp
    have hnot_compl_c : ¬ (coComp G c)ᶜ.Connected :=
      cograph_compl_not_connected (Fintype.card c.supp) (coComp G c) le_rfl hcog_c hcc hge2
    have hcomp_conn : (Gᶜ.induce c.supp).Connected := connected_induce_component Gᶜ c
    have heq : (coComp G c)ᶜ = Gᶜ.induce c.supp := by
      ext a b
      simp only [coComp, compl_adj, induce_adj, ne_eq]
      rw [Subtype.ext_iff]
    exact hnot_compl_c (heq ▸ hcomp_conn)

lemma lemma1_coComp_card_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (c : Gᶜ.ConnectedComponent) :
    letI := Classical.decPred (· ∈ c.supp)
    2 ≤ Fintype.card c.supp := by
  classical
  have hdisc := lemma1_coComp_disconnected G hcog hconn huf c
  obtain ⟨v, hv⟩ := c.exists_rep
  have hv_supp : v ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
  have hneC : Nonempty c.supp := ⟨⟨v, hv_supp⟩⟩
  by_contra! hlt
  have hsub : Subsingleton c.supp := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply hdisc
  refine { preconnected := fun a b => ?_, nonempty := hneC }
  rw [Subsingleton.elim a b]

lemma lemma1_coComp_universalFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (c : Gᶜ.ConnectedComponent) :
    UniversalFree (coComp G c) := by
  have hdisc := lemma1_coComp_disconnected G hcog hconn huf c
  intro v hv
  apply hdisc
  refine { preconnected := fun a b => ?_, nonempty := ⟨v⟩ }
  by_cases ha : a = v
  · subst ha
    by_cases hb : b = a
    · subst hb; rfl
    · exact ⟨Walk.cons (hv (Ne.symm hb)) .nil⟩
  · by_cases hb : b = v
    · subst hb
      exact ⟨Walk.cons (hv (Ne.symm ha)).symm .nil⟩
    · exact ⟨Walk.cons (hv (Ne.symm ha)).symm (Walk.cons (hv (Ne.symm hb)) .nil)⟩

lemma lemma1_coComp_q_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (c : Gᶜ.ConnectedComponent) :
    1 ≤ coCompQ G c := by
  classical
  obtain ⟨v, hv⟩ := c.exists_rep
  have hv_supp : v ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
  have : Nonempty c.supp := ⟨⟨v, hv_supp⟩⟩
  exact one_le_qVal_of_universalFree (coComp G c) (lemma1_coComp_universalFree G hcog hconn huf c)

lemma lemma1_dist_eq_one_iff {V : Type*} (G : SimpleGraph V) (z s : V) :
    G.dist z s = 1 ↔ G.Adj z s :=
  dist_eq_one_iff_adj

lemma lemma1_dist_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    {z s : V} (hne : z ≠ s) (hnadj : ¬ G.Adj z s) :
    Gᶜ.connectedComponentMk z = Gᶜ.connectedComponentMk s ∧ G.dist z s = 2 := by
  classical
  have hcomp : Gᶜ.connectedComponentMk z = Gᶜ.connectedComponentMk s :=
    ConnectedComponent.sound ⟨Walk.cons ⟨hne, hnadj⟩ .nil⟩
  refine ⟨hcomp, ?_⟩
  let c := Gᶜ.connectedComponentMk z
  have ht := lemma1_two_le_coComp G hcog hconn huf
  have hex : ∃ c' : Gᶜ.ConnectedComponent, c' ≠ c := by
    by_contra! hall
    have : Nat.card Gᶜ.ConnectedComponent ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
    omega
  obtain ⟨c', hc'⟩ := hex
  obtain ⟨w, hw⟩ := c'.exists_rep
  have hw_supp : w ∈ c'.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hw
  have hz_supp : z ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff]
  have hs_supp : s ∈ c.supp := by simp only [c, ConnectedComponent.mem_supp_iff, hcomp]
  have hzw : G.Adj z w := lemma1_adj_of_ne_coComp G hc'.symm hz_supp hw_supp
  have hws : G.Adj w s := lemma1_adj_of_ne_coComp G hc' hw_supp hs_supp
  have hle : G.dist z s ≤ 2 :=
    (dist_le (Walk.cons hzw (Walk.cons hws .nil))).trans_eq (by simp)
  have hgt : 1 < G.dist z s := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

end Lemma1

end CoComponents

/-! ## 3. Exact Pre-Damaged Zombie Damage Game and Soundness -/

section Game

/-- Legal zombie move: adjacent and strictly closer to `s` by 1. -/
def LegalZMove {V : Type*} (G : SimpleGraph V) (z s z' : V) : Prop :=
  G.Adj z z' ∧ G.dist z' s + 1 = G.dist z s

/-- Legal survivor move: stay at `s` or move to a neighbor of `s`. -/
def LegalSMove {V : Type*} (G : SimpleGraph V) (s s' : V) : Prop :=
  s' = s ∨ G.Adj s s'

lemma exists_zombie_step {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {z s : V} (hne : z ≠ s) :
    ∃ z' : V, LegalZMove G z s z' := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist z s
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z' _ hadj q =>
    refine ⟨z', hadj, ?_⟩
    have h1 : G.dist z' s ≤ q.length := dist_le q
    have h2 : G.dist z s ≤ G.dist z z' + G.dist z' s := hconn.dist_triangle
    have h3 : G.dist z z' = 1 := dist_eq_one_iff_adj.mpr hadj
    have h4 : G.dist z s = q.length + 1 := hp.symm
    omega

lemma lemma1_legalZMove_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    {z s z' : V} (hne : z ≠ s) (hnadj : ¬ G.Adj z s) :
    LegalZMove G z s z' ↔ G.Adj z z' ∧ G.Adj z' s := by
  have hd : G.dist z s = 2 := (lemma1_dist_eq_two G hcog hconn huf hne hnadj).2
  simp only [LegalZMove, hd]
  constructor
  · rintro ⟨hadj, hdist⟩
    refine ⟨hadj, dist_eq_one_iff_adj.mp (by omega)⟩
  · rintro ⟨hadj1, hadj2⟩
    refine ⟨hadj1, ?_⟩
    rw [dist_eq_one_iff_adj.mpr hadj2]

/-- History-dependent zombie strategy. -/
def ZombieStrat (V : Type*) := Finset V → V → V → List (V × V) → V

/-- History-dependent survivor strategy. -/
def SurvivorStrat (V : Type*) := Finset V → V → V → V → List (V × V) → V

/-- Validity of a zombie strategy: whenever `z ≠ s`, chooses a legal geodesic move. -/
def IsValidZombieStrat {V : Type*} (G : SimpleGraph V) (τ : ZombieStrat V) : Prop :=
  ∀ D z s hist, z ≠ s → LegalZMove G z s (τ D z s hist)

/-- Validity of a survivor strategy: always chooses a move in `N_G[s]`. -/
def IsValidSurvivorStrat {V : Type*} (G : SimpleGraph V) (σ : SurvivorStrat V) : Prop :=
  ∀ D z s z' hist, LegalSMove G s (σ D z s z' hist)

/-- A survivor strategy is non-self-capturing if it never steps onto `z'`. -/
def IsNonSelfCapturingStrat {V : Type*} (σ : SurvivorStrat V) : Prop :=
  ∀ D z s z' hist, z' ≠ s → σ D z s z' hist ≠ z'

/-- Full game state during play. -/
structure GameState (V : Type*) where
  damaged : Finset V
  zPos : V
  sPos : V
  hist : List (V × V)

/-- Single round of the zombie damage game. -/
def stepGame {V : Type*} [DecidableEq V]
    (σ : SurvivorStrat V) (τ : ZombieStrat V) (st : GameState V) : GameState V :=
  if st.zPos = st.sPos then st
  else
    let z' := τ st.damaged st.zPos st.sPos st.hist
    if z' = st.sPos then { st with zPos := z' }
    else
      let s' := σ st.damaged st.zPos st.sPos z' st.hist
      ⟨insert st.sPos st.damaged, z', s', (z', s') :: st.hist⟩

/-- Iterated game state starting from an explicit initial `GameState`. -/
def runGameFrom {V : Type*} [DecidableEq V]
    (σ : SurvivorStrat V) (τ : ZombieStrat V) (st : GameState V) : ℕ → GameState V
  | 0 => st
  | n + 1 => runGameFrom σ τ (stepGame σ τ st) n

/-- Iterated game state from `(D, z₀, s₀)` after `n` rounds. -/
def runGame {V : Type*} [DecidableEq V]
    (σ : SurvivorStrat V) (τ : ZombieStrat V) (D : Finset V) (z₀ s₀ : V) (n : ℕ) : GameState V :=
  runGameFrom σ τ ⟨D, z₀, s₀, [(z₀, s₀)]⟩ n

/-- The survivor can guarantee at least `k` total damaged vertices from `(D, z₀, s₀)`. -/
def SurvivorCanWin {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (z₀ s₀ : V) (k : ℕ) : Prop :=
  ∃ σ : SurvivorStrat V, IsValidSurvivorStrat G σ ∧
    ∀ τ : ZombieStrat V, IsValidZombieStrat G τ →
      ∃ N : ℕ, k ≤ (runGame σ τ D z₀ s₀ N).damaged.card

/-- The zombie damage number `zdmg(G)` as the minimax value over initial placements. -/
noncomputable def zdmg {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∀ z₀ : V, ∃ s₀ : V, SurvivorCanWin G ∅ z₀ s₀ k }

lemma zdmg_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    BddAbove { k : ℕ | ∀ z₀ : V, ∃ s₀ : V, SurvivorCanWin G ∅ z₀ s₀ k } := by
  classical
  refine ⟨Fintype.card V, fun k hk => ?_⟩
  obtain ⟨z₀⟩ := hconn.nonempty
  obtain ⟨s₀, σ, _, hσ⟩ := hk z₀
  let τ : ZombieStrat V := fun _ z s _ =>
    if h : z ≠ s then Classical.choose (exists_zombie_step hconn h) else z
  have hτ : IsValidZombieStrat G τ := by
    intro D z s hist hne
    dsimp [τ]
    rw [dif_pos hne]
    exact Classical.choose_spec (exists_zombie_step hconn hne)
  obtain ⟨N, hN⟩ := hσ τ hτ
  exact hN.trans (Finset.card_le_univ _)

/-- Inductive finite-horizon characterization of survivor winning positions (with non-self-capture). -/
inductive SurvivorCanForce {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → V → V → ℕ → Prop
  | base {D : Finset V} {z s : V} {k : ℕ} (hk : k ≤ D.card) :
      SurvivorCanForce G D z s k
  | step {D : Finset V} {z s : V} {k : ℕ} (hne : z ≠ s) (nextS : V → V)
      (hcap : ∀ z' : V, LegalZMove G z s z' → z' ≠ s)
      (hmv : ∀ z' : V, LegalZMove G z s z' → LegalSMove G s (nextS z') ∧ nextS z' ≠ z')
      (hcont : ∀ z' : V, LegalZMove G z s z' → SurvivorCanForce G (insert s D) z' (nextS z') k) :
      SurvivorCanForce G D z s k

lemma SurvivorCanForce.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {z s : V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : SurvivorCanForce G D z s k₂) :
    SurvivorCanForce G D z s k₁ := by
  induction h with
  | base hk => exact .base (hle.trans hk)
  | step hne nextS hcap hmv _ ih =>
    exact .step hne nextS hcap hmv (fun z' hz' => ih z' hz' hle)

/-- Step-bounded version of `SurvivorCanForce` used to extract a positional winning strategy. -/
private inductive SurvivorCanForceIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ℕ → Finset V → V → V → ℕ → Prop
  | base {n : ℕ} {D : Finset V} {z s : V} {k : ℕ} (hk : k ≤ D.card) :
      SurvivorCanForceIn G n D z s k
  | step {n : ℕ} {D : Finset V} {z s : V} {k : ℕ} (hne : z ≠ s) (nextS : V → V)
      (hcap : ∀ z' : V, LegalZMove G z s z' → z' ≠ s)
      (hmv : ∀ z' : V, LegalZMove G z s z' → LegalSMove G s (nextS z') ∧ nextS z' ≠ z')
      (hcont : ∀ z' : V, LegalZMove G z s z' → SurvivorCanForceIn G n (insert s D) z' (nextS z') k) :
      SurvivorCanForceIn G (n + 1) D z s k

private lemma SurvivorCanForceIn.mono_steps {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {D : Finset V} {z s : V} {k : ℕ}
    (h : SurvivorCanForceIn G n₁ D z s k) :
    SurvivorCanForceIn G n₂ D z s k := by
  induction h generalizing n₂ with
  | base hk => exact .base hk
  | step hne nextS hcap hmv _ ih =>
    cases n₂ with
    | zero => omega
    | succ m₂ => exact .step hne nextS hcap hmv (fun z' hz' => ih z' hz' (by omega))

private lemma SurvivorCanForce.exists_in {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {z s : V} {k : ℕ} (h : SurvivorCanForce G D z s k) :
    ∃ n : ℕ, SurvivorCanForceIn G n D z s k := by
  classical
  induction h with
  | base hk => exact ⟨0, .base hk⟩
  | step hne nextS hcap hmv _ ih =>
    let f : V → ℕ := fun z' =>
      if hz' : LegalZMove G _ _ z' then Classical.choose (ih z' hz') else 0
    let N : ℕ := Finset.univ.sup f
    refine ⟨N + 1, .step hne nextS hcap hmv fun z' hz' => ?_⟩
    have hle : f z' ≤ N := Finset.le_sup (Finset.mem_univ z')
    have hspec := Classical.choose_spec (ih z' hz')
    dsimp [f] at hle
    rw [dif_pos hz'] at hle
    exact hspec.mono_steps hle

theorem SurvivorCanForce.to_survivorCanWin {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {z₀ s₀ : V} {k : ℕ} (h : SurvivorCanForce G D z₀ s₀ k) :
    SurvivorCanWin G D z₀ s₀ k := by
  classical
  let rank : Finset V → V → V → ℕ := fun D z s =>
    if hex : ∃ n : ℕ, SurvivorCanForceIn G n D z s k then Nat.find hex else 0
  let σ : SurvivorStrat V := fun D z s z' _ =>
    if hEX : ∃ s' : V, LegalSMove G s s' ∧ s' ≠ z' ∧
        SurvivorCanForceIn G (rank D z s - 1) (insert s D) z' s' k
    then Classical.choose hEX
    else s
  have hvalid : IsValidSurvivorStrat G σ := by
    intro D z s z' hist
    dsimp [σ]
    split_ifs with hEX
    · exact (Classical.choose_spec hEX).1
    · exact Or.inl rfl
  refine ⟨σ, hvalid, fun τ hτ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h.exists_in
  suffices hgen : ∀ (m : ℕ) (D' : Finset V) (z' s' : V) (hist : List (V × V)),
      SurvivorCanForceIn G m D' z' s' k →
      ∃ N : ℕ, k ≤ (runGameFrom σ τ ⟨D', z', s', hist⟩ N).damaged.card by
    exact hgen n₀ D z₀ s₀ [(z₀, s₀)] hn₀
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D' z' s' hist hm
    by_cases hwin : k ≤ D'.card
    · exact ⟨0, hwin⟩
    · have hex : ∃ n : ℕ, SurvivorCanForceIn G n D' z' s' k := ⟨m, hm⟩
      have hr_le : rank D' z' s' ≤ m := by
        dsimp [rank]
        rw [dif_pos hex]
        exact Nat.find_min' hex hm
      have hr_spec : SurvivorCanForceIn G (rank D' z' s') D' z' s' k := by
        dsimp [rank]
        rw [dif_pos hex]
        exact Nat.find_spec hex
      cases hcases : rank D' z' s' with
      | zero =>
        rw [hcases] at hr_spec
        cases hr_spec with
        | base hk => exact absurd hk hwin
      | succ r =>
        rw [hcases] at hr_spec
        cases hr_spec with
        | base hk => exact absurd hk hwin
        | step hne nextS hcap hmv hcont =>
          have hz_legal : LegalZMove G z' s' (τ D' z' s' hist) := hτ D' z' s' hist hne
          have hz'ne : τ D' z' s' hist ≠ s' := hcap _ hz_legal
          have hmv' := hmv _ hz_legal
          have hcont' := hcont _ hz_legal
          have hEX : ∃ s_w : V, LegalSMove G s' s_w ∧ s_w ≠ τ D' z' s' hist ∧
              SurvivorCanForceIn G (rank D' z' s' - 1) (insert s' D') (τ D' z' s' hist) s_w k := by
            rw [hcases]
            exact ⟨nextS (τ D' z' s' hist), hmv'.1, hmv'.2, hcont'⟩
          have hchoose := Classical.choose_spec hEX
          have hσ_eq : σ D' z' s' (τ D' z' s' hist) hist = Classical.choose hEX := by
            dsimp [σ]
            rw [dif_pos hEX]
          have hr_lt : rank D' z' s' - 1 < m := by omega
          obtain ⟨N, hN⟩ := ih (rank D' z' s' - 1) hr_lt (insert s' D') (τ D' z' s' hist)
            (σ D' z' s' (τ D' z' s' hist) hist)
            ((τ D' z' s' hist, σ D' z' s' (τ D' z' s' hist) hist) :: hist)
            (hσ_eq ▸ hchoose.2.2)
          refine ⟨N + 1, ?_⟩
          simpa [runGameFrom, stepGame, hne, hz'ne] using hN

end Game

/-! ## 4. Lemma 2: Upper Bound (`zdmg G ≤ q₁ G + q₂ G`) -/

section Lemma2

lemma zdmg_le_of_zombie_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (hcap : ∃ z₀ : V, ∃ τ : ZombieStrat V, IsValidZombieStrat G τ ∧
      ∀ (s₀ : V) (σ : SurvivorStrat V), IsValidSurvivorStrat G σ →
        ∀ N : ℕ, (runGame σ τ ∅ z₀ s₀ N).damaged.card ≤ k) :
    zdmg G ≤ k := by
  obtain ⟨z₀, τ, hτ, hbound⟩ := hcap
  have hne : ({ m : ℕ | ∀ z : V, ∃ s : V, SurvivorCanWin G ∅ z s m }).Nonempty := by
    refine ⟨0, fun z => ⟨z, fun _ _ s _ _ => s, fun _ _ _ _ _ => Or.inl rfl, fun _ _ => ⟨0, by simp⟩⟩⟩
  refine csSup_le hne fun m hm => ?_
  obtain ⟨s₀, σ, hσ, hwin⟩ := hm z₀
  obtain ⟨N, hN⟩ := hwin τ hτ
  exact hN.trans (hbound s₀ σ hσ N)

/-- **Lemma 2 (Upper bound; Proposition 9 of Davila).**
For any connected universal-free cograph `G`, `zdmg G ≤ q₁ G + q₂ G`. -/
theorem zdmg_le_q1_add_q2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G) :
    zdmg G ≤ q₁ G + q₂ G := by
  classical
  have ht := lemma1_two_le_coComp G hcog hconn huf
  obtain ⟨c₁, c₂, hc_ne, hq1, hq2⟩ := exists_coComp_pair_eq_q G ht
  have hx1_ex : ∃ x₁ : c₁.supp, (Finset.univ \ closedNhd (coComp G c₁) x₁).card = coCompQ G c₁ := by
    obtain ⟨v, hv⟩ := c₁.exists_rep
    have hv_supp : v ∈ c₁.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
    have : Nonempty c₁.supp := ⟨⟨v, hv_supp⟩⟩
    exact exists_vertex_card_sdiff_closedNhd_eq_qVal (coComp G c₁)
  have hx2_ex : ∃ x₂ : c₂.supp, (Finset.univ \ closedNhd (coComp G c₂) x₂).card = coCompQ G c₂ := by
    obtain ⟨v, hv⟩ := c₂.exists_rep
    have hv_supp : v ∈ c₂.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
    have : Nonempty c₂.supp := ⟨⟨v, hv_supp⟩⟩
    exact exists_vertex_card_sdiff_closedNhd_eq_qVal (coComp G c₂)
  obtain ⟨x₁, hx1⟩ := hx1_ex
  obtain ⟨x₂, hx2⟩ := hx2_ex
  let S₁ : Finset c₁.supp := Finset.univ \ closedNhd (coComp G c₁) x₁
  let S₂ : Finset c₂.supp := Finset.univ \ closedNhd (coComp G c₂) x₂
  let U₁ : Finset V := S₁.image Subtype.val
  let U₂ : Finset V := S₂.image Subtype.val
  let U : Finset V := U₁ ∪ U₂
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    rintro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨b, _, hab⟩
    apply hc_ne
    have ha : a.1 ∈ c₁.supp := a.2
    have hb : b.1 ∈ c₂.supp := b.2
    rw [ConnectedComponent.mem_supp_iff] at ha hb
    rw [← ha, ← hb, hab]
  have hU_card : U.card = q₁ G + q₂ G := by
    rw [Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hx1, hx2, hq1, hq2]
  have hx12_adj : G.Adj x₁.1 x₂.1 := lemma1_adj_of_ne_coComp G hc_ne x₁.2 x₂.2
  let τ : ZombieStrat V := fun _ z s _ =>
    if z = x₁.1 then if G.Adj x₁.1 s then s else x₂.1
    else if z = x₂.1 then if G.Adj x₂.1 s then s else x₁.1
    else if h : z ≠ s then Classical.choose (exists_zombie_step hconn h) else z
  have hτ : IsValidZombieStrat G τ := by
    intro D z s hist hne
    dsimp [τ]
    split_ifs with hz1 hadj1 hz2 hadj2
    · subst hz1
      exact ⟨hadj1, by simp [dist_eq_one_iff_adj.mpr hadj1]⟩
    · subst hz1
      have hs_supp : s ∈ c₁.supp := by
        by_contra hnot
        have hs_ne : Gᶜ.connectedComponentMk s ≠ c₁ := by
          intro h; apply hnot; rw [ConnectedComponent.mem_supp_iff, h]
        have hcomp_s : s ∈ (Gᶜ.connectedComponentMk s).supp := by rw [ConnectedComponent.mem_supp_iff]
        exact hadj1 (lemma1_adj_of_ne_coComp G hs_ne.symm x₁.2 hcomp_s)
      have hsx2 : G.Adj x₂.1 s := lemma1_adj_of_ne_coComp G hc_ne.symm x₂.2 hs_supp
      have hdist1 : G.dist x₁.1 s = 2 :=
        (lemma1_dist_eq_two G hcog hconn huf hne hadj1).2
      dsimp [LegalZMove]
      rw [hdist1, dist_eq_one_iff_adj.mpr hsx2]
      exact ⟨hx12_adj, rfl⟩
    · subst hz2
      exact ⟨hadj2, by simp [dist_eq_one_iff_adj.mpr hadj2]⟩
    · subst hz2
      have hs_supp : s ∈ c₂.supp := by
        by_contra hnot
        have hs_ne : Gᶜ.connectedComponentMk s ≠ c₂ := by
          intro h; apply hnot; rw [ConnectedComponent.mem_supp_iff, h]
        have hcomp_s : s ∈ (Gᶜ.connectedComponentMk s).supp := by rw [ConnectedComponent.mem_supp_iff]
        exact hadj2 (lemma1_adj_of_ne_coComp G hs_ne.symm x₂.2 hcomp_s)
      have hsx1 : G.Adj x₁.1 s := lemma1_adj_of_ne_coComp G hc_ne x₁.2 hs_supp
      have hdist2 : G.dist x₂.1 s = 2 :=
        (lemma1_dist_eq_two G hcog hconn huf hne hadj2).2
      dsimp [LegalZMove]
      rw [hdist2, dist_eq_one_iff_adj.mpr hsx1]
      exact ⟨hx12_adj.symm, rfl⟩
    · exact Classical.choose_spec (exists_zombie_step hconn hne)
  refine zdmg_le_of_zombie_cap G (q₁ G + q₂ G) ⟨x₁.1, τ, hτ, fun s₀ σ _ N => ?_⟩
  suffices hinv : (runGame σ τ ∅ x₁.1 s₀ N).damaged ⊆ U ∧
      ((runGame σ τ ∅ x₁.1 s₀ N).zPos = (runGame σ τ ∅ x₁.1 s₀ N).sPos ∨
       (runGame σ τ ∅ x₁.1 s₀ N).zPos = x₁.1 ∨
       (runGame σ τ ∅ x₁.1 s₀ N).zPos = x₂.1) by
    exact (Finset.card_le_card hinv.1).trans_eq hU_card
  induction N with
  | zero =>
    simp [runGame, runGameFrom]
  | succ n ih =>
    have hrun : runGame σ τ ∅ x₁.1 s₀ (n + 1) = stepGame σ τ (runGame σ τ ∅ x₁.1 s₀ n) := by
      clear ih
      suffices h : ∀ st : GameState V, runGameFrom σ τ st (n + 1) = stepGame σ τ (runGameFrom σ τ st n) from
        h _
      intro st
      induction n generalizing st with
      | zero => rfl
      | succ k ihk => exact ihk (stepGame σ τ st)
    rw [hrun]
    set st := runGame σ τ ∅ x₁.1 s₀ n
    obtain ⟨hsub, hpos⟩ := ih
    by_cases hcap : st.zPos = st.sPos
    · simp only [stepGame, if_pos hcap]
      exact ⟨hsub, Or.inl hcap⟩
    · rcases hpos with hcap' | hz1 | hz2
      · exact absurd hcap' hcap
      · have hne1 : x₁.1 ≠ st.sPos := hz1 ▸ hcap
        by_cases hadj1 : G.Adj x₁.1 st.sPos
        · have hτ_eq : τ st.damaged st.zPos st.sPos st.hist = st.sPos := by
            simp [τ, hz1, hadj1]
          simp [stepGame, hcap, hτ_eq, hsub]
        · have hτ_eq : τ st.damaged st.zPos st.sPos st.hist = x₂.1 := by
            simp [τ, hz1, hadj1]
          have hs_mem_U1 : st.sPos ∈ U₁ := by
            have hs_supp : st.sPos ∈ c₁.supp := by
              by_contra hnot
              have hs_ne : Gᶜ.connectedComponentMk st.sPos ≠ c₁ := by
                intro h; apply hnot; rw [ConnectedComponent.mem_supp_iff, h]
              have hcomp_s : st.sPos ∈ (Gᶜ.connectedComponentMk st.sPos).supp := by
                rw [ConnectedComponent.mem_supp_iff]
              exact hadj1 (lemma1_adj_of_ne_coComp G hs_ne.symm x₁.2 hcomp_s)
            refine Finset.mem_image.mpr ⟨⟨st.sPos, hs_supp⟩, ?_, rfl⟩
            rw [Finset.mem_sdiff, mem_closedNhd_iff]
            refine ⟨Finset.mem_univ _, ?_⟩
            rintro (heq | hadj_c)
            · exact hne1 (congrArg Subtype.val heq).symm
            · exact hadj1 hadj_c
          by_cases hx2s : x₂.1 = st.sPos
          · simp [stepGame, hcap, hτ_eq, hx2s, hsub]
          · simp only [stepGame, if_neg hcap, hτ_eq, if_neg hx2s]
            exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left U₂ hs_mem_U1, hsub⟩,
              by simp⟩
      · have hne2 : x₂.1 ≠ st.sPos := hz2 ▸ hcap
        have hx21_ne : x₂.1 ≠ x₁.1 := fun h => hc_ne (by
            have h1 := x₁.2; have h2 := x₂.2
            rw [ConnectedComponent.mem_supp_iff] at h1 h2
            rw [← h1, ← h2, h])
        by_cases hadj2 : G.Adj x₂.1 st.sPos
        · have hτ_eq : τ st.damaged st.zPos st.sPos st.hist = st.sPos := by
            simp [τ, hz2, hx21_ne, hadj2]
          simp [stepGame, hcap, hτ_eq, hsub]
        · have hτ_eq : τ st.damaged st.zPos st.sPos st.hist = x₁.1 := by
            simp [τ, hz2, hx21_ne, hadj2]
          have hs_mem_U2 : st.sPos ∈ U₂ := by
            have hs_supp : st.sPos ∈ c₂.supp := by
              by_contra hnot
              have hs_ne : Gᶜ.connectedComponentMk st.sPos ≠ c₂ := by
                intro h; apply hnot; rw [ConnectedComponent.mem_supp_iff, h]
              have hcomp_s : st.sPos ∈ (Gᶜ.connectedComponentMk st.sPos).supp := by
                rw [ConnectedComponent.mem_supp_iff]
              exact hadj2 (lemma1_adj_of_ne_coComp G hs_ne.symm x₂.2 hcomp_s)
            refine Finset.mem_image.mpr ⟨⟨st.sPos, hs_supp⟩, ?_, rfl⟩
            rw [Finset.mem_sdiff, mem_closedNhd_iff]
            refine ⟨Finset.mem_univ _, ?_⟩
            rintro (heq | hadj_c)
            · exact hne2 (congrArg Subtype.val heq).symm
            · exact hadj2 hadj_c
          by_cases hx1s : x₁.1 = st.sPos
          · simp [stepGame, hcap, hτ_eq, hx1s, hsub]
          · simp only [stepGame, if_neg hcap, hτ_eq, if_neg hx1s]
            exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right U₁ hs_mem_U2, hsub⟩,
              by simp⟩

end Lemma2

/-! ## 5. Lemmas 3 and 4: Component Degree Bound and Induced Sub-Game -/

section Lemmas34

lemma lemma3_R_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hdisc : ¬ H.Connected) (K : H.ConnectedComponent) :
    letI := Classical.decPred (· ∈ K.supp)
    1 ≤ (Finset.univ.filter (fun w : W => w ∉ K.supp)).card := by
  classical
  obtain ⟨z, hz⟩ := K.exists_rep
  have hz_supp : z ∈ K.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hz
  have hex : ∃ w : W, w ∉ K.supp := by
    by_contra! hall
    apply hdisc
    refine { preconnected := fun a b => ?_, nonempty := ⟨z⟩ }
    have ha := hall a; have hb := hall b
    rw [ConnectedComponent.mem_supp_iff] at ha hb
    exact ConnectedComponent.exact (ha.trans hb.symm)
  obtain ⟨w, hw⟩ := hex
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

lemma lemma3_universal {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (K : H.ConnectedComponent)
    (huni : ∃ v : K.supp, (H.induce K.supp).IsUniversal v) :
    letI := Classical.decPred (· ∈ K.supp)
    qVal H ≤ (Finset.univ.filter (fun w : W => w ∉ K.supp)).card := by
  classical
  obtain ⟨v, hv⟩ := huni
  have hsub : Finset.univ \ closedNhd H v.1 ⊆ Finset.univ.filter (fun w : W => w ∉ K.supp) := by
    intro w hw
    rw [Finset.mem_sdiff, mem_closedNhd_iff] at hw
    push Not at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, fun hwK => ?_⟩
    have hne : v ≠ ⟨w, hwK⟩ := fun heq => hw.2.1 (congrArg Subtype.val heq).symm
    exact hw.2.2 (hv hne)
  exact (qVal_le_card_sdiff_closedNhd H v.1).trans (Finset.card_le_card hsub)

lemma lemma3_universalFree {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hcog : IsCograph H)
    (K : H.ConnectedComponent) (huf : UniversalFree (H.induce K.supp)) :
    letI := Classical.decPred (· ∈ K.supp)
    (H.induce K.supp).Connected ∧ IsCograph (H.induce K.supp) ∧
    qVal H ≤ (Finset.univ.filter (fun w : W => w ∉ K.supp)).card + q₁ (H.induce K.supp) := by
  classical
  have hCconn : (H.induce K.supp).Connected := connected_induce_component H K
  have hCcog : IsCograph (H.induce K.supp) := isCograph_induce hcog K.supp
  refine ⟨hCconn, hCcog, ?_⟩
  let C := H.induce K.supp
  have ht : 2 ≤ Nat.card Cᶜ.ConnectedComponent := lemma1_two_le_coComp C hCcog hCconn huf
  obtain ⟨a, _, _, ha, _⟩ := exists_coComp_pair_eq_q C ht
  obtain ⟨v0, hv0⟩ := a.exists_rep
  have hv0_supp : v0 ∈ a.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv0
  have hne_a : Nonempty a.supp := ⟨⟨v0, hv0_supp⟩⟩
  obtain ⟨va, hva⟩ := exists_vertex_card_sdiff_closedNhd_eq_qVal (coComp C a)
  let R : Finset W := Finset.univ.filter (fun w : W => w ∉ K.supp)
  let S_a : Finset W := (Finset.univ \ closedNhd (coComp C a) va).image (fun x => x.1.1)
  have hsub : Finset.univ \ closedNhd H va.1.1 ⊆ R ∪ S_a := by
    intro w hw
    rw [Finset.mem_sdiff, mem_closedNhd_iff] at hw
    push Not at hw
    by_cases hwK : w ∈ K.supp
    · refine Finset.mem_union_right R ?_
      let wC : K.supp := ⟨w, hwK⟩
      have hne_wC : va.1 ≠ wC := fun heq => hw.2.1 (congrArg Subtype.val heq).symm
      have hnadj_wC : ¬ C.Adj va.1 wC := hw.2.2
      have hcomp_wC : wC ∈ a.supp := by
        have hcomp_eq : a = Cᶜ.connectedComponentMk wC := by
          have ha_eq : Cᶜ.connectedComponentMk va.1 = a :=
            (ConnectedComponent.mem_supp_iff a va.1).mp va.2
          rw [← ha_eq]
          exact ConnectedComponent.sound ⟨Walk.cons ⟨hne_wC, hnadj_wC⟩ .nil⟩
        rw [ConnectedComponent.mem_supp_iff, hcomp_eq]
      refine Finset.mem_image.mpr ⟨⟨wC, hcomp_wC⟩, ?_, rfl⟩
      rw [Finset.mem_sdiff, mem_closedNhd_iff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (heq | hadj_a)
      · exact hne_wC (congrArg Subtype.val heq).symm
      · exact hnadj_wC hadj_a
    · exact Finset.mem_union_left S_a (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwK⟩)
  have hS_a_card : S_a.card ≤ q₁ C := by
    have hinj : Function.Injective (fun x : a.supp => x.1.1) := fun x y hxy =>
      Subtype.ext (Subtype.ext hxy)
    rw [Finset.card_image_of_injective _ hinj, hva]
    change coCompQ C a ≤ q₁ C
    rw [ha]
  calc qVal H ≤ (Finset.univ \ closedNhd H va.1.1).card := qVal_le_card_sdiff_closedNhd H va.1.1
    _ ≤ (R ∪ S_a).card := Finset.card_le_card hsub
    _ ≤ R.card + S_a.card := Finset.card_union_le R S_a
    _ ≤ R.card + q₁ C := Nat.add_le_add_left hS_a_card R.card

/-- **Lemma 4(1)–(3):** Geodesics, legal moves, and exits inside a universal-free component `C` of `H_k`. -/
lemma lemma4_subgame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (c : Gᶜ.ConnectedComponent) (K : (coComp G c).ConnectedComponent)
    (hCuf : UniversalFree ((coComp G c).induce K.supp)) :
    let Hk := coComp G c
    let C := Hk.induce K.supp
    let toG : K.supp → V := fun x => x.1.1
    C.Connected ∧ IsCograph C ∧
    (∀ z s : K.supp, z ≠ s → ¬ C.Adj z s → C.dist z s = 2 ∧ G.dist (toG z) (toG s) = 2 ∧
      ∀ z' : K.supp, LegalZMove C z s z' ↔ LegalZMove G (toG z) (toG s) (toG z')) ∧
    (∀ s s' : K.supp, LegalSMove C s s' → LegalSMove G (toG s) (toG s')) ∧
    (∀ z s : K.supp, ∀ z' : V, z ≠ s → ¬ C.Adj z s → LegalZMove G (toG z) (toG s) z' →
      z' ∉ Set.range toG →
      Gᶜ.connectedComponentMk z' ≠ c ∧ z' ≠ toG s ∧
      ∀ w : V, w ∈ (Gᶜ.connectedComponentMk z').supp → G.Adj (toG s) w) := by
  classical
  intro Hk C toG
  have hCconn : C.Connected := connected_induce_component Hk K
  have hCcog : IsCograph C := isCograph_induce (isCograph_induce hcog c.supp) K.supp
  refine ⟨hCconn, hCcog, ?_, ?_, ?_⟩
  · intro z s hne hnadj
    have hCdist : C.dist z s = 2 :=
      (lemma1_dist_eq_two C hCcog hCconn hCuf hne hnadj).2
    have hGne : toG z ≠ toG s := fun h => hne (Subtype.ext (Subtype.ext h))
    have hGdist : G.dist (toG z) (toG s) = 2 :=
      (lemma1_dist_eq_two G hcog hconn huf hGne hnadj).2
    refine ⟨hCdist, hGdist, fun z' => ?_⟩
    rw [lemma1_legalZMove_of_not_adj C hCcog hCconn hCuf hne hnadj]
    rw [lemma1_legalZMove_of_not_adj G hcog hconn huf hGne hnadj]
    rfl
  · intro s s' hmv
    rcases hmv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj
  · intro z s z' hne hnadj hz' hnot_range
    have hGne : toG z ≠ toG s := fun h => hne (Subtype.ext (Subtype.ext h))
    have hGz := (lemma1_legalZMove_of_not_adj G hcog hconn huf hGne hnadj).mp hz'
    have hz'_not_c : Gᶜ.connectedComponentMk z' ≠ c := by
      intro hc_eq
      have hz'_c : z' ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff, hc_eq]
      have hadj_Hk : Hk.Adj z.1 ⟨z', hz'_c⟩ := hGz.1
      have hz'_K : (⟨z', hz'_c⟩ : c.supp) ∈ K.supp := by
        have hzK : z.1 ∈ K.supp := z.2
        rw [ConnectedComponent.mem_supp_iff] at hzK ⊢
        rw [← hzK]
        exact (ConnectedComponent.sound ⟨Walk.cons hadj_Hk .nil⟩).symm
      exact hnot_range ⟨⟨⟨z', hz'_c⟩, hz'_K⟩, rfl⟩
    refine ⟨hz'_not_c, ?_, ?_⟩
    · intro heq
      apply hnot_range
      exact ⟨s, heq.symm⟩
    · intro w hw
      have hcw : Gᶜ.connectedComponentMk z' = Gᶜ.connectedComponentMk w := by
        rw [ConnectedComponent.mem_supp_iff] at hw; exact hw.symm
      have hc_ne : c ≠ Gᶜ.connectedComponentMk w := by
        rw [← hcw]; exact hz'_not_c.symm
      exact lemma1_adj_of_ne_coComp G hc_ne s.1.2 (by rw [ConnectedComponent.mem_supp_iff])

end Lemmas34

/-! ## 6. Mutual Strong Induction (Theorems A & B) and Main Theorem -/

section MutualInduction

open Classical

/-- Transfers a winning `SurvivorCanForce` strategy inside a universal-free component `C`
of `H_k` to a `SurvivorCanForce` strategy in `G`, handling both remaining in `C` forever
and exiting `C` via `h_exit`. -/
lemma subgame_transfer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (c : Gᶜ.ConnectedComponent) (K : (coComp G c).ConnectedComponent)
    (hCuf : UniversalFree ((coComp G c).induce K.supp))
    (D_init : Finset V) (T_goal : ℕ) (z_C s_star : K.supp)
    (D_C : Finset K.supp) (hD_C : ∀ x : K.supp, x ∈ D_C ↔ x.1.1 ∈ D_init)
    (hs_not : s_star.1.1 ∉ D_init)
    (h_stay : (D_init.filter (fun v => v ∉ Set.range (fun x : K.supp => x.1.1))).card +
      (2 * q₁ ((coComp G c).induce K.supp) - D_C.card) ≥ T_goal)
    (h_exit : ∀ (D' : Finset V) (z' : V), D_init.card < D'.card →
      ∃ s' ∈ (Gᶜ.connectedComponentMk z').supp,
        s' ≠ z' ∧ ¬ G.Adj z' s' ∧ SurvivorCanForce G D' z' s' T_goal)
    (h_scf : SurvivorCanForce ((coComp G c).induce K.supp) D_C z_C s_star
      (2 * q₁ ((coComp G c).induce K.supp) - D_C.card)) :
    SurvivorCanForce G D_init z_C.1.1 s_star.1.1 T_goal := by
  let Hk := coComp G c
  let C := Hk.induce K.supp
  let toG : K.supp → V := fun x => x.1.1
  have htoG_inj : Function.Injective toG := fun a b hab => Subtype.ext (Subtype.ext hab)
  have hL4 := lemma4_subgame G hcog hconn huf c K hCuf
  obtain ⟨hCconn, hCcog, hL4_1, hL4_2, hL4_3⟩ := hL4
  suffices hgen : ∀ {D_C_cur : Finset K.supp} {z_cur s_cur : K.supp} {tC : ℕ},
      SurvivorCanForce C D_C_cur z_cur s_cur tC →
      tC = 2 * q₁ C - D_C.card →
      ∀ (D_cur : Finset V),
        (∀ x : K.supp, x ∈ D_C_cur ↔ toG x ∈ D_cur) →
        (D_cur.filter (fun v => v ∉ Set.range toG) = D_init.filter (fun v => v ∉ Set.range toG)) →
        D_init ⊆ D_cur →
        (s_star ∈ D_C_cur ∨ s_cur = s_star) →
        SurvivorCanForce G D_cur (toG z_cur) (toG s_cur) T_goal by
    exact hgen h_scf rfl D_init hD_C rfl Subset.rfl (Or.inr rfl)
  intro D_C_cur z_cur s_cur tC hscf
  induction hscf with
  | @base D_C_cur z_cur s_cur tC hk =>
    rintro rfl D_cur hmem hout _ _
    have hsplit := Finset.card_filter_add_card_filter_not (fun v : V => v ∈ Set.range toG) (s := D_cur)
    have hrange_eq : D_cur.filter (fun v => v ∈ Set.range toG) = D_C_cur.image toG := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Set.mem_range]
      constructor
      · rintro ⟨hv, x, rfl⟩
        exact ⟨x, (hmem x).mpr hv, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(hmem x).mp hx, x, rfl⟩
    have hcard_in : (D_cur.filter (fun v => v ∈ Set.range toG)).card = D_C_cur.card := by
      rw [hrange_eq, Finset.card_image_of_injective _ htoG_inj]
    have hcard_out : (D_cur.filter (fun v => v ∉ Set.range toG)).card =
        (D_init.filter (fun v => v ∉ Set.range toG)).card := by
      rw [hout]
    refine .base ?_
    dsimp only [C, Hk, toG] at hk hcard_in hcard_out hsplit ⊢
    omega
  | @step D_C_cur z_cur s_cur tC hne nextS hcap hmv hcont ih =>
    rintro rfl D_cur hmem hout hsub hs_track
    have hnadj_C : ¬ C.Adj z_cur s_cur := by
      intro hadj
      have hzC : LegalZMove C z_cur s_cur s_cur :=
        ⟨hadj, by simp [dist_eq_one_iff_adj.mpr hadj]⟩
      exact hcap s_cur hzC rfl
    have hGne : toG z_cur ≠ toG s_cur := fun h => hne (htoG_inj h)
    have h_ex_exit : ∀ z' : V, LegalZMove G (toG z_cur) (toG s_cur) z' →
        z' ∉ Set.range toG →
        D_init.card < (insert (toG s_cur) D_cur).card := by
      intro _ _ _
      have hs_in : toG s_star ∈ insert (toG s_cur) D_cur := by
        rcases hs_track with hs_mem | rfl
        · exact Finset.mem_insert_of_mem ((hmem s_star).mp hs_mem)
        · exact Finset.mem_insert_self _ _
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.Subset.trans hsub (Finset.subset_insert _ _), fun heq => hs_not (heq ▸ hs_in)⟩)
    let nextS_G : V → V := fun z' =>
      if hz'r : z' ∈ Set.range toG then
        toG (nextS (Classical.choose hz'r))
      else if hz'G : LegalZMove G (toG z_cur) (toG s_cur) z' then
        Classical.choose (h_exit (insert (toG s_cur) D_cur) z' (h_ex_exit z' hz'G hz'r))
      else toG s_cur
    refine .step hGne nextS_G ?_ ?_ ?_
    · intro z' hz'
      by_cases hz'r : z' ∈ Set.range toG
      · obtain ⟨z'_C, rfl⟩ := hz'r
        have hzC : LegalZMove C z_cur s_cur z'_C :=
          ((hL4_1 z_cur s_cur hne hnadj_C).2.2 z'_C).mpr hz'
        exact fun heq => hcap z'_C hzC (htoG_inj heq)
      · exact (hL4_3 z_cur s_cur z' hne hnadj_C hz' hz'r).2.1
    · intro z' hz'
      dsimp [nextS_G]
      split_ifs with hz'r
      · have hch : toG (Classical.choose hz'r) = z' := Classical.choose_spec hz'r
        have hz'_rew : LegalZMove G (toG z_cur) (toG s_cur) (toG (Classical.choose hz'r)) := by
          rw [hch]; exact hz'
        have hzC : LegalZMove C z_cur s_cur (Classical.choose hz'r) :=
          ((hL4_1 z_cur s_cur hne hnadj_C).2.2 _).mpr hz'_rew
        have hmvC := hmv _ hzC
        refine ⟨hL4_2 s_cur _ hmvC.1, fun heq => hmvC.2 (htoG_inj (heq.trans hch.symm))⟩
      · have hspec := Classical.choose_spec
          (h_exit (insert (toG s_cur) D_cur) z' (h_ex_exit z' hz' hz'r))
        have hadj_all := (hL4_3 z_cur s_cur z' hne hnadj_C hz' hz'r).2.2
        exact ⟨Or.inr (hadj_all _ hspec.1), hspec.2.1⟩
    · intro z' hz'
      dsimp [nextS_G]
      split_ifs with hz'r
      · have hch : toG (Classical.choose hz'r) = z' := Classical.choose_spec hz'r
        have hz'_rew : LegalZMove G (toG z_cur) (toG s_cur) (toG (Classical.choose hz'r)) := by
          rw [hch]; exact hz'
        have hzC : LegalZMove C z_cur s_cur (Classical.choose hz'r) :=
          ((hL4_1 z_cur s_cur hne hnadj_C).2.2 _).mpr hz'_rew
        convert ih (Classical.choose hz'r) hzC rfl (insert (toG s_cur) D_cur) ?_ ?_ ?_ ?_ using 1
        · exact hch.symm
        · intro x
          simp only [Finset.mem_insert]
          rw [hmem x]
          exact ⟨by rintro (rfl | hx); exact Or.inl rfl; exact Or.inr hx,
            by rintro (hx | hx); exact Or.inl (htoG_inj hx); exact Or.inr hx⟩
        · have hs_in_range : toG s_cur ∈ Set.range toG := ⟨s_cur, rfl⟩
          rw [Finset.filter_insert, if_neg (not_not.mpr hs_in_range), hout]
        · exact Finset.Subset.trans hsub (Finset.subset_insert _ _)
        · rcases hs_track with hs_mem | rfl
          · exact Or.inl (Finset.mem_insert_of_mem hs_mem)
          · exact Or.inl (Finset.mem_insert_self _ _)
      · have hspec := Classical.choose_spec
          (h_exit (insert (toG s_cur) D_cur) z' (h_ex_exit z' hz' hz'r))
        exact hspec.2.2.2

/-- Statement of Theorem A(`n`). -/
def PropA.{u} (n : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V ≤ n → IsCograph G → G.Connected → UniversalFree G →
    ∀ (D : Finset V) (z₀ : V),
      ∃ s₀ ∈ (Gᶜ.connectedComponentMk z₀).supp,
        s₀ ≠ z₀ ∧ ¬ G.Adj z₀ s₀ ∧ SurvivorCanForce G D z₀ s₀ (targetQ G)

/-- Statement of Theorem B(`n`). -/
def PropB.{u} (n : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V ≤ n → IsCograph G → G.Connected → UniversalFree G →
    ∀ (D : Finset V) (z₀ : V), D.card < q₁ G →
      ∃ s₀ ∈ (Gᶜ.connectedComponentMk z₀).supp,
        s₀ ≠ z₀ ∧ ¬ G.Adj z₀ s₀ ∧ s₀ ∉ D ∧ SurvivorCanForce G D z₀ s₀ (2 * q₁ G - D.card)

/-- Helper: if `z ∈ C` and `s ∈ R` (distinct components of `H_k = G[c.supp]`),
any legal zombie move in `G` from `z` toward `s` exits `c.supp`. -/
private lemma exit_coComp_of_R {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    {z s z' : V} (hs_c : s ∈ (Gᶜ.connectedComponentMk z).supp)
    (hs_notK : (⟨s, hs_c⟩ : (Gᶜ.connectedComponentMk z).supp) ∉
      ((coComp G (Gᶜ.connectedComponentMk z)).connectedComponentMk
        ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩).supp)
    (hz' : LegalZMove G z s z') :
    z' ∉ (Gᶜ.connectedComponentMk z).supp ∧ z' ≠ s ∧
    ∀ w ∈ (Gᶜ.connectedComponentMk z').supp, G.Adj s w := by
  let c := Gᶜ.connectedComponentMk z
  let Hk := coComp G c
  let zc : c.supp := ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
  let K := Hk.connectedComponentMk zc
  have hne : z ≠ s := by
    intro h
    apply hs_notK
    have heq : (⟨s, hs_c⟩ : c.supp) = zc := Subtype.ext h.symm
    rw [heq, ConnectedComponent.mem_supp_iff]
  have hnadj : ¬ G.Adj z s := by
    intro hadj
    apply hs_notK
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound ⟨Walk.cons (show Hk.Adj zc ⟨s, hs_c⟩ from hadj) .nil⟩).symm
  have hGz := (lemma1_legalZMove_of_not_adj G hcog hconn huf hne hnadj).mp hz'
  have hz'_not_c : z' ∉ c.supp := by
    intro hz'_c
    apply hs_notK
    have h1 : Hk.Adj zc ⟨z', hz'_c⟩ := hGz.1
    have h2 : Hk.Adj ⟨z', hz'_c⟩ ⟨s, hs_c⟩ := hGz.2
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound ⟨Walk.cons h1 (Walk.cons h2 .nil)⟩).symm
  have hz'_ne_s : z' ≠ s := fun heq => hz'_not_c (heq ▸ hs_c)
  have hc_ne : c ≠ Gᶜ.connectedComponentMk z' := by
    intro heq
    apply hz'_not_c
    rw [ConnectedComponent.mem_supp_iff, heq]
  refine ⟨hz'_not_c, hz'_ne_s, fun w hw => ?_⟩
  have hcw : Gᶜ.connectedComponentMk z' = Gᶜ.connectedComponentMk w := by
    rw [ConnectedComponent.mem_supp_iff] at hw; exact hw.symm
  exact lemma1_adj_of_ne_coComp G (hcw ▸ hc_ne) hs_c (by rw [ConnectedComponent.mem_supp_iff])

private noncomputable def compR {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) : Finset V :=
  let c := Gᶜ.connectedComponentMk z
  let K := (coComp G c).connectedComponentMk ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
  Finset.univ.filter (fun v => v ∈ c.supp ∧ ∀ hv : v ∈ c.supp, (⟨v, hv⟩ : c.supp) ∉ K.supp)

private noncomputable def compC {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) : Finset V :=
  let c := Gᶜ.connectedComponentMk z
  let K := (coComp G c).connectedComponentMk ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
  Finset.univ.filter (fun v => v ∈ c.supp ∧ ∀ hv : v ∈ c.supp, (⟨v, hv⟩ : c.supp) ∈ K.supp)

private noncomputable def compH {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) : Finset V :=
  Finset.univ.filter (fun v => v ∈ (Gᶜ.connectedComponentMk z).supp)

private lemma compRC_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) :
    Disjoint (compR G z) (compC G z) := by
  rw [Finset.disjoint_left]
  rintro v hvR hvC
  simp only [compR, compC, Finset.mem_filter, Finset.mem_univ, true_and] at hvR hvC
  exact hvR.2 hvR.1 (hvC.2 hvR.1)

private lemma compRC_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) :
    compR G z ∪ compC G z = compH G z := by
  ext v
  simp only [compR, compC, compH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · intro hv
    by_cases hK : (⟨v, hv⟩ : (Gᶜ.connectedComponentMk z).supp) ∈
        ((coComp G (Gᶜ.connectedComponentMk z)).connectedComponentMk
          ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩).supp
    · exact Or.inr ⟨hv, fun _ => hK⟩
    · exact Or.inl ⟨hv, fun _ => hK⟩

private lemma compR_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) :
    let c := Gᶜ.connectedComponentMk z
    let K := (coComp G c).connectedComponentMk ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
    (compR G z).card = (Finset.univ.filter (fun w : c.supp => w ∉ K.supp)).card := by
  intro c K
  refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
  · intro v hv
    simp only [compR, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2 hv.1
  · intro a _ b _ h; exact congrArg Subtype.val h
  · rintro ⟨w, hwc⟩ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwc, fun _ => hw⟩, rfl⟩

private lemma compR_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (z : V) :
    1 ≤ (compR G z).card := by
  let c := Gᶜ.connectedComponentMk z
  let Hk := coComp G c
  let K := Hk.connectedComponentMk ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
  have hdisc := lemma1_coComp_disconnected G hcog hconn huf c
  have h1 := lemma3_R_nonempty Hk hdisc K
  rw [compR_card_eq G z]
  exact h1

private lemma compC_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : V) :
    (compC G z).card = Fintype.card ((coComp G (Gᶜ.connectedComponentMk z)).connectedComponentMk
      ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩).supp := by
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, fun _ => x.2⟩
  · intro a _ b _ h; exact Subtype.ext (Subtype.ext h)
  · rintro v hv
    simp only [compC, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨⟨v, hv.1⟩, hv.2 hv.1⟩, Finset.mem_univ _, rfl⟩

private lemma compC_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G)
    (z : V) :
    Fintype.card ((coComp G (Gᶜ.connectedComponentMk z)).connectedComponentMk
      ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩).supp < Fintype.card V := by
  rw [← compC_card_eq G z]
  have h1 := compR_nonempty G hcog hconn huf z
  have hsum : (compR G z).card + (compC G z).card = (compH G z).card := by
    rw [← Finset.card_union_of_disjoint (compRC_disjoint G z), compRC_union G z]
  have hle : (compH G z).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma compR_prop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {z s : V} (hs : s ∈ compR G z) :
    s ∈ (Gᶜ.connectedComponentMk z).supp ∧ s ≠ z ∧ ¬ G.Adj z s := by
  simp only [compR, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨hs_c, hs_notK⟩ := hs
  refine ⟨hs_c, ?_, ?_⟩
  · intro h
    apply hs_notK hs_c
    have heq : (⟨s, hs_c⟩ : (Gᶜ.connectedComponentMk z).supp) =
        ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩ := Subtype.ext h
    rw [heq, ConnectedComponent.mem_supp_iff]
  · intro hadj
    apply hs_notK hs_c
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound ⟨Walk.cons
      (show (coComp G (Gᶜ.connectedComponentMk z)).Adj
        ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩ ⟨s, hs_c⟩ from hadj) .nil⟩).symm

private lemma comp_no_uni_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G)
    (D : Finset V) (z : V)
    (hR_sub : compR G z ⊆ D)
    (hDk_lt : (D ∩ compH G z).card < coCompQ G (Gᶜ.connectedComponentMk z)) :
    let c := Gᶜ.connectedComponentMk z
    let Hk := coComp G c
    let K := Hk.connectedComponentMk ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
    let C := Hk.induce K.supp
    UniversalFree C ∧
    coCompQ G c ≤ (compR G z).card + q₁ C ∧
    (D ∩ compC G z).card < q₁ C := by
  intro c Hk K C
  have hR_le_Dk : (compR G z).card ≤ (D ∩ compH G z).card := by
    refine Finset.card_le_card (Finset.subset_inter hR_sub ?_)
    rw [← compRC_union G z]
    exact Finset.subset_union_left
  have hR_eq := compR_card_eq G z
  have hCuf : UniversalFree C := by
    intro v hv
    have hle := lemma3_universal Hk K ⟨v, hv⟩
    have hq : coCompQ G c = qVal Hk := rfl
    dsimp only [c, Hk, K] at hle hq hR_eq
    omega
  have hL3 := lemma3_universalFree Hk (isCograph_induce hcog c.supp) K hCuf
  have hDk_eq : (D ∩ compH G z).card = (compR G z).card + (D ∩ compC G z).card := by
    have h_inter : D ∩ compH G z = compR G z ∪ (D ∩ compC G z) := by
      rw [← compRC_union G z, Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hR_sub]
    have hdisj : Disjoint (compR G z) (D ∩ compC G z) :=
      (compRC_disjoint G z).mono_right Finset.inter_subset_right
    rw [h_inter, Finset.card_union_of_disjoint hdisj]
  have hq : coCompQ G c = qVal Hk := rfl
  have hle' : qVal Hk ≤ (compR G z).card + q₁ C := by
    dsimp only [c, Hk, K, C] at hR_eq hL3 ⊢
    rw [hR_eq]
    exact hL3.2.2
  dsimp only [c, Hk, K, C] at hDk_lt hDk_eq hR_le_Dk hle' hq ⊢
  refine ⟨hCuf, ?_, ?_⟩
  · omega
  · omega

/-- **Theorems A and B** by mutual strong induction on `n`. -/
theorem theoremA_and_B.{u} (n : ℕ) : PropA.{u} n ∧ PropB.{u} n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hA : PropA.{u} n := by
      intro V _ _ G hcard hcog hconn huf D₀ z₀
      have ht := lemma1_two_le_coComp G hcog hconn huf
      let GoodState (D : Finset V) (z : V) : Prop :=
        targetQ G ≤ D.card ∨
        (∃ s ∈ compR G z, s ∉ D) ∨
        (compR G z ⊆ D ∧
          (D ∩ compH G z).card < coCompQ G (Gᶜ.connectedComponentMk z) ∧
          targetQ G ≤ (D \ compC G z).card +
            (2 * q₁ ((coComp G (Gᶜ.connectedComponentMk z)).induce
              ((coComp G (Gᶜ.connectedComponentMk z)).connectedComponentMk
                ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩).supp) -
              (D ∩ compC G z).card))
      -- Anti-bouncing lemma
      have h_no_double_bounce : ∀ (D : Finset V) (z₁ z₂ : V),
          Gᶜ.connectedComponentMk z₁ ≠ Gᶜ.connectedComponentMk z₂ →
          ¬ GoodState D z₁ → GoodState D z₂ := by
        intro D z₁ z₂ hc_ne hnot1
        by_contra hnot2
        simp only [GoodState, not_or, not_le, not_exists, not_and] at hnot1 hnot2
        obtain ⟨hD_lt, hR1_sub', h2_1⟩ := hnot1
        obtain ⟨_, hR2_sub', h2_2⟩ := hnot2
        have hR1_sub : compR G z₁ ⊆ D := fun s hs => by
          by_contra hsnot; exact hR1_sub' s hs hsnot
        have hR2_sub : compR G z₂ ⊆ D := fun s hs => by
          by_contra hsnot; exact hR2_sub' s hs hsnot
        have hH_disj : Disjoint (compH G z₁) (compH G z₂) := by
          rw [Finset.disjoint_left]
          rintro v hv1 hv2
          simp only [compH, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          apply hc_ne
          rw [ConnectedComponent.mem_supp_iff] at hv1 hv2
          rw [← hv1, ← hv2]
        have hDH_disj : Disjoint (D ∩ compH G z₁) (D ∩ compH G z₂) :=
          hH_disj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hT_le : targetQ G ≤ coCompQ G (Gᶜ.connectedComponentMk z₁) +
            coCompQ G (Gᶜ.connectedComponentMk z₂) :=
          q₁_add_q₂_le_coCompQ_add G hc_ne
        by_cases h1 : coCompQ G (Gᶜ.connectedComponentMk z₁) ≤ (D ∩ compH G z₁).card
        · by_cases h2 : coCompQ G (Gᶜ.connectedComponentMk z₂) ≤ (D ∩ compH G z₂).card
          · have hsum_le : (D ∩ compH G z₁).card + (D ∩ compH G z₂).card ≤ D.card := by
              rw [← Finset.card_union_of_disjoint hDH_disj]
              exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
            omega
          · push Not at h2
            have hlt2 := h2_2 hR2_sub h2
            obtain ⟨_, hq2, hDC2⟩ := comp_no_uni_of_lt G hcog D z₂ hR2_sub h2
            have hsub_DC2 : (D ∩ compH G z₁) ∪ compR G z₂ ⊆ D \ compC G z₂ := by
              refine Finset.union_subset ?_ ?_
              · intro v hv
                rw [Finset.mem_inter] at hv
                rw [Finset.mem_sdiff]
                refine ⟨hv.1, fun hvC2 => ?_⟩
                have hvH2 : v ∈ compH G z₂ := by
                  rw [← compRC_union G z₂]; exact Finset.mem_union_right _ hvC2
                exact Finset.disjoint_left.mp hH_disj hv.2 hvH2
              · intro v hv
                rw [Finset.mem_sdiff]
                exact ⟨hR2_sub hv, Finset.disjoint_left.mp (compRC_disjoint G z₂) hv⟩
            have hdisj_12 : Disjoint (D ∩ compH G z₁) (compR G z₂) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have hvH1 : v ∈ compH G z₁ := (Finset.mem_inter.mp hv1).2
              have hvH2 : v ∈ compH G z₂ := by
                rw [← compRC_union G z₂]; exact Finset.mem_union_left _ hv2
              exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
            have hcard_out : (D ∩ compH G z₁).card + (compR G z₂).card ≤ (D \ compC G z₂).card := by
              rw [← Finset.card_union_of_disjoint hdisj_12]
              exact Finset.card_le_card hsub_DC2
            omega
        · push Not at h1
          have hlt1 := h2_1 hR1_sub h1
          obtain ⟨_, hq1, hDC1⟩ := comp_no_uni_of_lt G hcog D z₁ hR1_sub h1
          by_cases h2 : coCompQ G (Gᶜ.connectedComponentMk z₂) ≤ (D ∩ compH G z₂).card
          · have hsub_DC1 : (D ∩ compH G z₂) ∪ compR G z₁ ⊆ D \ compC G z₁ := by
              refine Finset.union_subset ?_ ?_
              · intro v hv
                rw [Finset.mem_inter] at hv
                rw [Finset.mem_sdiff]
                refine ⟨hv.1, fun hvC1 => ?_⟩
                have hvH1 : v ∈ compH G z₁ := by
                  rw [← compRC_union G z₁]; exact Finset.mem_union_right _ hvC1
                exact Finset.disjoint_left.mp hH_disj hvH1 hv.2
              · intro v hv
                rw [Finset.mem_sdiff]
                exact ⟨hR1_sub hv, Finset.disjoint_left.mp (compRC_disjoint G z₁) hv⟩
            have hdisj_21 : Disjoint (D ∩ compH G z₂) (compR G z₁) := by
              rw [Finset.disjoint_left]
              intro v hv2 hv1
              have hvH2 : v ∈ compH G z₂ := (Finset.mem_inter.mp hv2).2
              have hvH1 : v ∈ compH G z₁ := by
                rw [← compRC_union G z₁]; exact Finset.mem_union_left _ hv1
              exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
            have hcard_out : (D ∩ compH G z₂).card + (compR G z₁).card ≤ (D \ compC G z₁).card := by
              rw [← Finset.card_union_of_disjoint hdisj_21]
              exact Finset.card_le_card hsub_DC1
            omega
          · push Not at h2
            have hlt2 := h2_2 hR2_sub h2
            obtain ⟨_, hq2, hDC2⟩ := comp_no_uni_of_lt G hcog D z₂ hR2_sub h2
            have hsub_DC1 : compR G z₁ ∪ (compR G z₂ ∪ (D ∩ compC G z₂)) ⊆ D \ compC G z₁ := by
              refine Finset.union_subset ?_ (Finset.union_subset ?_ ?_)
              · intro v hv; exact Finset.mem_sdiff.mpr ⟨hR1_sub hv, Finset.disjoint_left.mp (compRC_disjoint G z₁) hv⟩
              · intro v hv
                refine Finset.mem_sdiff.mpr ⟨hR2_sub hv, fun hvC1 => ?_⟩
                have hvH1 : v ∈ compH G z₁ := by rw [← compRC_union G z₁]; exact Finset.mem_union_right _ hvC1
                have hvH2 : v ∈ compH G z₂ := by rw [← compRC_union G z₂]; exact Finset.mem_union_left _ hv
                exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
              · intro v hv
                rw [Finset.mem_inter] at hv
                refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvC1 => ?_⟩
                have hvH1 : v ∈ compH G z₁ := by rw [← compRC_union G z₁]; exact Finset.mem_union_right _ hvC1
                have hvH2 : v ∈ compH G z₂ := by rw [← compRC_union G z₂]; exact Finset.mem_union_right _ hv.2
                exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
            have hdisj_1a : Disjoint (compR G z₁) (compR G z₂ ∪ (D ∩ compC G z₂)) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have hvH1 : v ∈ compH G z₁ := by rw [← compRC_union G z₁]; exact Finset.mem_union_left _ hv1
              have hvH2 : v ∈ compH G z₂ := by
                rcases Finset.mem_union.mp hv2 with h | h
                · rw [← compRC_union G z₂]; exact Finset.mem_union_left _ h
                · rw [← compRC_union G z₂]; exact Finset.mem_union_right _ (Finset.mem_inter.mp h).2
              exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
            have hdisj_1b : Disjoint (compR G z₂) (D ∩ compC G z₂) :=
              (compRC_disjoint G z₂).mono_right Finset.inter_subset_right
            have hcard1 : (compR G z₁).card + (compR G z₂).card + (D ∩ compC G z₂).card ≤ (D \ compC G z₁).card := by
              have hc1 := Finset.card_le_card hsub_DC1
              rw [Finset.card_union_of_disjoint hdisj_1a, Finset.card_union_of_disjoint hdisj_1b] at hc1
              omega
            have hsub_DC2 : compR G z₂ ∪ (compR G z₁ ∪ (D ∩ compC G z₁)) ⊆ D \ compC G z₂ := by
              refine Finset.union_subset ?_ (Finset.union_subset ?_ ?_)
              · intro v hv; exact Finset.mem_sdiff.mpr ⟨hR2_sub hv, Finset.disjoint_left.mp (compRC_disjoint G z₂) hv⟩
              · intro v hv
                refine Finset.mem_sdiff.mpr ⟨hR1_sub hv, fun hvC2 => ?_⟩
                have hvH1 : v ∈ compH G z₁ := by rw [← compRC_union G z₁]; exact Finset.mem_union_left _ hv
                have hvH2 : v ∈ compH G z₂ := by rw [← compRC_union G z₂]; exact Finset.mem_union_right _ hvC2
                exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
              · intro v hv
                rw [Finset.mem_inter] at hv
                refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvC2 => ?_⟩
                have hvH1 : v ∈ compH G z₁ := by rw [← compRC_union G z₁]; exact Finset.mem_union_right _ hv.2
                have hvH2 : v ∈ compH G z₂ := by rw [← compRC_union G z₂]; exact Finset.mem_union_right _ hvC2
                exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
            have hdisj_2a : Disjoint (compR G z₂) (compR G z₁ ∪ (D ∩ compC G z₁)) := by
              rw [Finset.disjoint_left]
              intro v hv2 hv1
              have hvH2 : v ∈ compH G z₂ := by rw [← compRC_union G z₂]; exact Finset.mem_union_left _ hv2
              have hvH1 : v ∈ compH G z₁ := by
                rcases Finset.mem_union.mp hv1 with h | h
                · rw [← compRC_union G z₁]; exact Finset.mem_union_left _ h
                · rw [← compRC_union G z₁]; exact Finset.mem_union_right _ (Finset.mem_inter.mp h).2
              exact Finset.disjoint_left.mp hH_disj hvH1 hvH2
            have hdisj_2b : Disjoint (compR G z₁) (D ∩ compC G z₁) :=
              (compRC_disjoint G z₁).mono_right Finset.inter_subset_right
            have hcard2 : (compR G z₂).card + (compR G z₁).card + (D ∩ compC G z₁).card ≤ (D \ compC G z₂).card := by
              have hc2 := Finset.card_le_card hsub_DC2
              rw [Finset.card_union_of_disjoint hdisj_2a, Finset.card_union_of_disjoint hdisj_2b] at hc2
              omega
            omega
      -- Now prove Theorem A for all (D, z) by strong induction on (targetQ G - D.card)
      suffices hmain : ∀ (k : ℕ) (D : Finset V) (z : V), targetQ G - D.card ≤ k →
          ∃ s ∈ (Gᶜ.connectedComponentMk z).supp,
            s ≠ z ∧ ¬ G.Adj z s ∧ SurvivorCanForce G D z s (targetQ G) by
        exact hmain (targetQ G - D₀.card) D₀ z₀ le_rfl
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih_k =>
        have h_good : ∀ (D : Finset V) (z : V), targetQ G - D.card ≤ k → GoodState D z →
            ∃ s ∈ (Gᶜ.connectedComponentMk z).supp,
              s ≠ z ∧ ¬ G.Adj z s ∧ SurvivorCanForce G D z s (targetQ G) := by
          intro D z hk_le hgood
          by_cases hwin0 : targetQ G ≤ D.card
          · obtain ⟨s, hsR⟩ := Finset.card_pos.mp (compR_nonempty G hcog hconn huf z)
            obtain ⟨hs_c, hne, hnadj⟩ := compR_prop G hsR
            exact ⟨s, hs_c, hne, hnadj, .base hwin0⟩
          · rcases hgood with hwin | ⟨s, hsR, hs_notD⟩ | ⟨hR_sub, hDk_lt, h_stay⟩
            · exact absurd hwin hwin0
            · obtain ⟨hs_c, hne, hnadj⟩ := compR_prop G hsR
              have hs_notK := (Finset.mem_filter.mp hsR).2.2 hs_c
              have hD_lt : targetQ G - (insert s D).card < k := by
                have hinc : (insert s D).card = D.card + 1 := Finset.card_insert_of_notMem hs_notD
                omega
              let nextS : V → V := fun z' =>
                if hz' : LegalZMove G z s z' then
                  Classical.choose (ih_k (targetQ G - (insert s D).card) hD_lt (insert s D) z' le_rfl)
                else s
              refine ⟨s, hs_c, hne, hnadj, .step hne.symm nextS ?_ ?_ ?_⟩
              · intro z' hz'
                exact (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').2.1
              · intro z' hz'
                dsimp [nextS]
                split_ifs
                have hspec := Classical.choose_spec
                  (ih_k (targetQ G - (insert s D).card) hD_lt (insert s D) z' le_rfl)
                have hadj_all := (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').2.2
                exact ⟨Or.inr (hadj_all _ hspec.1), hspec.2.1⟩
              · intro z' hz'
                dsimp [nextS]
                split_ifs
                exact (Classical.choose_spec
                  (ih_k (targetQ G - (insert s D).card) hD_lt (insert s D) z' le_rfl)).2.2.2
            · let c := Gᶜ.connectedComponentMk z
              let Hk := coComp G c
              let zc : c.supp := ⟨z, by rw [ConnectedComponent.mem_supp_iff]⟩
              let K := Hk.connectedComponentMk zc
              let C := Hk.induce K.supp
              let zC : K.supp := ⟨zc, by rw [ConnectedComponent.mem_supp_iff]⟩
              obtain ⟨hCuf, _, hDC_lt⟩ := comp_no_uni_of_lt G hcog D z hR_sub hDk_lt
              have hCconn : C.Connected := connected_induce_component Hk K
              have hCcog : IsCograph C := isCograph_induce (isCograph_induce hcog c.supp) K.supp
              have hC_lt : Fintype.card K.supp < n :=
                lt_of_lt_of_le (show Fintype.card K.supp < Fintype.card V from compC_card_lt G hcog hconn huf z) hcard
              let D_C : Finset K.supp := Finset.univ.filter (fun x => x.1.1 ∈ D)
              have hD_C_eq : D_C.card = (D ∩ compC G z).card := by
                refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
                · intro x hx
                  rw [Finset.mem_inter]
                  exact ⟨(Finset.mem_filter.mp hx).2,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, fun _ => x.2⟩⟩
                · intro a _ b _ h; exact Subtype.ext (Subtype.ext h)
                · intro v hv
                  rw [Finset.mem_inter] at hv
                  simp only [compC, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  exact ⟨⟨⟨v, hv.2.1⟩, hv.2.2 hv.2.1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩
              have hD_C_lt : D_C.card < q₁ C := hD_C_eq ▸ hDC_lt
              obtain ⟨s_star, _, hs_ne, hs_nadj, hs_notD_C, hscf_C⟩ :=
                (ih (Fintype.card K.supp) hC_lt).2 C le_rfl hCcog hCconn hCuf D_C zC hD_C_lt
              have hs_c : s_star.1.1 ∈ c.supp := s_star.1.2
              have hs_neG : s_star.1.1 ≠ z := fun h => hs_ne (Subtype.ext (Subtype.ext h))
              have hs_nadjG : ¬ G.Adj z s_star.1.1 := hs_nadj
              have hs_notD : s_star.1.1 ∉ D := fun h =>
                hs_notD_C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hfilter_eq : D.filter (fun v => v ∉ Set.range (fun x : K.supp => x.1.1)) = D \ compC G z := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_sdiff, compC, Finset.mem_univ, true_and,
                  Set.mem_range, not_exists]
                constructor
                · rintro ⟨hvD, hv_not⟩
                  refine ⟨hvD, fun ⟨hvc, hvK⟩ => hv_not ⟨⟨v, hvc⟩, hvK hvc⟩ rfl⟩
                · rintro ⟨hvD, hv_notC⟩
                  refine ⟨hvD, fun x hx => ?_⟩
                  apply hv_notC
                  refine ⟨hx ▸ x.1.2, fun hvc => ?_⟩
                  have heq : (⟨v, hvc⟩ : c.supp) = x.1 := Subtype.ext hx.symm
                  exact heq ▸ x.2
              have h_stay' : (D.filter (fun v => v ∉ Set.range (fun x : K.supp => x.1.1))).card +
                  (2 * q₁ C - D_C.card) ≥ targetQ G := by
                rw [hfilter_eq, hD_C_eq]
                dsimp only [C, Hk, c, K] at h_stay ⊢
                exact h_stay
              have h_exit : ∀ (D' : Finset V) (z' : V), D.card < D'.card →
                  ∃ s' ∈ (Gᶜ.connectedComponentMk z').supp,
                    s' ≠ z' ∧ ¬ G.Adj z' s' ∧ SurvivorCanForce G D' z' s' (targetQ G) := by
                intro D' z' hD'
                have hk' : targetQ G - D'.card < k := by omega
                exact ih_k (targetQ G - D'.card) hk' D' z' le_rfl
              exact ⟨s_star.1.1, hs_c, hs_neG, hs_nadjG,
                subgame_transfer G hcog hconn huf c K hCuf D (targetQ G) zC s_star D_C
                  (fun x => by simp [D_C]) hs_notD h_stay' h_exit hscf_C⟩
        intro D z hk_le
        by_cases hgd : GoodState D z
        · exact h_good D z hk_le hgd
        · have hR_sub : compR G z ⊆ D := by
            intro s hs
            by_contra hsnot
            exact hgd (Or.inr (Or.inl ⟨s, hs, hsnot⟩))
          obtain ⟨s, hsR⟩ := Finset.card_pos.mp (compR_nonempty G hcog hconn huf z)
          obtain ⟨hs_c, hne, hnadj⟩ := compR_prop G hsR
          have hs_notK := (Finset.mem_filter.mp hsR).2.2 hs_c
          have hins_eq : insert s D = D := Finset.insert_eq_of_mem (hR_sub hsR)
          let nextS : V → V := fun z' =>
            if hz' : LegalZMove G z s z' then
              have hc_ne : Gᶜ.connectedComponentMk z ≠ Gᶜ.connectedComponentMk z' := by
                intro heq
                apply (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').1
                rw [ConnectedComponent.mem_supp_iff, heq]
              Classical.choose (h_good D z' hk_le (h_no_double_bounce D z z' hc_ne hgd))
            else s
          refine ⟨s, hs_c, hne, hnadj, .step hne.symm nextS ?_ ?_ ?_⟩
          · intro z' hz'
            exact (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').2.1
          · intro z' hz'
            have hc_ne : Gᶜ.connectedComponentMk z ≠ Gᶜ.connectedComponentMk z' := by
              intro heq
              apply (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').1
              rw [ConnectedComponent.mem_supp_iff, heq]
            dsimp [nextS]
            rw [dif_pos hz']
            have hspec := Classical.choose_spec (h_good D z' hk_le (h_no_double_bounce D z z' hc_ne hgd))
            have hadj_all := (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').2.2
            exact ⟨Or.inr (hadj_all _ hspec.1), hspec.2.1⟩
          · intro z' hz'
            have hc_ne : Gᶜ.connectedComponentMk z ≠ Gᶜ.connectedComponentMk z' := by
              intro heq
              apply (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').1
              rw [ConnectedComponent.mem_supp_iff, heq]
            dsimp [nextS]
            rw [dif_pos hz']
            rw [hins_eq]
            exact (Classical.choose_spec (h_good D z' hk_le (h_no_double_bounce D z z' hc_ne hgd))).2.2.2
    have hB : PropB.{u} n := by
      intro V _ _ G hcard hcog hconn huf D z₀ hD_lt
      have ht := lemma1_two_le_coComp G hcog hconn huf
      have hq12 : q₁ G ≤ q₂ G := q₁_le_q₂ G ht
      have hgoal_le : 2 * q₁ G - D.card ≤ targetQ G := by
        dsimp [targetQ]; omega
      let c := Gᶜ.connectedComponentMk z₀
      let Hk := coComp G c
      let zc : c.supp := ⟨z₀, by rw [ConnectedComponent.mem_supp_iff]⟩
      let K := Hk.connectedComponentMk zc
      let C := Hk.induce K.supp
      let zC : K.supp := ⟨zc, by rw [ConnectedComponent.mem_supp_iff]⟩
      by_cases hCase1 : ∃ s₀ ∈ compR G z₀, s₀ ∉ D
      · obtain ⟨s₀, hsR, hs_notD⟩ := hCase1
        obtain ⟨hs_c, hne, hnadj⟩ := compR_prop G hsR
        have hs_notK := (Finset.mem_filter.mp hsR).2.2 hs_c
        let nextS : V → V := fun z' =>
          if hz' : LegalZMove G z₀ s₀ z' then
            Classical.choose (hA G hcard hcog hconn huf (insert s₀ D) z')
          else s₀
        refine ⟨s₀, hs_c, hne, hnadj, hs_notD, .step hne.symm nextS ?_ ?_ ?_⟩
        · intro z' hz'
          exact (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').2.1
        · intro z' hz'
          dsimp [nextS]
          split_ifs
          have hspec := Classical.choose_spec (hA G hcard hcog hconn huf (insert s₀ D) z')
          have hadj_all := (exit_coComp_of_R G hcog hconn huf hs_c hs_notK hz').2.2
          exact ⟨Or.inr (hadj_all _ hspec.1), hspec.2.1⟩
        · intro z' hz'
          dsimp [nextS]
          split_ifs
          have hspec := Classical.choose_spec (hA G hcard hcog hconn huf (insert s₀ D) z')
          exact hspec.2.2.2.mono hgoal_le
      · push Not at hCase1
        have hR_sub : compR G z₀ ⊆ D := fun s hs => hCase1 s hs
        have hDk_lt : (D ∩ compH G z₀).card < coCompQ G c := by
          have h1 : (D ∩ compH G z₀).card ≤ D.card := Finset.card_le_card Finset.inter_subset_left
          have h2 : q₁ G ≤ coCompQ G c := q₁_le_coCompQ G c
          omega
        obtain ⟨hCuf, _, hDC_lt⟩ := comp_no_uni_of_lt G hcog D z₀ hR_sub hDk_lt
        have hCconn : C.Connected := connected_induce_component Hk K
        have hCcog : IsCograph C := isCograph_induce (isCograph_induce hcog c.supp) K.supp
        have hC_lt : Fintype.card K.supp < n :=
          lt_of_lt_of_le (show Fintype.card K.supp < Fintype.card V from compC_card_lt G hcog hconn huf z₀) hcard
        let D_C : Finset K.supp := Finset.univ.filter (fun x => x.1.1 ∈ D)
        have hD_C_eq : D_C.card = (D ∩ compC G z₀).card := by
          refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_inter]
            exact ⟨(Finset.mem_filter.mp hx).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, fun _ => x.2⟩⟩
          · intro a _ b _ h; exact Subtype.ext (Subtype.ext h)
          · intro v hv
            rw [Finset.mem_inter] at hv
            simp only [compC, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨⟨⟨v, hv.2.1⟩, hv.2.2 hv.2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩
        have hD_C_lt : D_C.card < q₁ C := hD_C_eq ▸ hDC_lt
        obtain ⟨s₀_C, _, hs_ne, hs_nadj, hs_notD_C, hscf_C⟩ :=
          (ih (Fintype.card K.supp) hC_lt).2 C le_rfl hCcog hCconn hCuf D_C zC hD_C_lt
        have hs_c : s₀_C.1.1 ∈ c.supp := s₀_C.1.2
        have hs_neG : s₀_C.1.1 ≠ z₀ := fun h => hs_ne (Subtype.ext (Subtype.ext h))
        have hs_nadjG : ¬ G.Adj z₀ s₀_C.1.1 := hs_nadj
        have hs_notD : s₀_C.1.1 ∉ D := fun h =>
          hs_notD_C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hfilter_eq : D.filter (fun v => v ∉ Set.range (fun x : K.supp => x.1.1)) = D \ compC G z₀ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_sdiff, compC, Finset.mem_univ, true_and,
            Set.mem_range, not_exists]
          constructor
          · rintro ⟨hvD, hv_not⟩
            refine ⟨hvD, fun ⟨hvc, hvK⟩ => hv_not ⟨⟨v, hvc⟩, hvK hvc⟩ rfl⟩
          · rintro ⟨hvD, hv_notC⟩
            refine ⟨hvD, fun x hx => ?_⟩
            apply hv_notC
            refine ⟨hx ▸ x.1.2, fun hvc => ?_⟩
            have heq : (⟨v, hvc⟩ : c.supp) = x.1 := Subtype.ext hx.symm
            exact heq ▸ x.2
        have h_stay : (D.filter (fun v => v ∉ Set.range (fun x : K.supp => x.1.1))).card +
            (2 * q₁ C - D_C.card) ≥ 2 * q₁ G - D.card := by
          rw [hfilter_eq, hD_C_eq]
          have hsplit_D : (D \ compC G z₀).card + (D ∩ compC G z₀).card = D.card :=
            Finset.card_sdiff_add_card_inter D (compC G z₀)
          have hR_in_out : (compR G z₀).card ≤ (D \ compC G z₀).card := by
            refine Finset.card_le_card fun v hv => Finset.mem_sdiff.mpr
              ⟨hR_sub hv, Finset.disjoint_left.mp (compRC_disjoint G z₀) hv⟩
          have hq1_le : q₁ G ≤ coCompQ G c := q₁_le_coCompQ G c
          dsimp only [C, Hk, c, K, zc] at *
          omega
        have h_exit : ∀ (D' : Finset V) (z' : V), D.card < D'.card →
            ∃ s' ∈ (Gᶜ.connectedComponentMk z').supp,
              s' ≠ z' ∧ ¬ G.Adj z' s' ∧ SurvivorCanForce G D' z' s' (2 * q₁ G - D.card) := by
          intro D' z' _
          obtain ⟨s', hs'_c, hs'_ne, hs'_nadj, hscf'⟩ := hA G hcard hcog hconn huf D' z'
          exact ⟨s', hs'_c, hs'_ne, hs'_nadj, hscf'.mono hgoal_le⟩
        exact ⟨s₀_C.1.1, hs_c, hs_neG, hs_nadjG, hs_notD,
          subgame_transfer G hcog hconn huf c K hCuf D (2 * q₁ G - D.card) zC s₀_C D_C
            (fun x => by simp [D_C]) hs_notD h_stay h_exit hscf_C⟩
    exact ⟨hA, hB⟩

/-- **Main Theorem (Resolution of Conjecture 20 of Davila, `arXiv:2607.16382`).**
Let `G` be a finite simple connected cograph with no universal vertex. Then
`zdmg(G) = q₁(G) + q₂(G)`. -/
theorem cograph_zdmg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcog : IsCograph G) (hconn : G.Connected) (huf : UniversalFree G) :
    zdmg G = q₁ G + q₂ G := by
  have h_ub : zdmg G ≤ q₁ G + q₂ G := zdmg_le_q1_add_q2 G hcog hconn huf
  have h_lb : q₁ G + q₂ G ≤ zdmg G := by
    refine le_csSup (zdmg_bddAbove G hconn) ?_
    intro z₀
    obtain ⟨s₀, _, _, _, hscf⟩ := (theoremA_and_B (Fintype.card V)).1 G le_rfl hcog hconn huf ∅ z₀
    exact ⟨s₀, hscf.to_survivorCanWin⟩
  omega

end MutualInduction

end ZombieDamageCograph
