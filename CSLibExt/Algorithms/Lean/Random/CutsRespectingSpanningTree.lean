/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
public import Mathlib.Basic.NNReal.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Card

/-!
# Cuts that respect a spanning tree

This module proves David Karger's (JACM 2000) structural characterization of cuts in a finite
connected undirected graph $G$ relative to a spanning tree $T$:

1. Every nontrivial cut $X : V \to \mathrm{Bool}$ crosses at least one edge of $T$.
2. A nontrivial cut $X$ is uniquely determined up to complementation ($X \mapsto \neg X$) by its
   set of crossing spanning-tree edges $\partial_T X$.
3. Every set $F \subseteq E(T)$ of size $1$ or $2$ is the exact tree boundary of a unique cut
   (up to complementation), realized by a connected component $C$ of $T \setminus F$ incident to
   every edge of $F$ (either side for $|F| = 1$, and the unique middle component for $|F| = 2$).

## References

* D. R. Karger, *Minimum Cuts in Near-Linear Time*, J. ACM 47(1) (2000), 46–76.
* P. Gawrychowski, S. Mozes, and O. Weimann, *Minimum Cut in $O(m \log^2 n)$ Time*, ICALP (2020).
-/

@[expose] public section

namespace MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

open Cslib.Algorithms.Lean.Karger
open scoped NNReal

/-- The undirected edges of `G` crossing the Boolean vertex partition `X`. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : V → Bool) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ X u ≠ X v

/-- A nontrivial cut `X` k-respects `T` when `k ≥ 1` and at most `k` tree edges cross it. -/
def KRespects {V : Type*} [Fintype V] (st : State V) {G : SimpleGraph V}
    (T : G.Subgraph) (k : ℤ) (X : V → Bool) : Prop :=
  IsCut st X ∧ 1 ≤ k ∧ ((boundary T.spanningCoe X).card : ℤ) ≤ k

/-- The weight of the cut in the original graph, counting each undirected edge once. -/
noncomputable def cutWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ≥0) (X : V → Bool) : ℝ≥0 :=
  ∑ e ∈ boundary G X, w e

/-- The minimum 2-respecting cut problem asks for the least original-graph cut weight
among the cuts that 2-respect `T`. This predicate also requires that the value is attained. -/
def IsMinimumTwoRespectingCutWeight {V : Type*} [Fintype V] (st : State V)
    (G : SimpleGraph V) (T : G.Subgraph) (w : Sym2 V → ℝ≥0) (m : ℝ≥0) : Prop :=
  IsLeast {a | ∃ X : V → Bool, KRespects st T 2 X ∧ cutWeight G w X = a} m

section Helpers

private def spanningCoe_iso_coe {V : Type*} {G : SimpleGraph V} {T : G.Subgraph}
    (hspan : T.IsSpanning) : T.spanningCoe ≃g T.coe where
  toFun v := ⟨v, hspan v⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isTree_spanningCoe {V : Type*} {G : SimpleGraph V} {T : G.Subgraph}
    (hspanning : MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree T) :
    T.spanningCoe.IsTree := by
  have iso := spanningCoe_iso_coe hspanning.1
  have : Nonempty V := hspanning.2.1.nonempty.map iso.symm
  constructor
  · exact ⟨fun u v => by simpa using (hspanning.2.1 (iso u) (iso v)).map iso.symm.toHom⟩
  · intro u p hp
    exact hspanning.2.2 (p.map iso.toHom) (hp.map iso.injective)

private lemma mem_boundary_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (X : V → Bool)
    (u v : V) : s(u, v) ∈ boundary G X ↔ G.Adj u v ∧ X u ≠ X v := by
  classical
  simp only [boundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, a, b, heq, hne⟩
    refine ⟨hadj, ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  · rintro ⟨hadj, hne⟩
    exact ⟨hadj, u, v, rfl, hne⟩

private lemma exists_crossing_of_walk {V : Type*} {H : SimpleGraph V} {X : V → Bool}
    {u v : V} (p : H.Walk u v) (hne : X u ≠ X v) :
    ∃ a b, H.Adj a b ∧ X a ≠ X b := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hadj p' ih =>
    by_cases hab : X a = X b
    · exact ih (hab ▸ hne)
    · exact ⟨a, b, hadj, hab⟩

private lemma eq_of_walk_agree {V : Type*} {H : SimpleGraph V} {Z : V → Bool}
    (hZ : ∀ a b, H.Adj a b → Z a = Z b) {u v : V} (p : H.Walk u v) : Z u = Z v := by
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih => exact (hZ a b hadj).trans ih

private lemma not_reachable_deleteEdges_singleton {V : Type*} {H : SimpleGraph V}
    (hTree : H.IsTree) {a b : V} (hadj : H.Adj a b) :
    ¬ (H.deleteEdges {s(a, b)}).Reachable a b := by
  intro hreach
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let p' : H.Walk a b := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hp' : p'.IsPath := hp.map (fun _ _ h => h)
  have hnotmem : s(b, a) ∉ p'.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, hmap⟩ := hmem
    have he_eq : e = s(b, a) := by simpa [SimpleGraph.Hom.ofLE] using hmap
    have hmem_e := SimpleGraph.Walk.edges_subset_edgeSet p he
    rw [he_eq, Sym2.eq_swap, SimpleGraph.edgeSet_deleteEdges] at hmem_e
    exact hmem_e.2 (Set.mem_singleton _)
  have hcyc : (SimpleGraph.Walk.cons hadj.symm p').IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnotmem, hp'.isTrail.edges_nodup⟩
    · simpa using hp'.support_nodup
  exact hTree.2 (SimpleGraph.Walk.cons hadj.symm p') hcyc

private lemma not_reachable_deleteEdges_of_mem {V : Type*} {H : SimpleGraph V}
    (hTree : H.IsTree) {S : Set (Sym2 V)} {a b : V} (hadj : H.Adj a b) (hmem : s(a, b) ∈ S) :
    ¬ (H.deleteEdges S).Reachable a b := by
  intro hreach
  apply not_reachable_deleteEdges_singleton hTree hadj
  refine hreach.mono ?_
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj] at huv ⊢
  exact ⟨huv.1, fun h => huv.2 (by rwa [Set.mem_singleton_iff.mp h])⟩

private lemma walk_to_deleteEdges {V : Type*} {H : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (p : H.Walk u v) (havoid : ∀ e ∈ p.edges, e ∉ S) :
    (H.deleteEdges S).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p' ih =>
    have h1 : (H.deleteEdges S).Adj a b :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj, havoid s(a, b) (by simp)⟩
    have h2 : (H.deleteEdges S).Reachable b c :=
      ih fun e he => havoid e (by simp [he])
    exact (SimpleGraph.Adj.reachable h1).trans h2

private lemma reachable_endpoints_delete_one {V : Type*} {H : SimpleGraph V}
    (hTree : H.IsTree) {a b : V} (hadj : H.Adj a b) (v : V) :
    (H.deleteEdges {s(a, b)}).Reachable a v ∨ (H.deleteEdges {s(a, b)}).Reachable b v := by
  obtain ⟨p, hp⟩ := (hTree.1 a v).exists_isPath
  by_cases hmem : s(a, b) ∈ p.edges
  · right
    cases p with
    | nil => simp at hmem
    | @cons _ c _ hadj' p' =>
      have hnot_in_tail : s(a, b) ∉ p'.edges := by
        intro htail
        have ha_in : a ∈ p'.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges p' htail
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha_in
      have hfirst : s(a, b) = s(a, c) := by
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        exact hmem.resolve_right hnot_in_tail
      have hbc : b = c := by
        rcases Sym2.eq_iff.mp hfirst with ⟨_, rfl⟩ | ⟨_, hba⟩
        · rfl
        · exact absurd hba.symm hadj.ne
      subst hbc
      exact walk_to_deleteEdges p' fun e he h => hnot_in_tail (Set.mem_singleton_iff.mp h ▸ he)
  · left
    exact walk_to_deleteEdges p fun e he h => hmem (Set.mem_singleton_iff.mp h ▸ he)

private lemma deleteEdges_double_middle_reachable {V : Type*} {H : SimpleGraph V}
    (hTree : H.IsTree) {a₁ b₁ a₂ b₂ : V}
    (_hadj₁ : H.Adj a₁ b₁) (hadj₂ : H.Adj a₂ b₂) (_hne : s(a₁, b₁) ≠ s(a₂, b₂))
    (h1 : (H.deleteEdges {s(a₁, b₁)}).Reachable b₁ a₂)
    (h2 : (H.deleteEdges {s(a₂, b₂)}).Reachable b₁ a₂) :
    (H.deleteEdges ({s(a₁, b₁), s(a₂, b₂)} : Set (Sym2 V))).Reachable b₁ a₂ := by
  obtain ⟨p, hp⟩ := h1.exists_isPath
  have havoid₁ : ∀ e ∈ p.edges, e ≠ s(a₁, b₁) := by
    intro e he h
    have hmem_e := SimpleGraph.Walk.edges_subset_edgeSet p he
    rw [h, SimpleGraph.edgeSet_deleteEdges] at hmem_e
    exact hmem_e.2 (Set.mem_singleton _)
  have havoid₂ : s(a₂, b₂) ∉ p.edges := by
    intro hmem₂
    -- Reverse `p` to start at `a₂`; `s(a₂, b₂)` must be the first edge of the path `p.reverse`.
    let q := p.reverse
    have hq_path : q.IsPath := hp.reverse
    have hmem_q : s(a₂, b₂) ∈ q.edges := by
      simpa [q, SimpleGraph.Walk.edges_reverse] using hmem₂
    cases hq_eq : q with
    | nil =>
      rw [hq_eq] at hmem_q
      simp at hmem_q
    | @cons _ c _ hadj_q q' =>
      have hnot_in_tail : s(a₂, b₂) ∉ q'.edges := by
        intro htail
        have ha₂_in : a₂ ∈ q'.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges q' htail
        have hnd := hq_path.support_nodup
        rw [hq_eq] at hnd
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha₂_in
      have hfirst : s(a₂, b₂) = s(a₂, c) := by
        rw [hq_eq] at hmem_q
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_q
        exact hmem_q.resolve_right hnot_in_tail
      have hbc : b₂ = c := by
        rcases Sym2.eq_iff.mp hfirst with ⟨_, rfl⟩ | ⟨_, hba⟩
        · rfl
        · exact absurd hba.symm hadj₂.ne
      subst hbc
      -- `q'` is a walk in `H.deleteEdges {s(a₁, b₁)}` from `b₂` to `b₁` avoiding `s(a₂, b₂)`.
      have hreach_b₂_b₁ : (H.deleteEdges {s(a₂, b₂)}).Reachable b₂ b₁ := by
        let ι := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le (G := H) {s(a₁, b₁)})
        refine walk_to_deleteEdges (q'.map ι) ?_
        intro e he h
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        have heq : Sym2.map ι e' = e' := by induction e' using Sym2.ind; rfl
        rw [heq] at h
        exact hnot_in_tail (Set.mem_singleton_iff.mp h ▸ he')
      exact not_reachable_deleteEdges_singleton hTree hadj₂ (hreach_b₂_b₁.trans h2).symm
  let ι := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le (G := H) {s(a₁, b₁)})
  refine walk_to_deleteEdges (p.map ι) ?_
  intro e he hS
  rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have heq : Sym2.map ι e' = e' := by induction e' using Sym2.ind; rfl
  rw [heq] at hS
  rcases hS with h1' | h2'
  · exact havoid₁ e' he' h1'
  · exact havoid₂ (h2' ▸ he')

end Helpers

set_option linter.unusedDecidableInType false in
/-- In a finite connected undirected graph, a cut is determined up to complementation by
its crossing spanning-tree edges, and every nontrivial cut crosses at least one tree edge.
Every set of one or two tree edges determines exactly one cut up to complementation.
A representative is a component after deleting those edges, incident to every deleted edge:
for one edge this is a component of its deletion; for two edges this is the middle component.
`KRespects` and `IsMinimumTwoRespectingCutWeight` give the associated respect bound and
weighted optimization problem.

Finiteness and nonnegative real edge weights in the optimization definition follow the
finite weighted-graph setting of the sources. The valid multigraph state lists all vertices
and has exactly the graph's undirected edge support; repeated or reversed entries do not
change `IsCut`. No existence of a minimum is asserted for a graph with no nontrivial cuts.

Sources: David R. Karger, "Minimum Cuts in Near-Linear Time", JACM (2000),
https://arxiv.org/abs/cs/9812007; Pawel Gawrychowski, Shay Mozes, and Oren Weimann,
"Minimum Cut in O(m log^2 n) Time", ICALP (2020), https://arxiv.org/abs/1911.01145. -/
public theorem treeCut_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconnected : G.Connected) (T : G.Subgraph)
    (hspanning : MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree T)
    (st : State V) (hvalid : st.Valid) (hverts : ∀ v : V, v ∈ st.verts)
    (hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges) :
    (∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
    (∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v))) ∧
    (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v)) := by
  have _ := hconnected
  have _ := hvalid
  have _ := hedges
  have hTree : T.spanningCoe.IsTree := isTree_spanningCoe hspanning
  -- Part 1: every nontrivial cut crosses at least one spanning-tree edge.
  have hPart1 : ∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty := by
    intro X ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
    obtain ⟨p⟩ := hTree.1 u v
    obtain ⟨a, b, hadj, hne⟩ := exists_crossing_of_walk (X := X) p (by rw [hu, hv]; decide)
    exact ⟨s(a, b), (mem_boundary_iff T.spanningCoe X a b).mpr ⟨hadj, hne⟩⟩
  -- Part 2: cuts are determined up to complementation by their spanning-tree boundary.
  have hPart2 : ∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v)) := by
    intro X Y hX _
    constructor
    · intro hbd
      let Z : V → Bool := fun v => X v == Y v
      have hZ_adj : ∀ a b, T.spanningCoe.Adj a b → Z a = Z b := by
        intro a b hadj
        have hiff : X a ≠ X b ↔ Y a ≠ Y b := by
          have hmem : s(a, b) ∈ boundary T.spanningCoe X ↔ s(a, b) ∈ boundary T.spanningCoe Y := by
            rw [hbd]
          rw [mem_boundary_iff, mem_boundary_iff] at hmem
          exact ⟨fun h => (hmem.mp ⟨hadj, h⟩).2, fun h => (hmem.mpr ⟨hadj, h⟩).2⟩
        cases hXa : X a <;> cases hXb : X b <;> cases hYa : Y a <;> cases hYb : Y b <;>
          simp_all [Z]
      obtain ⟨v₀, _, _⟩ := hX.1
      cases hZ₀ : Z v₀
      · right
        ext v
        obtain ⟨p⟩ := hTree.1 v₀ v
        have hZv : Z v = false := (eq_of_walk_agree hZ_adj p).symm.trans hZ₀
        cases hXv : X v <;> cases hYv : Y v <;> simp_all [Z]
      · left
        ext v
        obtain ⟨p⟩ := hTree.1 v₀ v
        have hZv : Z v = true := (eq_of_walk_agree hZ_adj p).symm.trans hZ₀
        cases hXv : X v <;> cases hYv : Y v <;> simp_all [Z]
    · rintro (rfl | rfl)
      · rfl
      · ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_boundary_iff, mem_boundary_iff]
          simp
  -- Part 3: every 1- or 2-edge subset `F ⊆ E(T)` determines a unique cut realized by a component.
  have hPart3 : ∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v) := by
    intro F hFsub hFcard
    let H := T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))
    -- Helper: once we have a component `C` of `H` incident to every edge in `F`, we are done.
    have hfrom_comp : ∀ C : H.ConnectedComponent,
        (∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v)) →
        ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
          (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
            Y = X ∨ Y = fun v => !(X v)) ∧
          ∃ C' : H.ConnectedComponent,
            {v : V | X v = true} = C'.supp ∧
            ∀ e ∈ F, ∃ u ∈ C'.supp, ∃ v : V, v ∉ C'.supp ∧ e = s(u, v) := by
      intro C hinc
      classical
      let X : V → Bool := fun v => decide (v ∈ C.supp)
      have hFne : F.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [h, Finset.card_empty] at hFcard
        omega
      obtain ⟨e₀, he₀⟩ := hFne
      obtain ⟨u₀, hu₀, v₀, hv₀, _⟩ := hinc e₀ he₀
      have hXcut : IsCut st X :=
        ⟨⟨u₀, hverts u₀, by simp only [X, decide_eq_true_eq]; exact hu₀⟩,
          ⟨v₀, hverts v₀, by simp only [X, decide_eq_false_iff_not]; exact hv₀⟩⟩
      have hXbd : boundary T.spanningCoe X = F := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_boundary_iff]
          constructor
          · rintro ⟨hadj, hne⟩
            by_contra hnotF
            have hHadj : H.Adj u v :=
              SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotF⟩
            have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
              SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hHadj)
            have hiff : u ∈ C.supp ↔ v ∈ C.supp := by
              simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, hcomp]
            apply hne
            simp only [X, decide_eq_decide]
            exact hiff
          · intro heF
            have hadj : T.spanningCoe.Adj u v := by
              have hmemT : s(u, v) ∈ T.edgeSet := hFsub heF
              exact hmemT
            obtain ⟨a, ha, b, hb, hab⟩ := hinc s(u, v) heF
            refine ⟨hadj, ?_⟩
            rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [X, ne_eq, decide_eq_decide]
              exact fun h => hb (h.mp ha)
            · simp only [X, ne_eq, decide_eq_decide]
              exact fun h => hb (h.mpr ha)
      refine ⟨X, hXcut, hXbd, fun Y hY hYbd => ?_, C, ?_, hinc⟩
      · exact (hPart2 Y X hY hXcut).mp (hYbd.trans hXbd.symm)
      · ext v
        simp [X]
    rcases hFcard with h1 | h2
    · -- Case `|F| = 1`: `F = {e}` with `e = s(a, b)`.
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : T.spanningCoe.Adj a b := hFsub (Finset.mem_singleton_self _)
        let C : H.ConnectedComponent := H.connectedComponentMk a
        refine hfrom_comp C ?_
        intro e' he'
        rw [Finset.mem_singleton.mp he']
        refine ⟨a, by simp [C], b, ?_, rfl⟩
        intro hb
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb
        have hreach : H.Reachable a b :=
          SimpleGraph.ConnectedComponent.exact hb.symm
        exact not_reachable_deleteEdges_of_mem hTree hadj (Finset.mem_singleton_self _) hreach
    · -- Case `|F| = 2`: `F = {e₁, e₂}` with `e₁ ≠ e₂`.
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hadj₁ : T.spanningCoe.Adj a₁ b₁ :=
            hFsub (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          have hadj₂ : T.spanningCoe.Adj a₂ b₂ :=
            hFsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          -- Orient `e₁ = s(a₁', b₁')` so `a₂` is reachable from `b₁'` in `T \ {e₁}`.
          have hside₁ : ∃ x₁ y₁, s(x₁, y₁) = s(a₁, b₁) ∧ T.spanningCoe.Adj x₁ y₁ ∧
              (T.spanningCoe.deleteEdges {s(a₁, b₁)}).Reachable y₁ a₂ := by
            rcases reachable_endpoints_delete_one hTree hadj₁ a₂ with ha | hb
            · exact ⟨b₁, a₁, Sym2.eq_swap, hadj₁.symm, ha⟩
            · exact ⟨a₁, b₁, rfl, hadj₁, hb⟩
          obtain ⟨x₁, y₁, heq₁, hadj₁', hreach₁⟩ := hside₁
          -- Orient `e₂ = s(x₂, y₂)` so `y₁` is reachable from `x₂` in `T \ {e₂}`.
          have hside₂ : ∃ x₂ y₂, s(x₂, y₂) = s(a₂, b₂) ∧ T.spanningCoe.Adj x₂ y₂ ∧
              (T.spanningCoe.deleteEdges {s(a₂, b₂)}).Reachable y₁ x₂ := by
            rcases reachable_endpoints_delete_one hTree hadj₂ y₁ with ha | hb
            · exact ⟨a₂, b₂, rfl, hadj₂, ha.symm⟩
            · exact ⟨b₂, a₂, Sym2.eq_swap, hadj₂.symm, hb.symm⟩
          obtain ⟨x₂, y₂, heq₂, hadj₂', hreach₂⟩ := hside₂
          -- Since `e₂` is an edge of `T \ {e₁}`, `y₁` is also reachable from `x₂` in `T \ {e₁}`.
          have hreach₁' : (T.spanningCoe.deleteEdges {s(x₁, y₁)}).Reachable y₁ x₂ := by
            rw [heq₁]
            have ha₂x₂ : (T.spanningCoe.deleteEdges {s(a₁, b₁)}).Reachable a₂ x₂ := by
              rcases Sym2.eq_iff.mp heq₂ with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
              · exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable
                  (SimpleGraph.deleteEdges_adj.mpr ⟨hadj₂, hne.symm⟩)
            exact hreach₁.trans ha₂x₂
          have hreach₂' : (T.spanningCoe.deleteEdges {s(x₂, y₂)}).Reachable y₁ x₂ := by
            rwa [heq₂]
          have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := by rwa [heq₁, heq₂]
          -- Middle component: `y₁` and `x₂` are in the same component of `H = T \ {e₁, e₂}`!
          have hmid_reach : H.Reachable y₁ x₂ := by
            have hmid := deleteEdges_double_middle_reachable hTree hadj₁' hadj₂' hne'
              hreach₁' hreach₂'
            have hset : ({s(x₁, y₁), s(x₂, y₂)} : Set (Sym2 V)) =
                (↑({s(a₁, b₁), s(a₂, b₂)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
              rw [heq₁, heq₂]
              simp
            simpa only [H, hset] using hmid
          let C : H.ConnectedComponent := H.connectedComponentMk y₁
          have hx₂_mem : x₂ ∈ C.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact SimpleGraph.ConnectedComponent.sound hmid_reach.symm
          refine hfrom_comp C ?_
          intro e' he'
          simp only [Finset.mem_insert, Finset.mem_singleton] at he'
          rcases he' with rfl | rfl
          · refine ⟨y₁, by simp [C], x₁, ?_, by rw [← heq₁, Sym2.eq_swap]⟩
            intro hx₁
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁
            have hr : H.Reachable x₁ y₁ := SimpleGraph.ConnectedComponent.exact hx₁
            exact not_reachable_deleteEdges_of_mem hTree hadj₁'
              (by rw [heq₁]; simp) hr
          · refine ⟨x₂, hx₂_mem, y₂, ?_, heq₂.symm⟩
            intro hy₂
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy₂
            have hCeq : H.connectedComponentMk x₂ = H.connectedComponentMk y₂ :=
              (SimpleGraph.ConnectedComponent.sound hmid_reach.symm).trans hy₂.symm
            have hr : H.Reachable x₂ y₂ := SimpleGraph.ConnectedComponent.exact hCeq
            exact not_reachable_deleteEdges_of_mem hTree hadj₂'
              (by rw [heq₂]; simp) hr
  exact ⟨hPart1, hPart2, hPart3⟩

end MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
