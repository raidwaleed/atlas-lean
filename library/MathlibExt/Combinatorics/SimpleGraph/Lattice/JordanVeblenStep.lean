/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Veblen's theorem step: removing a cycle from a union of cycles

A graph in which every vertex has degree zero or two (`IsCycles`) is a disjoint union of cycles.
Removing one of its cycles leaves a graph of the same kind with fewer edges and face count one less.
Iterating gives Veblen's decomposition of such graphs into cycles, with the face count recording the
number of cycles plus one.

## Main results

* `StatMech.Lattice.jvp_addWalk_faceCount`: adding a path on new vertices keeps the face count.
* `StatMech.Lattice.jcx_addWalk_faceCount`: the same, even if the path's last vertex has edges.
* `StatMech.Lattice.jvp_faceCount_deleteCycle`: removing a cycle lowers the face count by one.
* `StatMech.Lattice.jcx_faceCount_deleteCycle`: the same in any finite graph, for a cycle whose
  vertices, other than its base vertex, are isolated once it is removed.
* `StatMech.Lattice.jvp_isCycles_deleteCycle_isCycles`: what remains is again a union of cycles.
* `StatMech.Lattice.jvp_isCycles_veblenStep`: a nonempty union of cycles has a sub-union of cycles
  with fewer edges and face count one less.
* `StatMech.Lattice.jvp_isCycles_even`: all degrees of a union of cycles are even.

## References

* O. Veblen, *An application of modular equations in analysis situs*, Annals of Mathematics 14
  (1912).
-/

@[expose] public section

open SimpleGraph Set

namespace StatMech

namespace Lattice

theorem jvp_consSpanningCoe {V : Type*} {G : SimpleGraph V} {x z y : V} (hadj : G.Adj x z)
    (p : G.Walk z y) :
    (Walk.cons hadj p).toSubgraph.spanningCoe = p.toSubgraph.spanningCoe ⊔ edge x z := by
  rw [Walk.toSubgraph, Subgraph.sup_spanningCoe, Subgraph.spanningCoe_subgraphOfAdj, sup_comm, edge]

theorem jvp_sup_nil_spanningCoe {V : Type*} {G : SimpleGraph V} (x : V) (H : SimpleGraph V) :
    H ⊔ (Walk.nil : G.Walk x x).toSubgraph.spanningCoe = H := by
  simp only [Walk.toSubgraph]
  ext a b
  simp only [sup_adj, Subgraph.spanningCoe_adj, singletonSubgraph_adj, Pi.bot_apply,
    Prop.bot_eq_false, or_false]

theorem jcx_addWalk_faceCount {V : Type*} [Finite V] {G : SimpleGraph V} :
    ∀ {x y : V} (q : G.Walk x y) (H : SimpleGraph V), q.IsPath →
      (∀ u ∈ q.support, u ≠ y → ∀ w, ¬ H.Adj u w) →
      faceCount (H ⊔ q.toSubgraph.spanningCoe) = faceCount H ∧
        (∀ u ∈ q.support, (H ⊔ q.toSubgraph.spanningCoe).Reachable x u) := by
  intro x y q
  induction q with
  | nil =>
    intro H _ _
    rw [jvp_sup_nil_spanningCoe]
    exact ⟨rfl, by simp⟩
  | @cons x z y hadj p ih =>
    intro H hpath hiso
    obtain ⟨hpp, hxns⟩ := (Walk.cons_isPath_iff hadj p).mp hpath
    obtain ⟨ihface, ihreach⟩ := ih H hpp fun u hu => hiso u (List.mem_cons_of_mem _ hu)
    rw [jvp_consSpanningCoe hadj p, ← sup_assoc]
    set Hp := H ⊔ p.toSubgraph.spanningCoe
    have hxz : x ≠ z := fun h => hxns (h ▸ p.start_mem_support)
    have hxiso : ∀ w, ¬ Hp.Adj x w := by
      rintro w (h | h)
      · exact hiso x (Walk.start_mem_support _) (fun h => hxns (h ▸ p.end_mem_support)) w h
      · exact hxns (Walk.mem_support_of_adj_toSubgraph h)
    have hnr : ¬ Hp.Reachable x z := by
      rintro ⟨_ | ⟨hh, _⟩⟩
      exacts [hxz rfl, hxiso _ hh]
    refine ⟨by rw [faceCount_sup_edge_of_not_reachable Hp hxz (hxiso z) hnr, ihface],
      fun u hu => ?_⟩
    obtain rfl | hup := List.mem_cons.mp hu
    · exact Reachable.refl _
    · have hadjxz : (Hp ⊔ edge x z).Adj x z := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxz⟩)
      exact hadjxz.reachable.trans ((ihreach u hup).mono le_sup_left)

theorem jvp_addWalk_faceCount {V : Type*} [Finite V] {G : SimpleGraph V} :
    ∀ {x y : V} (q : G.Walk x y) (H : SimpleGraph V), q.IsPath →
      (∀ u ∈ q.support, ∀ w, ¬ H.Adj u w) →
      faceCount (H ⊔ q.toSubgraph.spanningCoe) = faceCount H ∧
        (∀ u ∈ q.support, (H ⊔ q.toSubgraph.spanningCoe).Reachable x u) :=
  fun q H hpath hiso => jcx_addWalk_faceCount q H hpath fun u hu _ => hiso u hu

theorem jcx_faceCount_deleteCycle {V : Type*} [Finite V]
    (K : SimpleGraph V) {v : V} (p : K.Walk v v) (hp : p.IsCycle)
    (hiso : ∀ u ∈ p.support, u ≠ v →
      ∀ w, ¬ (K.deleteEdges p.toSubgraph.edgeSet).Adj u w) :
    faceCount (K.deleteEdges p.toSubgraph.edgeSet) + 1 = faceCount K := by
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ z _ hadj q =>
    obtain ⟨hqpath, hvzq⟩ := (Walk.cons_isCycle_iff q hadj).mp hp
    set S := (Walk.cons hadj q).toSubgraph with hS
    obtain ⟨hqface, hqreach⟩ := jcx_addWalk_faceCount q (K.deleteEdges S.edgeSet) hqpath
      fun u hu => hiso u (List.mem_cons_of_mem _ hu)
    have hKeq : K = K.deleteEdges S.edgeSet ⊔ q.toSubgraph.spanningCoe ⊔ edge v z := by
      rw [sup_assoc, ← jvp_consSpanningCoe hadj q, deleteEdges, ← Subgraph.edgeSet_spanningCoe,
        fromEdgeSet_edgeSet, sdiff_sup_cancel S.spanningCoe_le]
    have hnadj : ¬ (K.deleteEdges S.edgeSet ⊔ q.toSubgraph.spanningCoe).Adj v z := by
      rintro (h | h)
      · exact (deleteEdges_adj.mp h).2 (by simp [hS])
      · exact hvzq (Walk.adj_toSubgraph_iff_mem_edges.mp h)
    conv_rhs => rw [hKeq]
    rw [faceCount_sup_edge_of_reachable _ hadj.ne hnadj (hqreach v q.end_mem_support).symm, hqface]

theorem jvp_faceCount_deleteCycle {V : Type*} [Finite V]
    (K : SimpleGraph V) [LocallyFinite K] (hcyc : K.IsCycles)
    {v : V} (p : K.Walk v v) (hp : p.IsCycle) :
    faceCount (K.deleteEdges p.toSubgraph.edgeSet) + 1 = faceCount K := by
  refine jcx_faceCount_deleteCycle K p hp fun u hu _ w hadjw => ?_
  rw [deleteEdges_adj] at hadjw
  obtain ⟨hKadj, hnotin⟩ := hadjw
  have huv : u ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr hu
  exact hnotin ((hp.adj_toSubgraph_iff_of_isCycles hcyc huv w).mpr hKadj)

theorem jvp_isCycles_deleteCycle_isCycles {V : Type*}
    {K : SimpleGraph V} [LocallyFinite K] (hcyc : K.IsCycles)
    {v : V} (p : K.Walk v v) (hp : p.IsCycle) :
    (K.deleteEdges p.toSubgraph.edgeSet).IsCycles := by
  rintro u ⟨w, hw⟩
  rw [mem_neighborSet, deleteEdges_adj] at hw
  have hunotp : u ∉ p.support := fun hin =>
    hw.2 ((hp.adj_toSubgraph_iff_of_isCycles hcyc (p.mem_verts_toSubgraph.mpr hin) w).mpr hw.1)
  have heq : (K.deleteEdges p.toSubgraph.edgeSet).neighborSet u = K.neighborSet u :=
    Set.ext fun _ => deleteEdges_adj.trans
      (and_iff_left fun h => hunotp (Walk.mem_support_of_adj_toSubgraph h))
  rw [heq]
  exact hcyc ⟨w, hw.1⟩

theorem jvp_ncard_deleteCycle_lt {V : Type*} [Finite V]
    {K : SimpleGraph V} {v : V} (p : K.Walk v v) (hp : p.IsCycle) :
    (K.deleteEdges p.toSubgraph.edgeSet).edgeSet.ncard < K.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  have h : s(v, p.snd) ∈ p.toSubgraph.edgeSet := p.toSubgraph_adj_snd hp.not_nil
  exact Set.ncard_lt_ncard
    ⟨Set.sdiff_subset, fun hc => (hc (p.toSubgraph.edgeSet_subset h)).2 h⟩ (Set.toFinite _)

/-- One step of **Veblen's theorem** (O. Veblen, 1912) for graphs whose vertices all have degree
zero or two: a nonempty such graph has a subgraph of the same kind with fewer edges and face count
one less (obtained by deleting a cycle). -/
theorem jvp_isCycles_veblenStep {V : Type*} [Finite V]
    (K : SimpleGraph V) [LocallyFinite K] (hcyc : K.IsCycles) (hne : K.edgeSet.Nonempty) :
    ∃ K' : SimpleGraph V, K' ≤ K ∧ K'.IsCycles ∧
      K'.edgeSet.ncard < K.edgeSet.ncard ∧ faceCount K' + 1 = faceCount K := by
  classical
  obtain ⟨e, he⟩ := hne
  obtain ⟨a, b⟩ := e
  rw [SimpleGraph.mem_edgeSet] at he
  have hn : (K.neighborSet a).Nonempty := ⟨b, he⟩
  obtain ⟨p, hpc, _⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (v := a) (c := K.connectedComponentMk a) rfl hn
  refine ⟨K.deleteEdges p.toSubgraph.edgeSet, deleteEdges_le _,
    jvp_isCycles_deleteCycle_isCycles hcyc p hpc,
    jvp_ncard_deleteCycle_lt p hpc, jvp_faceCount_deleteCycle K hcyc p hpc⟩

theorem jvp_isCycles_even {V : Type*} {K : SimpleGraph V} (hcyc : K.IsCycles)
    (v : V) : Even (Nat.card (K.neighborSet v)) := by
  rw [Nat.card_coe_set_eq]
  by_cases hn : (K.neighborSet v).Nonempty
  · rw [hcyc hn]; exact ⟨1, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hn
    rw [hn, Set.ncard_empty]; exact ⟨0, rfl⟩

theorem jvp_veblen_note {V : Type*} [Finite V]
    (K : SimpleGraph V) [LocallyFinite K] (hcyc : K.IsCycles) (hne : K.edgeSet.Nonempty) :
    (∃ K' : SimpleGraph V, K' ≤ K ∧ K'.IsCycles ∧
        K'.edgeSet.ncard < K.edgeSet.ncard ∧ faceCount K' + 1 = faceCount K) ∧
      (∀ v : V, Even (Nat.card (K.neighborSet v))) :=
  ⟨jvp_isCycles_veblenStep K hcyc hne, jvp_isCycles_even hcyc⟩

end Lattice

end StatMech
