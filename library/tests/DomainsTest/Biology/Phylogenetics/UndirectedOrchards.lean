/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.UndirectedOrchards
import Mathlib.Tactic.FinCases

/-!
# Tests for undirected orchard networks and orchard orientations
-/

namespace DomainsTest.Biology.Phylogenetics.UndirectedOrchards

open Domains.Biology.Phylogenetics.UndirectedOrchards WantedExt.Biology.OrchardNetworksWanted

-- The network with a single vertex, labelled by the only taxon.
private def point : UNetworkData (Fin 1) (Fin 1) where
  vertices := Finset.univ
  graph := ⊥
  taxa := Finset.univ
  label := some

private theorem udegree_point (v : Fin 1) : udegree point v = 0 := by
  classical
  rw [udegree, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [point]

private theorem point_isNetwork : IsUndirectedBinaryNetwork point := by
  refine ⟨fun u v h => by simp [point] at h, ⟨0, by simp [point]⟩,
    fun u _ v _ => by rw [Subsingleton.elim u v], fun v _ => Or.inl (by simp [udegree_point]),
    fun v => ?_, fun v a _ => Finset.mem_univ a, fun a => ?_⟩
  · simp only [IsULeaf, udegree_point, zero_le, and_true]
    simp [point, Fin.fin_one_eq_zero v]
  · simp only [point, Finset.mem_univ, Option.some.injEq, true_iff]
    exact ⟨a, rfl, fun y hy => hy⟩

-- The single vertex is an orchard.
example : IsUndirectedOrchard point point_isNetwork :=
  ⟨point, .refl, point_isNetwork, 0, by simp [point]⟩

-- The network with one edge between two leaves.
private def edge : UNetworkData (Fin 2) (Fin 2) where
  vertices := Finset.univ
  graph := ⊤
  taxa := Finset.univ
  label := some

private theorem udegree_edge (v : Fin 2) : udegree edge v = 1 := by
  classical
  rw [udegree, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨if v = 0 then 1 else 0, ?_⟩
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  change v ≠ w ↔ _
  fin_cases v <;> fin_cases w <;> simp

private theorem edge_isNetwork : IsUndirectedBinaryNetwork edge := by
  refine ⟨fun u v _ => by simp [edge], ⟨0, by simp [edge]⟩, fun u _ v _ => ?_,
    fun v _ => Or.inl (by simp [udegree_edge]), fun v => ?_, fun v a _ => Finset.mem_univ a,
    fun a => ?_⟩
  · exact (SimpleGraph.connected_top).preconnected u v
  · simp only [IsULeaf, udegree_edge, le_refl, and_true]
    simp [edge]
  · simp only [edge, Finset.mem_univ, Option.some.injEq, true_iff]
    exact ⟨a, rfl, fun y hy => hy⟩

-- Its two leaves form a reducible pair: their edge is the network's only edge.
example : IsUReduciblePair edge edge_isNetwork 0 1 := by
  refine ⟨by decide, ⟨by simp [edge], by simp [udegree_edge]⟩, ⟨by simp [edge], by
    simp [udegree_edge]⟩, Or.inr (Or.inr ⟨by simp [edge], fun u w h => ?_⟩)⟩
  have huw : u ≠ w := h
  fin_cases u <;> fin_cases w <;> simp_all [Sym2.eq_swap]

-- The orientation of the single vertex: a root and an arc from it to the vertex.
private def pointOrientation : NetworkData (Fin 1 ⊕ Fin 2) (Fin 1) where
  vertices := {Sum.inr 0, Sum.inl 0}
  graph := ⟨fun p q => p = Sum.inr 0 ∧ q = Sum.inl 0⟩
  root := Sum.inr 0
  taxa := Finset.univ
  label := Sum.elim some fun _ => none

example : IsOrientation point point_isNetwork pointOrientation := by
  refine ⟨rfl, rfl, fun u => rfl, fun i => rfl, Or.inr ⟨fun a b h => by simp [point] at h, 0,
    by simp [point], rfl, fun p q => Iff.rfl⟩⟩

private theorem pointOrientation_adj {p q : Fin 1 ⊕ Fin 2} :
    pointOrientation.graph.Adj p q ↔ p = Sum.inr 0 ∧ q = Sum.inl 0 := Iff.rfl

private theorem indegree_pointOrientation (v : Fin 1 ⊕ Fin 2) :
    indegree pointOrientation v = if v = Sum.inl 0 then 1 else 0 := by
  classical
  rw [indegree]
  split_ifs with hv
  · rw [Finset.card_eq_one]
    refine ⟨Sum.inr 0, ?_⟩
    ext u
    simp only [Digraph.mem_parentsOf, pointOrientation_adj, hv, and_true, Finset.mem_singleton]
  · rw [Finset.card_eq_zero]
    ext u
    simp only [Digraph.mem_parentsOf, pointOrientation_adj, hv, and_false, Finset.notMem_empty]

private theorem outdegree_pointOrientation (v : Fin 1 ⊕ Fin 2) :
    outdegree pointOrientation v = if v = Sum.inr 0 then 1 else 0 := by
  classical
  rw [outdegree]
  split_ifs with hv
  · rw [Finset.card_eq_one]
    refine ⟨Sum.inl 0, ?_⟩
    ext w
    exact ⟨fun hw => by simpa [pointOrientation_adj, hv] using (Finset.mem_filter.mp hw).2,
      fun hw => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [pointOrientation_adj, hv] using hw⟩⟩
  · rw [Finset.card_eq_zero]
    ext w
    exact ⟨fun hw => absurd ((Finset.mem_filter.mp hw).2).1 hv, fun hw => by simp at hw⟩

private theorem pointOrientation_isNetwork : IsNetwork pointOrientation := by
  have hpath : ∀ {a b}, Relation.TransGen pointOrientation.graph.Adj a b →
      a = Sum.inr 0 ∧ b = Sum.inl 0 := by
    intro a b h
    induction h with
    | single h => exact h
    | tail _ h ih => exact absurd (ih.2.symm.trans h.1) (by simp)
  refine ⟨fun v h => absurd ((hpath h).1.symm.trans (hpath h).2) (by simp),
    fun u v h => ?_, by simp [pointOrientation], ?_, ?_, fun v hv hvr => ?_, fun v => ?_,
    fun v a _ => Finset.mem_univ a, fun a => ?_⟩
  · obtain ⟨rfl, rfl⟩ := h
    simp [pointOrientation]
  · rw [indegree_pointOrientation]
    simp [pointOrientation]
  · rw [outdegree_pointOrientation]
    simp [pointOrientation]
  · have hv' : v = Sum.inl 0 := by
      simp only [pointOrientation, Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.resolve_left hvr
    subst hv'
    right; right
    exact ⟨by simp [pointOrientation], by rw [indegree_pointOrientation]; simp,
      by rw [outdegree_pointOrientation]; simp⟩
  · rcases v with u | i
    · rw [Fin.fin_one_eq_zero u]
      simp only [IsLeaf, indegree_pointOrientation, outdegree_pointOrientation]
      simp [pointOrientation]
    · simp only [IsLeaf, indegree_pointOrientation]
      simp [pointOrientation]
  · rw [Fin.fin_one_eq_zero a]
    simp only [pointOrientation, Finset.mem_univ, true_iff]
    refine ⟨Sum.inl 0, rfl, fun y hy => ?_⟩
    rcases y with u | i
    · rw [Fin.fin_one_eq_zero u]
    · simp at hy

-- Two `insert`s that differ only in their decidable-equality instances agree.
private theorem insert_eq_insert (i₁ i₂ : DecidableEq (Fin 1 ⊕ Fin 2)) :
    @Insert.insert _ _ (@Finset.instInsert _ i₁) (Sum.inr 0)
        ({Sum.inl 0} : Finset (Fin 1 ⊕ Fin 2)) =
      @Insert.insert _ _ (@Finset.instInsert _ i₂) (Sum.inr 0) {Sum.inl 0} := by
  rw [Subsingleton.elim i₁ i₂]

-- The orientation of the single vertex is an orchard orientation: a single arc from the root to
-- the only leaf.
example : IsOrchardOrientation point point_isNetwork pointOrientation := by
  refine ⟨⟨rfl, rfl, fun u => rfl, fun i => rfl, Or.inr ⟨fun a b h => by simp [point] at h, 0,
    by simp [point], rfl, fun p q => Iff.rfl⟩⟩, ⟨pointOrientation_isNetwork, fun v hv => ?_⟩,
    pointOrientation_isNetwork, pointOrientation, .refl,
    pointOrientation_isNetwork, Sum.inl 0, by simp [pointOrientation], insert_eq_insert _ _,
    fun u v => Iff.rfl⟩
  rcases hv with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rcases v with u | i <;>
    simp_all [indegree_pointOrientation, outdegree_pointOrientation]

end DomainsTest.Biology.Phylogenetics.UndirectedOrchards
