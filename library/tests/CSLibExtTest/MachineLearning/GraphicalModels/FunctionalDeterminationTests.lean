/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.FunctionalDetermination

/-!
# Tests for functional determination

On the two-node graph with the single edge `0 → 1`:

* a deterministic node without parents is determined by the empty observation;
* a node outside `F` and outside `Z` is not determined, even when its parent is;
* a deterministic node whose only parent is a deterministic root is determined by the empty
  observation;
* an observed node is determined whatever `F` is.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.FunctionalDeterminationTest

open Cslib.Algorithms.Lean

/-- The graph on `Fin 2` with the single edge `0 → 1`. -/
def edgeGraph : DirectedAdjacency (Fin 2) where
  vertices := [0, 1]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency := fun v => if v = 0 then [1] else []

theorem edgeGraph_edge_iff (x y : Fin 2) : edgeGraph.Edge x y ↔ x = 0 ∧ y = 1 := by
  revert x y
  unfold DirectedAdjacency.Edge edgeGraph
  decide

theorem edgeGraph_isAcyclic : TopologicalSort.IsAcyclic edgeGraph := by
  rintro ⟨c, hc⟩
  obtain ⟨hne, -, hchain, hclose, -⟩ := (TopologicalSort.directedCycleIn_iff _ _ _).1 hc
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = 1 := ((edgeGraph_edge_iff _ _).1 hclose).2
  cases rest with
  | nil =>
    have h0 : a = 0 := ((edgeGraph_edge_iff _ _).1 hclose).1
    rw [ha] at h0
    exact absurd h0 (by decide)
  | cons b rest =>
    have h0 : a = 0 := ((edgeGraph_edge_iff a b).1 hchain.rel).1
    rw [ha] at h0
    exact absurd h0 (by decide)

/-- A deterministic node without parents is determined by the empty observation. -/
example : (0 : Fin 2) ∈ determined edgeGraph edgeGraph_isAcyclic {0} ∅ := by
  rw [mem_determined]
  refine Or.inr ⟨Set.mem_singleton 0, fun u hu => ?_⟩
  exact absurd ((edgeGraph_edge_iff u 0).1 (Digraph.mem_parentsOf.1 hu)).2 (by decide)

/-- A node outside `F` and `Z` is not determined, although its parent is. -/
example : (1 : Fin 2) ∉ determined edgeGraph edgeGraph_isAcyclic {0} ∅ := by
  rw [mem_determined]
  rintro (h | ⟨h, -⟩) <;> simp at h

/-- A deterministic node whose only parent is a deterministic root is determined by the empty
observation. -/
example : (1 : Fin 2) ∈ determined edgeGraph edgeGraph_isAcyclic {0, 1} ∅ := by
  rw [mem_determined]
  refine Or.inr ⟨by simp, fun u hu => ?_⟩
  have hu0 : u = 0 := ((edgeGraph_edge_iff u 1).1 (Digraph.mem_parentsOf.1 hu)).1
  subst hu0
  rw [mem_determined]
  refine Or.inr ⟨by simp, fun w hw => ?_⟩
  exact absurd ((edgeGraph_edge_iff w 0).1 (Digraph.mem_parentsOf.1 hw)).2 (by decide)

/-- An observed node is determined, with no deterministic node. -/
example : (1 : Fin 2) ∈ determined edgeGraph edgeGraph_isAcyclic ∅ {1} :=
  mem_determined.2 (Or.inl (Set.mem_singleton 1))

end Cslib.MachineLearning.GraphicalModels.FunctionalDeterminationTest
