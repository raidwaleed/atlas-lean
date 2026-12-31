/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.SteinerMinCutSpec
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Steiner cuts read as multigraph cuts and as edge deletions -/

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted (IsSTEdgeCut)

-- Four parallel edges join 0 and 1, listed in both directions, and vertex 2 has degree two.
private def multigraph : Karger.State (Fin 3) where
  verts := [0, 1, 2]
  edges := [(0, 1), (1, 0), (0, 1), (1, 0), (0, 2), (2, 1)]

private def multiplicity (e : Sym2 (Fin 3)) : ℝ := if e = s(0, 1) then 4 else 1

private theorem multigraph_minCut : Karger.IsMinCut multigraph 2 := by
  refine ⟨?_, ?_⟩ <;> unfold Karger.IsCut <;> decide

-- The Steiner value over all three vertices is the minimum cut size of the multigraph.
example : steinerMinCutValue ⊤ multiplicity univ (by decide) = 2 := by
  have pos : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, 0 < multiplicity e := by
    intro e _
    unfold multiplicity
    split <;> norm_num
  have count : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, multiplicity e =
      multigraph.edges.countP fun p => s(p.1, p.2) = e := by
    have h : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
        (if e = s(0, 1) then 4 else 1) = multigraph.edges.countP fun p => s(p.1, p.2) = e := by
      decide
    intro e he
    rw [← h e he, multiplicity]
    split <;> norm_num
  obtain ⟨-, -, -, -, -, h, -⟩ :=
    steinerMinCut_spec ⊤ SimpleGraph.connected_top multiplicity pos univ (by decide)
  exact_mod_cast (h multigraph (by decide) (by decide) count 2).mp multigraph_minCut

-- Deleting both edges at the middle vertex of a path separates its ends. As the ends lie on the
-- same side, that vertex is no Steiner cut for them.
example : ¬ IsSteinerCut ({0, 2} : Finset (Fin 3)) {1} ∧
    IsSTEdgeCut (SimpleGraph.pathGraph 3) 0 2 (cutEdges (SimpleGraph.pathGraph 3) {1}) := by
  have neighbor : ∀ v, (SimpleGraph.pathGraph 3).Adj 0 v → v = 1 := by decide
  refine ⟨by unfold IsSteinerCut; decide, fun e he => ?_, fun ⟨p⟩ => ?_⟩
  · simp only [cutEdges, mem_coe, mem_filter, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  · cases p with
    | cons h _ =>
      obtain ⟨hadj, hkeep⟩ := SimpleGraph.deleteEdges_adj.mp h
      obtain rfl := neighbor _ hadj
      apply hkeep
      simp only [cutEdges, mem_coe, mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hadj, 1, by simp, 0, by simp, Sym2.eq_swap⟩

end Cslib.Algorithms.Lean.Graph
