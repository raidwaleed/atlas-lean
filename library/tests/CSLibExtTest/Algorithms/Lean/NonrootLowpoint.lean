/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.NonrootLowpoint
import Mathlib.Tactic.FinCases

/-! # A triangle attached at a nonroot cut vertex -/

namespace Cslib.Algorithms.Lean.NonrootLowpointTests

open DepthFirstSearch UndirectedDepthFirstSearch

private def lists : DirectedAdjacency (Fin 4) where
  vertices := [0, 1, 2, 3]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency x :=
    if x = 0 then [1] else if x = 1 then [0, 2, 3] else if x = 2 then [1, 3] else [2, 1]

private def G := SimpleGraph.fromRel lists.Edge

private def result : SearchState (Fin 4) where
  number := Function.update (Function.update (Function.update
    (Function.update (fun _ => 0) 0 1) 1 2) 2 3) 3 4
  counter := 4
  parents := [(1, 0), (2, 1), (3, 2)]
  fronds := [(3, 1)]

-- The frond 3 ⇢ 1 gives equality at the arc 1 → 2. Vertex 3 is a tree leaf.
example : result.lowpt 2 = result.number 1 ∧ G.IsCutVertex 1 ∧ ¬ G.IsCutVertex 3 := by
  have ha : IsAdjacencyStructure G lists := by
    constructor
    · intro x; fin_cases x <;> decide
    · intro x y; rw [G, SimpleGraph.fromRel_adj]; unfold DirectedAdjacency.Edge
      fin_cases x <;> fin_cases y <;> decide
  have hc : G.Connected := by
    refine (G.connected_iff_exists_forall_reachable).mpr ⟨1, fun x => ?_⟩
    by_cases hx : x = 1
    · subst x; exact .refl _
    apply SimpleGraph.Adj.reachable
    apply (ha.edge_iff 1 x).mp
    fin_cases x <;> simp_all [DirectedAdjacency.Edge, lists]
  have run : IsSearchResult lists 0 result :=
    .intro (.tree (by decide) (.intro (.skip (by decide) (by decide)
      (.tree (by decide) (.intro (.skip (by decide) (by decide)
        (.tree (by decide) (.intro (.skip (by decide) (by decide)
          (.frond (by decide) (by decide) (by decide) .nil))) .nil)))
        (.skip (by decide) (by decide) .nil)))) .nil)
  have eq : result.lowpt 2 = result.number 1 := by
    unfold SearchState.lowpt
    refine le_antisymm (Nat.sInf_le (Or.inr ⟨3, 1, .single (by simp [ParentRel, result]),
      by decide, rfl⟩)) ?_
    apply le_csInf
    · exact ⟨_, Or.inl rfl⟩
    rintro _ (rfl | ⟨x, y, _, hf, rfl⟩)
    · decide
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hf)
      exact le_rfl
  refine ⟨eq, (run.isCutVertex_iff_lowpt ha hc (by decide : (1 : Fin 4) ≠ 0)).mpr
    ⟨2, by simp [ParentRel, result], eq.ge⟩, ?_⟩
  rw [run.isCutVertex_iff_lowpt ha hc (by decide : (3 : Fin 4) ≠ 0)]
  simp [ParentRel, result]

end Cslib.Algorithms.Lean.NonrootLowpointTests
