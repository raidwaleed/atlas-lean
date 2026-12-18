/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.UndirectedDepthFirstSearchComplete

/-! # Tests for Hopcroft–Tarjan undirected depth-first search correctness -/

namespace Cslib.Algorithms.Lean.UndirectedDepthFirstSearch.Tests

private def triTailAdj : Fin 4 → List (Fin 4)
  | 0 => [1, 2]
  | 1 => [0, 2]
  | 2 => [0, 1, 3]
  | 3 => [2]

private def triTailGraph : SimpleGraph (Fin 4) where
  Adj u v := v ∈ triTailAdj u
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

private def triTailDirected : DirectedAdjacency (Fin 4) where
  vertices := [0, 1, 2, 3]
  vertices_complete := by decide
  vertices_nodup := by decide
  adjacency := triTailAdj

private lemma triTail_isAdj : IsAdjacencyStructure triTailGraph triTailDirected := by
  refine ⟨fun v => by revert v; decide, fun v w => ?_⟩
  simp [DirectedAdjacency.Edge, triTailDirected, triTailGraph]

/-- Positive test: on a connected 4-vertex graph (triangle `0-1-2` plus tail `2-3`),
`exists_isSearchResult_and_eq_dfs` produces a search result matching the explicit `Call`/`Scan`
trace `[(1, 0), (2, 1), (3, 2)]` and numbering `[1, 2, 3, 4]`. -/
example :
    ∃ τ, IsSearchResult triTailDirected 0 τ ∧
      τ.number 0 = 1 ∧ τ.number 1 = 2 ∧ τ.number 2 = 3 ∧ τ.number 3 = 4 ∧
      τ.parents = [(1, 0), (2, 1), (3, 2)] ∧
      τ.parents = (DepthFirstSearch.dfs triTailDirected [0]).parents ∧
      (∀ v : Fin 4, v ∈ (DepthFirstSearch.dfs triTailDirected [0]).preorder ∧
        τ.number v = (DepthFirstSearch.dfs triTailDirected [0]).preorder.idxOf v + 1) := by
  have h0 : ∀ v : Fin 4, triTailGraph.Reachable 0 v := fun
    | 0 => SimpleGraph.Reachable.refl 0
    | 1 => SimpleGraph.Adj.reachable (by simp [triTailGraph, triTailAdj])
    | 2 => SimpleGraph.Adj.reachable (by simp [triTailGraph, triTailAdj])
    | 3 => (SimpleGraph.Adj.reachable (v := 2) (by simp [triTailGraph, triTailAdj])).trans
        (SimpleGraph.Adj.reachable (by simp [triTailGraph, triTailAdj]))
  have hconn : triTailGraph.Connected := ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  obtain ⟨_, hspec⟩ :=
    exists_isSearchResult_and_eq_dfs triTailGraph hconn triTailDirected triTail_isAdj 0
  let num : Fin 4 → ℕ := fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
  let τ : SearchState (Fin 4) := ⟨num, 4, [(1, 0), (2, 1), (3, 2)], [(2, 0)]⟩
  have hres : IsSearchResult triTailDirected 0 τ := by
    apply Call.intro
    -- Scan adj 0 = [1, 2]: 1 is tree, 2 is skip
    apply Scan.tree rfl
    · apply Call.intro
      -- Scan adj 1 = [0, 2]: 0 is skip (father), 2 is tree
      apply Scan.skip (by decide) (by decide)
      apply Scan.tree (by decide)
      · apply Call.intro
        -- Scan adj 2 = [0, 1, 3]: 0 is frond, 1 is skip (father), 3 is tree
        apply Scan.frond (by decide) (by decide) (by decide)
        apply Scan.skip (by decide) (by decide)
        apply Scan.tree (by decide)
        · apply Call.intro
          -- Scan adj 3 = [2]: 2 is skip (father)
          apply Scan.skip (by decide) (by decide)
          exact Scan.nil
        · exact Scan.nil
      · exact Scan.nil
    · apply Scan.skip (by decide) (by decide)
      have hnum_eq : Function.update (Function.update (Function.update (Function.update
          (fun _ : Fin 4 => 0) 0 1) 1 2) 2 3) 3 4 = num := by
        funext x; match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      simpa [τ, hnum_eq] using (Scan.nil (adj := triTailDirected) (v := (0 : Fin 4))
        (u := none) (σ := τ))
  obtain ⟨hnum, hpar⟩ := hspec τ hres
  exact ⟨τ, hres, rfl, rfl, rfl, rfl, rfl, hpar, hnum⟩

private def disconnAdj : Fin 3 → List (Fin 3)
  | 0 => [1]
  | 1 => [0]
  | 2 => []

private def disconnDirected : DirectedAdjacency (Fin 3) where
  vertices := [0, 1, 2]
  vertices_complete := by decide
  vertices_nodup := by decide
  adjacency := disconnAdj

/-- Negative boundary test: dropping connectedness allows isolated vertex `2` to be omitted from
`preorder` when starting from `0`. -/
example : (2 : Fin 3) ∉ (DepthFirstSearch.dfs disconnDirected [0]).preorder := by
  intro hmem
  obtain ⟨r, hr, hreach⟩ :=
    (DepthFirstSearch.mem_preorder_iff_reachable disconnDirected [0] 2).mp hmem
  simp only [List.mem_singleton] at hr
  subst hr
  have hle : ∀ {x : Fin 3}, disconnDirected.Reachable 0 x → x = 0 ∨ x = 1 := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hedge ih =>
      rcases ih with rfl | rfl
      · simp [DirectedAdjacency.Edge, disconnDirected, disconnAdj] at hedge
        exact Or.inr hedge
      · simp [DirectedAdjacency.Edge, disconnDirected, disconnAdj] at hedge
        exact Or.inl hedge
  rcases hle hreach with h | h <;> cases h

end Cslib.Algorithms.Lean.UndirectedDepthFirstSearch.Tests
