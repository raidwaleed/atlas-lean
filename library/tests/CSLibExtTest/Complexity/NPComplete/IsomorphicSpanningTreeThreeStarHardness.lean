/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarHardness
import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarNPComplete

/-! # Tests for the reduction to ISOMORPHIC SPANNING TREE for 3-stars -/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

open IsomorphicSpanningTree (IsomorphicSpanningTreeInstance IsomorphicSpanningTreeFeasible)
open SimpleGraph

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    isomorphicSpanningTreeThreeStarDec :=
  satDec_polyManyOneRed_isomorphicSpanningTreeThreeStar

-- The path `0, 1, 2` becomes a graph on `7` vertices and the 3-star with two legs.
example : toStar (3, [(0, 1), (1, 2)]) = (7, [(0, 1), (1, 2), (0, 3), (1, 3), (2, 3), (3, 4),
    (4, 5), (5, 6)], 7, [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6)]) := by decide

-- The path is its own partition, so the new instance has a spanning 3-star.
example : IsomorphicSpanningTreeFeasible (toStar (3, [(0, 1), (1, 2)])) := by
  have h : toStar (3, [(0, 1), (1, 2)]) = target 3 [(0, 1), (1, 2)] := by
    unfold toStar; rw [ite_eq_left (by decide)]
  rw [h]
  refine feasible_target (by decide) (by decide) ⟨[[0, 1, 2]], by decide, by decide, ?_⟩
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  exact ⟨0, by simp, 1, by simp, 2, by simp, by decide, by decide, by decide,
    (fromRel_adj _ _ _).mpr ⟨by decide, by simp⟩, (fromRel_adj _ _ _).mpr ⟨by decide, by simp⟩⟩

-- Six vertices with the three edges `0 1`, `2 3` and `4 5` have no partition, since no two edges
-- share a vertex: they become an instance without a spanning 3-star.
example : ¬ IsomorphicSpanningTreeFeasible (toStar (6, [(0, 1), (2, 3), (4, 5)])) := by
  intro h
  have hr : ready (6, [(0, 1), (2, 3), (4, 5)]) = true := by decide
  have hw : WellFormed (toStar (6, [(0, 1), (2, 3), (4, 5)])) := by
    unfold toStar
    rw [ite_eq_left hr]
    exact wellFormed_target ((ready_iff _).mp hr).1 rfl
  obtain ⟨T, hT, -, hp⟩ := ((toStar_iff _).mp ⟨hw, h⟩).2
  obtain ⟨t, ht, -⟩ := List.mem_flatten.mp (hT.mem_iff.mpr (List.mem_finRange (0 : Fin 6)))
  obtain ⟨x, -, y, -, z, -, -, -, hxz, hA, hB⟩ := hp t ht
  have e1 := ((fromRel_adj _ _ _).mp hA).2
  have e2 := ((fromRel_adj _ _ _).mp hB).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at e1 e2
  simp only [ne_eq, Fin.ext_iff] at hxz
  omega

-- A number of vertices not divisible by `3`, more than twice as many vertices as edges, and an
-- edge listed in both orientations give `(0, [(0, 0)], 0, [])`.
example : toStar (4, [(0, 1), (1, 2), (2, 3)]) = (0, [(0, 0)], 0, []) := by decide
example : toStar (9, [(0, 1), (1, 2)]) = (0, [(0, 0)], 0, []) := by decide
example : toStar (3, [(0, 1), (1, 0), (1, 2)]) = (0, [(0, 0)], 0, []) := by decide

-- The empty bitstring does not decode to an instance, so it is a no-instance.
example : isomorphicSpanningTreeThreeStarDec [] = false := by
  have h : BitstringEncoding.bitDecode (α := IsomorphicSpanningTreeInstance) [] = none := by
    decide
  rw [isomorphicSpanningTreeThreeStarDec, h]

example : Cslib.Complexity.NPComplete isomorphicSpanningTreeThreeStarDec :=
  isomorphicSpanningTreeThreeStar_npComplete

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar
