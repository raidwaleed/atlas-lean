/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP

/-!
# Distance certificates for SHORTEST TOTAL PATH LENGTH SPANNING TREE

The mixed-orientation path `0 – 1 – 2` costs four. Two of those units belong to the
pair `(0, 2)`; a label that pays only for its first step cannot cover its second step.
-/

namespace CSLibExtTest.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP

open MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
open MetaMathlibExt.BitstringEncoding

private def path (b : ℕ) : Input := (3, [(0, 1), (2, 1)], b)

private def witness (d : ℕ) : Cert := ([(0, 1), (2, 1)], [[0, 1, d], [1, 0, 1], [2, 1, 0]])

private theorem path_pass : Pass (path 4) (witness 2) := by decide

example : ¬ Pass (path 3) (witness 2) := by decide

example : ¬ Pass (path 4) (witness 1) := by decide

-- A singleton needs one row but no edges.
example : Pass (1, [], 1) ([], [[0]]) := by decide

-- An omitted vertex cannot be ignored, even with a large budget.
example : ¬ Pass (4, [(0, 1), (2, 1)], 1000) (witness 2) := by decide

-- The NP verifier has a short witness for the path, and none for a truncated input.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode (path 4)).length ∧ v (bitEncode (path 4), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) ≠ true) := by
  obtain ⟨p, v, hv, h⟩ := shortestTotalPathLengthSpanningTree_mem_NP
  refine ⟨p, v, hv, (h _).mp ?_, fun w hw he => ?_⟩
  · simpa only [shortestTotalPathLengthSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
      using soundness path_pass
  · have ht : bitDecode (α := Input) [true] = none := rfl
    have ha := (h [true]).mpr ⟨w, hw, he⟩
    simp [shortestTotalPathLengthSpanningTreeDec, ht] at ha

end CSLibExtTest.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP
