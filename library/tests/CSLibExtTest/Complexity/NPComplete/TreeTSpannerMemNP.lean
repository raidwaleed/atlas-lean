/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreeTSpannerMemNP

/-!
# TREE t-SPANNER verifier tests

A path with alternating edge orientations tests both branches of the bounded search.
The empty edge list distinguishes a singleton tree from a graph with no vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open MetaMathlibExt.BitstringEncoding

private def pathEdges : List (ℕ × ℕ) := [(0, 1), (2, 1), (2, 3), (4, 3)]

example : within 4 pathEdges 0 4 = true := by decide
example : within 3 pathEdges 0 4 = false := by decide
example : within 0 [] 0 0 = true := by decide
example : within 4 [] 0 1 = false := by decide

-- The extra edge in the opposite orientation needs four steps along the proposed tree.
example : verify 4 ((5, (4, 0) :: pathEdges), pathEdges, [0, 1, 2, 3, 4]) = true := by decide
example : verify 3 ((5, (4, 0) :: pathEdges), pathEdges, [0, 1, 2, 3, 4]) = false := by decide

-- A truncated frame decodes neither as an instance nor as a certificate.
example : treeTSpannerDec 4 [true] = false := by
  have hx : bitDecode (α := TreeTSpannerInstance) [true] = none := rfl
  simp [treeTSpannerDec, hx]

example : bitDecode (α := Edges × List ℕ) [true] = none := rfl

-- Check the rank count and require a strictly lower-ranked neighbor away from vertex zero.
example : verify 4 ((1, []), [], [0]) = true := by decide
example : verify 4 ((1, []), [], [0, 1]) = false := by decide
example : verify 4 ((5, pathEdges), pathEdges, [0, 1, 2, 3, 3]) = false := by decide

example : treeTSpannerDec 4 ∈ Cslib.Complexity.NP := treeTSpanner_mem_NP 4 le_rfl

example : treeTSpannerDec 4 (bitEncode ((0, []) : TreeTSpannerInstance)) = false := by
  simp only [treeTSpannerDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, T, -, ht, -⟩
  exact Nat.lt_irrefl 0 (Fin.pos_iff_nonempty.mpr ht.connected.nonempty)

example : treeTSpannerDec 4 (bitEncode ((1, []) : TreeTSpannerInstance)) = true := by
  simp only [treeTSpannerDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ⊥, bot_le, ?_, ?_⟩
  · refine ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩
  · intro u v
    simp [Subsingleton.elim u v]

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
