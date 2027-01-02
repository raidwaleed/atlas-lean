/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP

/-!
# Sparse edge digraph certificates

A two-cycle embedded among isolated vertices needs only two certificate entries. Deleting either
vertex breaks the cycle, but ranks cannot increase all the way around it without a deletion.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph

private def sparse : FeedbackVertexSetEdgeDigraphInstance := (2 ^ 40, [(1, 0), (0, 1)], 1)

private theorem passes : Check sparse [0, 1] := by
  simp [Check, LineCondition, sparse, ends, rank]

example : Check sparse [1, 0] := by
  simp [Check, LineCondition, sparse, ends, rank]

example : ¬ Check sparse [1, 1] ∧ ¬ Check sparse [1, 2] := by
  simp [Check, sparse, ends, rank]

-- Deleting both vertices exceeds the bound.
example : ¬ Check sparse [0, 0] := by
  simp [Check, sparse, ends, rank]

-- Repeated input arcs are rejected.
example (T : List ℕ) : ¬ Check (2, [(0, 1), (0, 1)], 1) T := by
  simp [Check]

-- Three arcs of a rectangle without the fourth one do not form an edge digraph.
example (T : List ℕ) : ¬ Check (4, [(0, 1), (2, 1), (0, 3)], 1) T := by
  simp [Check, LineCondition]

-- Distinct vertices cannot stand for the same root arc.
example (T : List ℕ) : ¬ Check (4, [(0, 1), (0, 2), (1, 3), (2, 3)], 1) T := by
  simp [Check, LineCondition]

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode sparse).length ∧ v (bitEncode sparse, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 0 → v ([], w) ≠ true) := by
  classical
  obtain ⟨p, v, hv, h⟩ := feedbackVertexSetEdgeDigraph_mem_NP
  refine ⟨p, v, hv, (h _).mp ?_, fun w hw hyes => ?_⟩
  · simpa only [feedbackVertexSetEdgeDigraphDec, bitDecode_bitEncode, decide_eq_true_eq]
      using sound passes
  · have bad : feedbackVertexSetEdgeDigraphDec [] = false := rfl
    exact Bool.false_ne_true (bad.symm.trans ((h []).mpr ⟨w, hw, hyes⟩))

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP
