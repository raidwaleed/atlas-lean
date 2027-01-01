/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the polynomial-time many-one reduction from SAT to FEEDBACK ARC SET on edge digraphs

* By the theorem there is a polynomial-time many-one map `f` from SAT that preserves the answer on
  every bit string. Its images of a satisfiable formula, of an unsatisfiable formula and of a bit
  string that encodes no formula are respectively yes-, no- and no-instances.
* The directed cycle of length two on `0` and `1` gives the directed four-cycle on `6, 1, 7, 2`
  together with the new cycle on `4` and `5` and isolated vertices `0` and `3`. With the old bound
  `1` the new bound is `2`, and an ordering with at most two backward arcs exists; with the old
  bound `0` the new bound is `1`, and no ordering has at most one backward arc.
* An entry `(0, 0)` of the arc list gives a malformed instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = feedbackArcSetEdgeDigraphDec (f x)) ∧
    feedbackArcSetEdgeDigraphDec (f (encodeCNF [[(0, true)]])) = true ∧
    feedbackArcSetEdgeDigraphDec (f (encodeCNF [[]])) = false ∧
    feedbackArcSetEdgeDigraphDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackArcSetEdgeDigraph
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

example : target (2, [(0, 1), (1, 0)], 1) =
    (8, [(4, 5), (5, 4), (6, 1), (1, 7), (7, 2), (2, 6)], 2) := by
  decide

example : WellFormed (target (2, [(0, 1), (1, 0)], 1)) ∧
    FeedbackArcSet.FeedbackArcSetFeasible (target (2, [(0, 1), (1, 0)], 1)) := by
  have hw : FeedbackArcSet.WellFormed (2, [(0, 1), (1, 0)], 1) := by
    unfold FeedbackArcSet.WellFormed
    decide
  refine (target_correct _).1 ⟨hw, [0, 1], by decide, by decide⟩

example : ¬ FeedbackArcSet.FeedbackArcSetFeasible (target (2, [(0, 1), (1, 0)], 0)) := by
  have hw : FeedbackArcSet.WellFormed (2, [(0, 1), (1, 0)], 0) := by
    unfold FeedbackArcSet.WellFormed
    decide
  rw [← feasible_iff hw, feasible_iff_rank hw]
  rintro ⟨r, h⟩
  have h := List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 h))
  have h₁ := h (0, 1) (by simp)
  have h₂ := h (1, 0) (by simp)
  simp only [decide_eq_true_eq] at h₁ h₂
  omega

example : ¬ WellFormed (target (1, [(0, 0)], 1)) := fun h =>
  absurd (wellFormed_of_target h.1) (by
    unfold FeedbackArcSet.WellFormed
    decide)

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
