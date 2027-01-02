/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreeAlignmentUnitMetricHardness

open MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric

/-- The empty collection admits arbitrarily long words, but its tree needs only one leaf. -/
example : WellFormed (ofLCS ([], 37)) ∧ TreeAlignmentUnitMetricFeasible (ofLCS ([], 37)) :=
  (ofLCS_iff _).mpr ⟨List.replicate 37 true, by simp, by simp⟩

/-- The two rows share the repeated letter twice. -/
example : let t := ofLCS ([[true, false, true], [true, true]], 2)
    WellFormed t ∧ TreeAlignmentUnitMetricFeasible t := by
  refine (ofLCS_iff _).mpr ⟨[true, true], by decide, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide

/-- A positive request with an empty row fails, even when the concatenation is long enough. -/
example : let t := ofLCS ([[], [true, false]], 1)
    ¬ (WellFormed t ∧ TreeAlignmentUnitMetricFeasible t) := by
  dsimp only
  rw [ofLCS_iff]
  rintro ⟨u, hu, hs⟩
  have he : u = [] := List.sublist_nil.mp (hs [] (by simp))
  simp [he] at hu

/-- An oversized bound fails even when all input letters are the same. -/
example : let t := ofLCS ([[true]], 37)
    ¬ (WellFormed t ∧ TreeAlignmentUnitMetricFeasible t) := by
  dsimp only
  rw [ofLCS_iff]
  rintro ⟨u, hu, hs⟩
  have h := (hs [true] (by simp)).length_le
  exact absurd (hu.trans h) (by decide)

/-- The reduction starts with the original SAT decision problem. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec treeAlignmentUnitMetricDec :=
  satDec_polyManyOneRed_treeAlignmentUnitMetric
