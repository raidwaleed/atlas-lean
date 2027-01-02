/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Sublist

open Cslib.Algorithms.Lean

/-- The two equal entries can be retained while deleting the intervening one. -/
example : (editDistance [1, 0, 1] [1, 1]).ret.distance = 1 := by
  have h := editDistance_add_length_of_sublist (show [1, 1].Sublist [1, 0, 1] by decide)
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- If all edits are needed to increase the length, even a marked repeated letter survives. -/
example (y : List ℕ) (h : (editDistance [1, 0, 1] y).ret.distance + 3 = y.length) :
    ∃ v : List ℕ, v.Sublist [1, 1] ∧ v.Sublist y ∧ 2 ≤ v.length := by
  obtain ⟨v, hv, hy, _, hl⟩ := exists_sublist_of_editDistance
    (show [1, 1].Sublist [1, 0, 1] by decide) y
  simp only [List.length_cons, List.length_nil] at hl
  exact ⟨v, hv, hy, by omega⟩
