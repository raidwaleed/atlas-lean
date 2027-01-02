/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ShiftBriberyBordaMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

example : shiftBriberyBordaDec ∈ Cslib.Complexity.NP := shiftBriberyBorda_mem_NP

-- No candidate enumeration is needed for an empty electorate, even when m is large.
example : check (2 ^ 100, 7, [], 0) [] := by
  simp [check, WellFormed]

-- Candidate 2 passes candidate 1 but not candidate 0. Compute points as in `borda_points`.
example : 4 - 1 - (shift [0, 1, 2, 3] 2 1).idxOf 1 = 1 := by decide

example : ¬ 4 - 1 - (shift [0, 1, 2, 3] 2 1).idxOf 1 = 2 := by decide

example : ¬ check (4, 2, [([0, 1, 2, 3], [1, 2])], 1) [1] := by
  simp only [check, WellFormed, isVote_iff]
  decide

-- Shifting both places gives the preferred candidate the maximum two points.
example : check (3, 2, [([0, 1, 2], [2, 5])], 5) [2] := by
  simp only [check, WellFormed, isVote_iff]
  decide

example : price [2, 5] 2 = 5 ∧
    [0, 1, 2].map (fun d => [3 - 1 - (shift [0, 1, 2] 2 2).idxOf d]) = [[1], [0], [2]] := by
  decide

-- The shift must be affordable, and every voter needs a shift.
example : ¬ check (3, 2, [([0, 1, 2], [2, 5])], 4) [2] := by
  simp only [check, WellFormed, isVote_iff]
  decide

example : ¬ check (3, 2, [([0, 1, 2], [2, 5])], 5) [] := by
  simp [check]

-- Only the second voter shifts. A tie for first place suffices.
example : check (2, 1, [([0, 1], [3]), ([0, 1], [1])], 1) [0, 1] := by
  simp only [check, WellFormed, isVote_iff]
  decide

-- A decreasing price list invalidates the election even if the shift would win.
example : ¬ check (3, 2, [([0, 1, 2], [5, 2])], 5) [2] := by
  simp only [check, WellFormed, isVote_iff]
  decide

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
