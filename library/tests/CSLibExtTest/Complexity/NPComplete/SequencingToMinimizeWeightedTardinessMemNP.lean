/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

open MetaMathlibExt BitstringEncoding

example : sequencingToMinimizeWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  sequencingToMinimizeWeightedTardiness_mem_NP

-- Equal job descriptions still represent two different jobs. The second one costs six.
example : check ([(2, 3, 2), (2, 3, 2)], 6) [0, 2] = true := by decide

-- The lookup default cannot supply a missing start, even when zero would work.
example : check ([(1, 1, 2), (1, 1, 2)], 1) [1, 0] = true := by decide
example : check ([(1, 1, 2), (1, 1, 2)], 1) [1] = false := by decide

-- Omitting a job cannot hide an overlap.
example : check ([(1, 1, 2), (1, 1, 2)], 1) [0] = false := by decide
example : check ([(1, 1, 2), (1, 1, 2)], 1) [0, 0] = false := by decide
example : check ([(2, 1, 3), (1, 1, 3)], 1) [0, 1] = false := by decide

-- The bound is sufficient for the unweighted lateness but not the weighted one.
example : check ([(3, 2, 1)], 3) [0] = false := by decide

example : check ([], 1) [] = true := by decide

-- Each charge is individually affordable but the sum exceeds the budget.
example : check ([(2, 1, 1), (2, 1, 1)], 3) [0, 2] = false := by decide

example : check ([(1, 0, 1)], 1) [0] = false := by decide

-- Empty job list and a noncanonical binary encoding of the positive budget two.
example : sequencingToMinimizeWeightedTardinessDec [false, false] = true := by
  have h : bitDecode (α := Input) [false, false] = some ([], 2) := by decide
  simp only [sequencingToMinimizeWeightedTardinessDec, h, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ => 0, ?_, ?_⟩
  · exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  · simp [Task]

example : sequencingToMinimizeWeightedTardinessDec [] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
