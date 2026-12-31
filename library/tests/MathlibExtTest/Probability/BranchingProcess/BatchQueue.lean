/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.BatchQueue

open BatchQueue

-- A repeated initial entry and an empty batch preserve the order of the queue.
example : run [1, 1] [[2, 1], [], [3]] = some ([1, 1, 2], [1, 3]) := by decide

example (removed left : List ℕ) (h : run [1, 1] [[2, 1], [], [3]] = some (removed, left)) :
    removed ++ left = [1, 1, 2, 1, 3] ∧ (left.length : ℤ) = 2 :=
  (run_conservation [1, 1] [[2, 1], [], [3], [4]]).2.2 3 (by decide) removed left h

-- The second step empties the queue. The third batch cannot restart it.
example : ∃ removed, run [7] [[1], []] = some (removed, []) :=
  ((run_iff_prefix_totals_pos [7] [[1], [], [9]]).1 2 (by decide)).2.mpr (by decide)

example : run [7] [[1], [], [9]] = none := by decide

-- The signed walk remains defined after failure, even when the queue starts empty.
example : total ([] : List ℕ) [[]] 1 = -1 := by decide

example {α : Type*} (bs : List (List α)) : ∃ removed, run [] (bs.take 0) = some (removed, []) :=
  (run_iff_prefix_totals_pos [] bs).2.2.mpr rfl
