/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME: NP membership tests

The tests run the certificate check on three tasks with (length, weight) `(1, 2)`, `(2, 1)` and
`(1, 1)`, started at times `0`, `0` and `1`. Two tasks run at each of the times `0` and `1`, and the
weighted completions are `1 · 2`, `2 · 1` and `2 · 1`, with sum `6`. With two processors and the
bound `6` the certificate `[0, 0, 1]` passes, and it gives a feasible schedule. It fails with one
processor and with the bound `5`. Starting the third task at `0` needs three processors, and
starting it at `2` needs the bound `7`. Instances that are not well formed fail.
-/

namespace CSLibExtTest.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP

open MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

-- The start times of the schedule `0, 0, 1`.
example : check ((2, [(1, 2), (2, 1), (1, 1)], 6), [0, 0, 1]) = true := by decide

-- The passing certificate gives a feasible schedule.
example : SchedulingToMinimizeWeightedCompletionTimeFeasible (2, [(1, 2), (2, 1), (1, 1)], 6) :=
  (check_sound _ [0, 0, 1] (by decide)).2

-- With one processor, two tasks still run at time `0`.
example : check ((1, [(1, 2), (2, 1), (1, 1)], 6), [0, 0, 1]) = false := by decide

-- The weighted completion time `6` exceeds the bound `5`.
example : check ((2, [(1, 2), (2, 1), (1, 1)], 5), [0, 0, 1]) = false := by decide

-- Three tasks run at time `0`; a missing start time is read as `0`.
example : check ((2, [(1, 2), (2, 1), (1, 1)], 6), [0, 0, 0]) = false := by decide

example : check ((2, [(1, 2), (2, 1), (1, 1)], 6), [0, 0]) = false := by decide

example : check ((3, [(1, 2), (2, 1), (1, 1)], 6), [0, 0]) = true := by decide

-- With the third task started at time `2`, the weighted completion time is `2 + 2 + 3 = 7`.
example : check ((2, [(1, 2), (2, 1), (1, 1)], 6), [0, 0, 2]) = false := by decide

example : check ((2, [(1, 2), (2, 1), (1, 1)], 7), [0, 0, 2]) = true := by decide

-- No processor, a task of length `0`, a task of weight `0` and the bound `0` are not well formed.
example : check ((0, [], 6), []) = false := by decide

example : check ((2, [(0, 2)], 6), [0]) = false := by decide

example : check ((2, [(1, 0)], 6), [0]) = false := by decide

example : check ((2, [], 0), []) = false := by decide

example : schedulingToMinimizeWeightedCompletionTimeDec ∈ Cslib.Complexity.NP :=
  schedulingToMinimizeWeightedCompletionTime_mem_NP

end CSLibExtTest.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP
