/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessMemNP

/-! # Certificate checks for weighted tardiness on the three-machine robot flow shop -/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

example : robotFlowShopThreeMachinesWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  robotFlowShopThreeMachinesWeightedTardiness_mem_NP

-- No jobs, no cost.
example : check (([], 0), []) = true := by decide

-- Both transports take zero time. Completion at 3 with due date 1 gives a tardiness of 2.
-- With weight 3 the cost is 6.
private def sample : Starts := (0, 1, 1, 2, 2)

example : check (([(0, 0, 1, 3)], 6), [sample]) = true := by decide

-- The same schedule exceeds the budget 5.
example : check (([(0, 0, 1, 3)], 5), [sample]) = false := by decide

-- A missing entry gives every step the start 0, which breaks the order of the steps.
example : check (([(0, 0, 1, 3)], 6), []) = false := by decide

-- Repeating a schedule for two identical jobs is not allowed.
example : check (([(0, 0, 1, 3), (0, 0, 1, 3)], 12), [sample, sample]) = false := by decide

-- One time unit later, the second job costs 9, so the total is 15.
example : check (([(0, 0, 1, 3), (0, 0, 1, 3)], 15), [sample, (1, 2, 2, 3, 3)]) = true := by decide

-- The first transports occupy the time units `{1, 2}` and `{2}`, so they collide.
example : check (([(2, 0, 9, 1), (1, 0, 9, 1)], 0), [(0, 1, 3, 4, 4), (1, 2, 4, 5, 5)]) =
    false := by decide

-- With a first transport of length 1 for the first job, the same starts pass.
example : check (([(1, 0, 9, 1), (1, 0, 9, 1)], 0), [(0, 1, 3, 4, 4), (1, 2, 4, 5, 5)]) =
    true := by decide

example : Apart 2 0 1 4 := .inl rfl

example : ¬ Apart 2 1 1 4 := by decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
