/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionMemNP

/-! # Tests for the unit robot flow shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

example : robotFlowShopUnitReleaseTotalCompletionDec ∈ Cslib.Complexity.NP :=
  robotFlowShopUnitReleaseTotalCompletion_mem_NP

-- No jobs require no time.
example : check (([], 0), []) = true := by decide

-- A missing row and an extra row both fail, even at a generous bound.
example : check (([(0, 0)], 9), []) = false := by decide
example : check (([], 9), [(0, 1, 1)]) = false := by decide

-- One job without transport time completes at two.
example : check (([(0, 0)], 2), [(0, 1, 1)]) = true := by decide

-- Two identical jobs may touch at a robot handover. The bound is attained exactly.
example : check (([(0, 2), (0, 2)], 10), [(0, 1, 3), (1, 3, 5)]) = true := by decide
example : check (([(0, 2), (0, 2)], 9), [(0, 1, 3), (1, 3, 5)]) = false := by decide

-- A repeated row cannot bypass the machine checks.
example : check (([(0, 2), (0, 2)], 10), [(0, 1, 3), (0, 1, 3)]) = false := by decide

-- Even a zero-duration transport cannot occur strictly inside another transport.
example : check (([(0, 2), (0, 0)], 7), [(0, 1, 3), (1, 2, 2)]) = false := by decide

-- A release date is inclusive, and an earlier start is rejected.
example : check (([(5, 0)], 7), [(5, 6, 6)]) = true := by decide
example : check (([(5, 0)], 7), [(4, 6, 6)]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
