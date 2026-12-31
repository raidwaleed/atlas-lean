/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopMemNP

/-! # Tests for the three-processor unit-time no-wait job-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance)

example : threeProcessorUnitNoWaitJobShopDec ∈ Cslib.Complexity.NP :=
  threeProcessorUnitNoWaitJobShop_mem_NP

private def input : JobShopSchedulingInstance := (3, [[(1, 1), (1, 2)], [(1, 2)]], 3)

-- Unequal job lengths, simultaneous tasks on different processors, last finish at the deadline.
example : check input [1, 1] = true := by decide +kernel

-- The later task of the first job collides with the second job.
example : check input [1, 2] = false := by decide +kernel

-- The last start must be strictly below the deadline.
example : check input [2, 1] = false := by decide +kernel

-- A missing start time counts as `0`, and entries beyond the last job are ignored.
example : check input [1] = true := by decide +kernel

example : check input [1, 1, 7] = true := by decide +kernel

-- No jobs is allowed; an empty job is not.
example : check (3, [], 1) [] = true := by decide +kernel

example : check (3, [[]], 1) [0] = false := by decide +kernel

-- Malformed instances: two processors, deadline `0`, a task of length `2`, a processor outside
-- `{1, 2, 3}`, and consecutive tasks on one processor.
example : check (2, [[(1, 1)]], 1) [0] = false := by decide +kernel

example : check (3, [], 0) [] = false := by decide +kernel

example : check (3, [[(2, 1)]], 2) [0] = false := by decide +kernel

example : check (3, [[(1, 0)]], 1) [0] = false := by decide +kernel

example : check (3, [[(1, 4)]], 1) [0] = false := by decide +kernel

example : check (3, [[(1, 1), (1, 1)]], 2) [0] = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop
