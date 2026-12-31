/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopMemNP

/-! # Two-processor no-wait open-shop certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop

open OpenShopScheduling

example : twoProcessorNoWaitOpenShopDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitOpenShop_mem_NP

-- No jobs need no starts, but there must be two processors and a positive deadline.
example : check (2, [], 1) [] = true := by decide
example : check (2, [], 0) [] = false := by decide
example : check (3, [], 1) [] = false := by decide

-- One job: its task on processor `1` runs on `[0, 1)`, then its task on processor `0` on `[1, 3)`.
private def single : OpenShopSchedulingInstance := (2, [[2, 1]], 3)

example : check single [[1], [0]] = true := by decide

-- The other order also fits: processor `0` on `[0, 2)`, then processor `1` on `[2, 3)`.
example : check single [[0], [2]] = true := by decide

-- A gap between the two tasks of the job is rejected, even when the deadline is met.
example : check (2, [[2, 1]], 4) [[2], [0]] = false := by decide

-- A task ending after the deadline is rejected.
example : check (2, [[2, 1]], 2) [[0], [2]] = false := by decide

-- Two tasks of the job that overlap are rejected.
example : check single [[0], [1]] = false := by decide

-- A job that does not have exactly two tasks is rejected.
example : check (2, [[0]], 1) [[0], [0]] = false := by decide

-- Two jobs with zero lengths: they must start at different times on each processor.
private def twins : OpenShopSchedulingInstance := (2, [[0, 0], [0, 0]], 1)

example : check twins [[0, 1], [0, 1]] = true := by decide
example : check twins [[0, 0], [0, 0]] = false := by decide

-- A missing start reads as `0`, so it cannot evade the comparison of the two jobs.
example : check twins [[0], [0]] = false := by decide

-- Two jobs with different starts on processor `0`: the first task there must end by the start of
-- the other.
example : check (2, [[2, 0], [1, 1]], 3) [[0, 2], [2, 1]] = true := by decide
example : check (2, [[2, 0], [1, 1]], 3) [[0, 1], [2, 0]] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop
