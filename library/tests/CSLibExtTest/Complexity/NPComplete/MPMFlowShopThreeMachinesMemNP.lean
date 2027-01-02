/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

example : mpmFlowShopThreeMachinesDec ∈ Cslib.Complexity.NP := mpmFlowShopThreeMachines_mem_NP

-- Jobs run concurrently on different machines, finishing exactly at the bound.
example : check (((1, [[2], [2]], 2), [[0, 1]]), [[0, 0]], [[0, 1]]) = true := by
  decide

-- A zero-duration last operation can start at the deadline, on a machine numbered above it.
example : check (((2, [[1, 0]], 1), [[0], [2]]), [[0], [1]], [[0], [2]]) = true := by
  decide

-- The third job has no entries, so it is read as starting at zero on machine 0, like the first.
example : check (((1, [[2], [2], [2]], 2), [[0, 1]]), [[0, 0]], [[0, 1]]) = false := by
  decide

-- Job 0 at stage 1 clashes with job 1 at stage 0 on machine 0.
example : check (((2, [[1, 1], [1, 1]], 3), [[0], [0, 1]]),
    [[0, 1], [1, 2]], [[0, 0], [0, 1]]) = false := by
  decide

-- Equal machine sets in different orders are invalid even when there are no jobs.
example : check (((2, [], 1), [[0, 1], [1, 0, 0]]), [], []) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines
