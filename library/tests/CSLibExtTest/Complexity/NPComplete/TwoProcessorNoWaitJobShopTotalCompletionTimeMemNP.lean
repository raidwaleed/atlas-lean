/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

example : twoProcessorNoWaitJobShopTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitJobShopTotalCompletionTime_mem_NP

-- A zero-length first task and a unit second task may start together on different processors.
example : check ((2, [[(0, 1), (1, 2)]], 1), [0]) = true := by decide

-- The completion time of a job counts its last task.
example : check ((2, [[(0, 1), (1, 2)]], 1), [1]) = false := by decide

-- Even two zero-length tasks on the same processor cannot share a start.
example : check ((2, [[(0, 1)], [(0, 1)]], 1), [0, 0]) = false := by decide

-- A task cannot start while another task runs on its processor.
example : check ((2, [[(2, 1)], [(1, 1)]], 4), [0, 1]) = false := by decide

-- Two completion times of one do not fit a bound of one.
example : check ((2, [[(1, 1)], [(1, 2)]], 1), [0, 0]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
