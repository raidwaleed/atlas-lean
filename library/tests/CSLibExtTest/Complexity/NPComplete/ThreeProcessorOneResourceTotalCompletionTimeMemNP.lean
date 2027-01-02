/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

example : threeProcessorOneResourceTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  threeProcessorOneResourceTotalCompletionTime_mem_NP

-- Empty schedule: all capacity checks are vacuous.
example : check (3, 1, [1], [], 1) [] = true := by decide

-- Consecutive slots meet the objective exactly. Sharing a slot exceeds the resource bound.
private def input : Inst := (3, 1, [1], [[1], [1]], 3)

example : check input [1, 2] = true := by decide
example : check input [1, 1] = false := by decide

-- A gap raises the total to four; a zero completion time cannot compensate for it.
example : check input [1, 3] = false := by decide
example : check input [0, 3] = false := by decide

-- Every task needs exactly one completion time.
example : check input [1] = false := by decide
example : check input [1, 2, 0] = false := by decide

-- Four simultaneous zero-demand jobs violate only the processor limit.
example : check (3, 1, [1], [[0], [0], [0], [0]], 4) [1, 1, 1, 1] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime
