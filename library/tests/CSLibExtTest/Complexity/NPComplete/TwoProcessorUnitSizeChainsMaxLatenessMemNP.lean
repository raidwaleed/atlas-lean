/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

example : twoProcessorUnitSizeChainsMaxLatenessDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitSizeChainsMaxLateness_mem_NP

-- A negative due date and a positive bound: completion at 1 gives lateness exactly 2.
example : check (([(1, 0, 1)], [], (2, 0)), [0]) = true := by decide

example : check (([(1, 0, 1)], [], (1, 0)), [0]) = false := by decide

-- A missing start time cannot hide a task: it reads as zero, where the first task fills the slot.
example : check (([(2, 1, 0), (2, 1, 0)], [], (0, 0)), [0]) = false := by decide

-- Three size-one tasks cannot occupy a slot together.
example : slot [(1, 1, 0), (1, 1, 0), (1, 1, 0)] [0, 0, 0] 0 = false := by decide

-- Repeated occurrences are rejected even though their endpoints and start times agree.
example : arcs 2 [(0, 1), (0, 1)] [0, 1] = false := by decide

example : arcs 2 [(0, 1)] [0, 1] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
