/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP

/-!
# Tests for the two-processor late-job verifier

Exercise the check on decoded instances and lists of start times, including inputs that are
malformed or not in canonical form.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains (TardyTasksUnitChainsInstance)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

example : twoProcessorUnitChainsLateJobsDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitChainsLateJobs_mem_NP

-- The empty schedule.
example : check (([], [], 0), []) = true := by decide

-- Two jobs can share the first slot. The first is late even then.
example : check (([0, 1], [], 1), [0, 0]) = true := by decide
example : check (([0, 1], [], 0), [0, 0]) = false := by decide

-- A third job cannot share the slot, even with no precedence constraints.
example : check (([2, 2, 2], [], 0), [0, 0, 0]) = false := by decide
example : check (([2, 2, 2], [], 0), [0, 1, 0]) = true := by decide

-- The two edges out of job zero are both immediate: this is not a chain order.
example : check (([1, 2, 2], [(0, 1), (0, 2)], 0), [0, 1, 1]) = false := by decide
-- Two immediate predecessors do not form a chain either.
example : check (([1, 1, 2], [(0, 2), (1, 2)], 0), [0, 0, 1]) = false := by decide

-- A chain of three jobs needs all three of its pairs.
example : check (([1, 2, 3], [(0, 1), (0, 2), (1, 2)], 0), [0, 1, 2]) = true := by decide
example : check (([1, 2, 3], [(0, 1), (1, 2)], 0), [0, 1, 2]) = false := by decide

-- A pair must name two jobs.
example : check (([1], [(0, 1)], 0), [0, 1]) = false := by decide

-- A missing start time counts as zero, and entries beyond the last job are ignored.
example : check (([1, 1], [], 0), [0]) = true := by decide
example : check (([1, 1], [], 0), [0, 0, 0]) = true := by decide

-- A noncanonical binary deadline for job one decodes to two.
private def raw : List Bool :=
  delimit (delimit [true] ++ delimit [false]) ++
    (delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ bitEncode (0 : ℕ))

example : bitDecode (α := TardyTasksUnitChainsInstance) raw = some ([1, 2], [(0, 1)], 0) := by
  decide
example : check (([1, 2], [(0, 1)], 0), [0, 1]) = true := by decide
example : check (([1, 2], [(0, 1)], 0), [0, 0]) = false := by decide
example : check (([1, 2], [(0, 1)], 0), []) = false := by decide

-- The empty bit string is not an instance.
example : bitDecode (α := TardyTasksUnitChainsInstance) [] = none := by decide

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP
