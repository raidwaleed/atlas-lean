/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsMemNP

/-!
# Tests for the two-machine open-shop verifier

Exercise both empty and nonempty tables, the due-date boundary, the bound on the number of late
jobs, repeated arcs, simultaneous operations, a violated arc, a missing or extra row, a noncanonical
due date and an undecodable instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.O2UnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)

example : o2UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := o2UnitChainsLateJobs_mem_NP

example : check ([], [], 0) [] = true := by decide

-- Only job 1 is late. Its first operation can start when job 0 finishes, at time 2.
example : late [2, 3] [(1, 0), (2, 3)] = [1] := by decide

example : check ([2, 3], [(0, 1)], 1) [(1, 0), (2, 3)] = true := by decide

example : check ([2, 3], [(0, 1)], 0) [(1, 0), (2, 3)] = false := by decide

-- With due date 4, job 1 finishes exactly on time.
example : check ([2, 4], [(0, 1)], 0) [(1, 0), (2, 3)] = true := by decide

-- A repeated arc, a violated arc, a missing row and an extra row, respectively.
example : check ([2, 4], [(0, 1), (0, 1)], 0) [(0, 1), (2, 3)] = false := by decide

example : check ([2, 4], [(1, 0)], 0) [(0, 1), (2, 3)] = false := by decide

example : check ([2, 4], [], 0) [(0, 1)] = false := by decide

example : check ([2], [], 0) [(0, 1), (2, 3)] = false := by decide

-- A machine collision and a collision within one job, respectively.
example : check ([2, 2], [], 2) [(0, 1), (0, 1)] = false := by decide

example : check ([2], [], 1) [(1, 1)] = false := by decide

-- The binary payload `[false]` also decodes to 2.
example : (bitDecode (α := F3UnitChainsLateJobsInstance)
    (delimit (delimit [false]) ++ delimit [])).map (check · [(1, 0)]) = some true := by decide

example : bitDecode (α := F3UnitChainsLateJobsInstance) [true] = none := by decide

end CSLibExtTest.Complexity.NPComplete.O2UnitChainsLateJobsMemNP
