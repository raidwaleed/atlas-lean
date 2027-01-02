/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsMemNP

/-!
# Tests for the three-machine unit-time flow shop verifier

The two jobs in the chain finish at times `3` and `6`. The first is on time at equality,
while the second, due at `5`, must use the late-job allowance.
-/

namespace CSLibExtTest.Complexity.NPComplete.F3UnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

example : f3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := f3UnitChainsLateJobs_mem_NP

private abbrev chain (k : ℕ) : F3UnitChainsLateJobsInstance := ([3, 5], [(0, 1)], k)

private abbrev schedule : Certificate := ([0, 3], [1, 4], [2, 5])

example : verify (chain 1, schedule) = true := by decide

example : verify (chain 0, schedule) = false := by decide

-- Starting the second job at time `2` would meet the deadline but violates precedence.
example : verify (chain 0, ([0, 2], [1, 3], [2, 4])) = false := by decide

-- A repeated arc is invalid even if the schedule obeys it.
example : verify (([3, 5], [(0, 1), (0, 1)], 1), schedule) = false := by decide

-- Two encodings of the same start time still collide.
example : (bitDecode (α := List ℕ) (delimit [false] ++ delimit [false, true])).map
    (fun A => verify (([5, 6], [], 0), (A, [3, 4], [4, 5]))) = some false := by decide

example : verify (([], [], 0), ([], [], [])) = true := by decide

-- An extra start fails the length check even when the two jobs are scheduled correctly.
example : verify (chain 1, ([0, 3], [1, 4], [2, 5, 8])) = false := by decide

example : f3UnitChainsLateJobsDec [] = false := by
  have h : bitDecode (α := F3UnitChainsLateJobsInstance) [] = none := rfl
  simp [f3UnitChainsLateJobsDec, h]

end CSLibExtTest.Complexity.NPComplete.F3UnitChainsLateJobsMemNP
