/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsMemNP

/-! # Tests of the weighted late jobs verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open UniformMachinesWeightedLateJobs (UniformMachinesWeightedLateJobsInstance)

example : parallelMachinesWeightedLateJobsDec 2 ∈ Cslib.Complexity.NP :=
  parallelMachinesWeightedLateJobs_mem_NP 2

-- Two jobs due at one. Only the second one fits in the late-weight budget.
private def input : UniformMachinesWeightedLateJobsInstance :=
  ((([1, 1], [(1, 1)], 1), [1, 1]), [2, 1])

private def first : Entry := ((0, 0), (0, 1), 0, 0)

-- Finishing exactly at the due date and spending exactly the budget are allowed.
example : check 1 input [first, ((1, 0), (0, 0), 0, 1)] = true := by decide +kernel

-- The same two intervals cannot both be run on machine zero, even with a repeated tag.
example : check 1 input [first, ((1, 0), (0, 1), 0, 0)] = false := by decide +kernel
example : check 1 input [first, first] = false := by decide +kernel

-- Two charged jobs cannot reuse one unit of the budget.
example : check 1 ((([2, 2], [(1, 1)], 1), [1, 1]), [1, 1])
    [((0, 0), (0, 0), 0, 1), ((1, 0), (0, 0), 0, 1)] = false := by decide +kernel

-- An empty schedule works for zero jobs, but a missing input is not an empty instance.
example : check 1 ((([], [(1, 1)], 1), []), []) [] = true := by decide +kernel
example : parallelMachinesWeightedLateJobsDec 1 [] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
