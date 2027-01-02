/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsMemNP

/-!
# Tests for the unbounded parallel-batching weighted late jobs check on decoded data
-/

namespace CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsMemNP

open MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

example : unboundedParallelBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP :=
  unboundedParallelBatchingWeightedLateJobs_mem_NP

private def jobs : List (ℕ × ℕ × ℕ × ℕ) := [(2, 0, 2, 5), (3, 0, 3, 7)]
private def input (k : ℕ) : Inst := (jobs, k)

-- In one batch both jobs finish at 3: the first is late and the second finishes on time.
private def together : List ℕ := [0, 0]

example : check (input 5, together) = true := by decide +kernel
example : check (input 4, together) = false := by decide +kernel

-- The first job is charged although its own processing ends by its due date.
example : check (input 0, together) = false := by decide +kernel

private def apart (s : ℕ) : List ℕ := [0, s]

example : check (input 7, apart 2) = true := by decide +kernel

-- The second batch cannot start before the first one ends.
example : check (input 7, apart 1) = false := by decide +kernel

private def delayed : List ℕ := [1, 3]

example : check (input 11, delayed) = false := by decide +kernel
example : check (input 12, delayed) = true := by decide +kernel

-- Reject otherwise valid starts if the input violates the zero-release convention or has a job with
-- processing time zero.
example : check (((2, 1, 2, 5) :: jobs.tail, 5), together) = false := by decide +kernel
example : check (((0, 0, 2, 5) :: jobs.tail, 5), together) = false := by decide +kernel

-- A missing start counts as zero, and starts beyond the last job are ignored.
example : check (input 5, []) = true := by decide +kernel
example : check (input 7, apart 2 ++ [1]) = true := by decide +kernel

example : check (([], 0), []) = true := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsMemNP
