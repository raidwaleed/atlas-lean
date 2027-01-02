/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionMemNP

/-!
# Tests of the parallel unit-job certificate

Two jobs can share a machine at consecutive times but not at the same time. The examples
run the check on decoded instances and certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion

example : multipurposeParallelPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelPrecedenceTotalCompletion_mem_NP

private def twoJobs (k : ℕ) (arcs : List (ℕ × ℕ)) :
    MultipurposeParallelPrecedenceTotalCompletionInstance :=
  ((2, [[(1, [1, 2])], [(1, [1, 2])]], k), arcs)

example : check (twoJobs 3 [(0, 1)]) [(1, 1), (1, 2)] = true := by decide +kernel
example : check (twoJobs 2 []) [(1, 1), (2, 1)] = true := by decide +kernel
example : check (twoJobs 2 []) [(1, 1), (1, 1)] = false := by decide +kernel
example : check (twoJobs 3 [(1, 0)]) [(1, 1), (1, 2)] = false := by decide +kernel
example : check (twoJobs 2 []) [(1, 1), (1, 2)] = false := by decide +kernel
example : check (twoJobs 3 []) [(3, 1), (1, 2)] = false := by decide +kernel
example : check (twoJobs 3 [(0, 2)]) [(1, 1), (1, 2)] = false := by decide +kernel
example : check (twoJobs 2 []) [(1, 0), (1, 1)] = false := by decide +kernel

-- A job without an entry in the certificate reads the completion time zero and is rejected.
example : check (twoJobs 3 []) [(1, 1)] = false := by decide +kernel

example : check ((1, [], 0), []) [] = true := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
