/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsMemNP

/-! # Testing the serial-batching verifier for weighted late jobs -/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

example : serialBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP :=
  serialBatchingWeightedLateJobs_mem_NP

private def sample (k : ℕ) : Inst := ((1, [(1, 3), (0, 2), (1, 5)], k), [1, 2, 3])

-- The zero-length job shares the first batch's completion time and is exactly on time.
private def twoBatches : Cert :=
  ([(0, 2, 1, (1, 3), [1, 0, 0]), (0, 2, 2, (0, 2), [1, 0, 0]),
    (2, 4, 3, (1, 5), [0, 0, 1])], 8, [3, 0, 5])

example : verify (sample 8, twoBatches) = true := by decide

example : verify (sample 7, twoBatches) ≠ true := by decide

-- Moving the last setup one unit earlier would save a penalty, but overlaps the first batch.
private def overlap : Cert :=
  ([(0, 2, 1, (1, 3), [1, 0, 0]), (0, 2, 2, (0, 2), [1, 0, 0]),
    (1, 3, 3, (1, 5), [0, 0, 1])], 3, [3, 0, 0])

example : verify (sample 3, overlap) ≠ true := by decide

example : verify (((1, [], 0), []), ([], 0, [])) = true := by decide

example : serialBatchingWeightedLateJobsDec [] = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs
