/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

open BitstringEncoding

example : serialBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  serialBatchingWeightedCompletion_mem_NP

private def sample : Instance := (1, [(1, 2), (2, 0)], 4)

-- The first job costs exactly the budget. The second can finish after the budget.
example : accepts sample ([(0, 1, 4, [1, 0]), (5, 2, 0, [0, 2])], [4, 0]) = true := by
  decide

-- The second setup overlaps the first batch, even though its job has zero weight.
example : accepts sample ([(0, 1, 4, [1, 0]), (1, 2, 0, [0, 2])], [4, 0]) = false := by
  decide

-- If the jobs share a batch, its full processing time must appear in both accounts.
example : accepts sample ([(0, 1, 4, [1, 0]), (0, 2, 0, [1, 2])], [4, 0]) = false := by
  decide

example : (bitDecode (α := Witness) [true]).isSome = false := by decide

-- An empty zip cannot hide missing entries.
example : accepts sample ([], []) = false := by decide

example : accepts (1, [], 0) ([], []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion
