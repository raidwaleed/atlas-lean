/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP

/-!
# Tests for the total completion time verifier

Three unit jobs can fill a batch of capacity two and leave the last job for the next batch.
The tests vary the bound, precedence list, and certificate independently.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

private def jobs (es : List (ℕ × ℕ)) (k : ℕ) : Instance := ([1, 1, 1], 2, es, k)

-- Two predecessors share the first batch. The sum meets the bound exactly.
example : check (jobs [(0, 2), (1, 2)] 4) [1, 1, 2] = true := by decide
example : check (jobs [(0, 2), (1, 2)] 3) [1, 1, 2] = false := by decide

-- Too many simultaneous completions, a capacity that is not below the number of jobs, and a
-- precedence tie.
example : check (jobs [] 4) [1, 1, 1] = false := by decide
example : check ([1, 1, 1], 3, [], 4) [1, 1, 1] = false := by decide
example : check (jobs [(0, 1)] 4) [1, 1, 2] = false := by decide

-- Even an increasing assignment cannot excuse a missing transitive edge or a bad index.
example : check (jobs [(0, 1), (1, 2)] 6) [1, 2, 3] = false := by decide
example : check (jobs [(0, 1), (1, 2), (0, 2)] 6) [1, 2, 3] = true := by decide
example : check (jobs [(3, 2)] 4) [1, 1, 2] = false := by decide

-- A noncanonical binary two is legal in the input.
example : (bitDecode (delimit (bitEncode [(1 : ℕ), 1, 1]) ++ (delimit [false] ++
    bitEncode (([] : List (ℕ × ℕ)), (4 : ℕ))))).any (check · [1, 1, 2]) = true := by decide

-- Three jobs in batch two, whose total completion time would meet the bound.
example : check (jobs [] 6) [2, 2, 2] = false := by decide

example : check (jobs [] 4) [1, 2] = false := by decide
example : check (jobs [] 4) [0, 1, 2] = false := by decide

example : unitPrecedenceParallelBatchingTotalCompletionDec [true] = false := by
  have hd : bitDecode (α := Instance) [true] = none := rfl
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, hd]

example : unitPrecedenceParallelBatchingTotalCompletionDec ∈ Cslib.Complexity.NP :=
  unitPrecedenceParallelBatchingTotalCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP
