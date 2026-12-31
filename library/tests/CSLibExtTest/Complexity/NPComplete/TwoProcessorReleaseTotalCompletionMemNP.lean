/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionMemNP

/-!
# Checks for two-machine total completion time
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

open BitstringEncoding

example : twoProcessorReleaseTotalCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorReleaseTotalCompletion_mem_NP

-- The two identical jobs may overlap on different machines, but not on one machine.
example : check ([(2, 1), (2, 1)], 6) [(1, 3, 0, 3), (1, 3, 1, 6)] = true := by decide
example : check ([(2, 1), (2, 1)], 6) [(1, 3, 0, 3), (1, 3, 0, 6)] = false := by decide

-- Reusing a running total must not make the two rows indistinguishable.
example : check ([(2, 1), (2, 1)], 3) [(1, 3, 0, 3), (1, 3, 0, 3)] = false := by decide
example : check ([(2, 1), (2, 1)], 5) [(1, 3, 0, 3), (1, 3, 1, 6)] = false := by decide

-- Adjacent intervals are allowed; starting before release is not.
example : check ([(1, 0), (1, 1)], 3) [(0, 1, 1, 1), (1, 2, 1, 3)] = true := by decide
example : check ([(1, 1)], 1) [(0, 1, 0, 1)] = false := by decide
example : check ([(1, 0)], 1) [(0, 1, 2, 1)] = false := by decide
example : check ([(0, 0)], 1) [(0, 0, 0, 0)] = false := by decide
example : check ([], 1) [] = true := by decide
example : check ([], 0) [] = false := by decide

-- The checker requires one row per job.
example : check ([(1, 0)], 1) [] = false := by decide
example : check ([(1, 0)], 1) [(0, 1, 0, 1)] = true := by decide

-- Failed decodes reject before the checker runs.
example : (bitDecode (α := Input) []).elim false (fun i => check i []) = false := by decide
example : (bitDecode (α := List Row) [true]).elim false (check ([(1, 0)], 1)) = false := by decide

-- An empty job list with a noncanonical binary representation of the positive bound 2.
example : (bitDecode (α := Input) [false, false]).elim false (fun i => check i []) = true := by
  decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
