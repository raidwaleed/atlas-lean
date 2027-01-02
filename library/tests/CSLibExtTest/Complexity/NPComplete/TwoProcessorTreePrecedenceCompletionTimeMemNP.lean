/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeMemNP

/-! # Certificate checks for two-processor tree precedence scheduling -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

example : twoProcessorTreePrecedenceCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorTreePrecedenceCompletionTime_mem_NP

-- Two consecutive jobs finish at 2 and 3. The common weight 3 makes the cost exactly 15.
private abbrev chain : Inst := (2, [(2, 3), (1, 3)], 15, [(0, 1)])

example : twoProcessorTreePrecedenceCompletionTimeDec (BitstringEncoding.bitEncode chain) = true := by
  simp [twoProcessorTreePrecedenceCompletionTimeDec, BitstringEncoding.bitDecode_bitEncode,
    check_sound (s := [0, 2]) (by decide : check chain [0, 2] = true)]

-- A bound below the cost, a missing start time and a broken precedence constraint must all fail.
example : check (2, [(2, 3), (1, 3)], 14, [(0, 1)]) [0, 2] = false := by decide

example : check chain [0] = false := by decide

example : check chain [0, 1] = false := by decide

-- The third start at time 2 creates a triple overlap, with no precedence edges involved. Starting
-- that task when the second one finishes is accepted.
example : check (2, [(4, 1), (2, 1), (1, 1)], 11, []) [0, 1, 2] = false := by decide

example : check (2, [(4, 1), (2, 1), (1, 1)], 11, []) [0, 1, 3] = true := by decide

-- Task 1 has two immediate predecessors and two immediate successors, so the order is neither an
-- in-tree nor an out-tree.
example : shape (2, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1)], 9,
    [(0, 1), (2, 1), (1, 3), (1, 4), (0, 3), (0, 4), (2, 3), (2, 4)]) = false := by decide

-- The empty schedule needs no start times.
example : check (2, [], 1, []) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
