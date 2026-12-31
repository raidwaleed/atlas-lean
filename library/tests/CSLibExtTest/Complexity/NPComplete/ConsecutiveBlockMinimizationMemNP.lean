/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP

/-!
# CONSECUTIVE BLOCK MINIMIZATION: membership and verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

example : consecutiveBlockMinimizationDec ∈ Cslib.Complexity.NP :=
  consecutiveBlockMinimization_mem_NP

private def accepts (i : ConsecutiveBlockMinimizationInstance) (L : List ℕ) : Bool :=
  decide (Check i L)

-- Moving the middle column to the front gives one block ending at the right boundary.
private abbrev separated : ConsecutiveBlockMinimizationInstance := (3, [[true, false, true]], 1)

example : accepts separated [1, 0, 2] = true := by decide +kernel

-- The original order has two block ends, which exceeds the budget `1` but not `2`.
example : accepts separated [0, 1, 2] = false := by decide +kernel
example : accepts (3, [[true, false, true]], 2) [0, 1, 2] = true := by decide +kernel

-- Block ends at the same column in different rows count separately.
example : accepts (2, [[true, false], [true, false]], 2) [0, 1] = true := by decide +kernel
example : accepts (2, [[true, false], [true, false]], 1) [0, 1] = false := by decide +kernel

-- Omitting or repeating a column, or listing one that does not exist, is not allowed.
example : accepts separated [1, 1, 2] = false := by decide +kernel
example : accepts separated [1, 0] = false := by decide +kernel
example : accepts (1, [[false], [true]], 1) [0] = true := by decide +kernel
example : accepts (1, [[false], [true]], 1) [1] = false := by decide +kernel

-- With no rows the verifier needs no column list, even for a large binary width.
example : accepts (1024, [], 1) [] = true := by decide +kernel

-- A row without columns has no block ends, and a block may end in the last column.
example : accepts (0, [[]], 1) [] = true := by decide +kernel
example : accepts (2, [[false, true]], 1) [0, 1] = true := by decide +kernel

-- The budget must be positive and every row must have one entry for each column.
example : accepts (0, [], 0) [] = false := by decide +kernel
example : accepts (1, [[]], 1) [0] = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP
