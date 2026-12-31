/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperandsMemNP

/-! # Certificate checks for parallel assignments with at most two operands -/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)
open CodeGenerationParallelAssignments (CodeGenerationParallelAssignmentsInstance)

private def accepts (i : CodeGenerationParallelAssignmentsInstance) (c : Certificate) : Bool :=
  decide (Valid i c)

-- The empty schedule still needs a positive budget.
example : accepts (0, [], 1) ([], []) = true := by decide
example : accepts (0, [], 0) ([], []) = false := by decide

-- A self-read needs no saving. The swap needs the earlier of its two ranks, not the later.
example : accepts (1, [[0]], 1) ([0], []) = true := by decide
example : accepts (2, [[1], [0]], 1) ([1, 0], [0]) = true := by decide
example : accepts (2, [[1], [0]], 1) ([1, 0], [1]) = false := by decide
example : accepts (2, [[1], [0]], 1) ([1, 0], [0, 1]) = false := by decide

-- Duplicate ranks cannot hide a dependency; duplicate and out-of-range operands are rejected.
example : accepts (2, [[1], [0]], 1) ([1, 1], []) = false := by decide
example : accepts (2, [[0, 1], []], 1) ([0, 1], []) = true := by decide
example : accepts (2, [[0, 1]], 1) ([0, 1], []) = false := by decide
example : accepts (2, [[0, 0], []], 1) ([0, 1], []) = false := by decide
example : accepts (2, [[2], []], 1) ([0, 1], []) = false := by decide
example : accepts (3, [[0, 1, 2], [], []], 1) ([0, 1, 2], []) = false := by decide

-- Decode the pair as in the typed verifier, rejecting a failed decode.
private def acceptsEncoded (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CodeGenerationParallelAssignmentsInstance × Certificate)
    (delimit q.1 ++ q.2)).elim false (Function.uncurry accepts)

-- A noncanonical binary 2 still gives a legal rank-table length.
example : acceptsEncoded (delimit [false] ++ bitEncode (([[], []], 1) : List (List ℕ) × ℕ),
    bitEncode (([0, 1], []) : Certificate)) = true := by decide
example : acceptsEncoded ([true], bitEncode (([], []) : Certificate)) = false := by decide
example : acceptsEncoded (bitEncode ((0, [], 1) : CodeGenerationParallelAssignmentsInstance),
    [true]) = false := by decide

example : codeGenerationParallelAssignmentsTwoOperandsDec ∈ Cslib.Complexity.NP :=
  codeGenerationParallelAssignmentsTwoOperands_mem_NP

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands
