/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsMemNP

/-!
# CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs to NP: tests

The theorem in the form stated for the problem; the check on the swap `v₀ ← op(v₁)`,
`v₁ ← op(v₀)` with bound `1`, for the certificate of the identity order and for certificates that
misplace a weight, repeat a position or exceed the bound; the check after an encoding round trip;
and an operand set that writes one variable in two ways, which the check rejects after decoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.CodeGenerationParallelAssignmentsMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments

-- The theorem, in the form stated for the problem.
example : codeGenerationParallelAssignmentsDec ∈ Cslib.Complexity.NP :=
  codeGenerationParallelAssignments_mem_NP

-- The swap with bound `1`, the instance `swap 1` of the tests of
-- `CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsDefs`.
private abbrev swap : CodeGenerationParallelAssignmentsInstance := (2, [[1], [0]], 1)

-- In the identity order, `v₀` runs first and `v₁ ← op(v₀)` reads it later: `v₀` has weight `1`,
-- `v₁` weight `0`, and the slack is `0`.
example : check swap ([0, 1], [1, 0], 0) = true := by decide

-- The same order with the weight on `v₁` instead fails: `v₀` is read after it is overwritten.
example : check swap ([0, 1], [0, 1], 0) = false := by decide

-- Two variables at the same position do not describe an order.
example : check swap ([0, 0], [1, 0], 0) = false := by decide

-- The weights and the slack must sum to the bound.
example : check swap ([0, 1], [1, 0], 1) = false := by decide

-- The check accepts after decoding the encoded instance and certificate.
example : (bitDecode (bitEncode (swap, (([0, 1], [1, 0], 0) : Certificate)))).map
    (Function.uncurry check) = some true := by
  rw [bitDecode_bitEncode]
  decide

-- The variable `2` written as `[false, true]`, its canonical code, and as `[false]`; both decode
-- to `2`.
example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by decide

-- The two distinct frames decode to a repeated operand. With just one copy the check passes.
example : bitDecode (delimit [false, true] ++ delimit [false]) = some ([2, 2] : List ℕ) ∧
    check (3, [[2, 2], [], []], 1) ([0, 1, 2], [0, 0, 0], 1) = false ∧
    check (3, [[2], [], []], 1) ([0, 1, 2], [0, 0, 0], 1) = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.CodeGenerationParallelAssignmentsMemNP
