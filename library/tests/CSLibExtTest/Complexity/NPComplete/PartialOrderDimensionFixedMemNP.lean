/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedMemNP

/-! # Tests for fixed-bound partial order dimension membership -/

namespace CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionFixedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

example (K : ℕ) (h : 3 ≤ K) : partialOrderDimensionFixedDec K ∈ Cslib.Complexity.NP :=
  partialOrderDimensionFixed_mem_NP K h

private abbrev antichain := [[false, false], [false, false]]
private abbrev witness := [[0, 1], [1, 0]]

-- Opposite orders realize the antichain even at the boundary K = n².
example : check 4 antichain witness = true := by decide
example : check 5 antichain witness = false := by decide

-- A single order instead realizes the corresponding chain.
example : check 3 [[false, true], [false, false]] [[0, 1]] = true := by decide
example : check 3 antichain [[0, 1]] = false := by decide

-- A constant rank table gives the right comparisons but is not a permutation.
example : check 3 antichain [[0, 0]] = false := by decide

-- An empty family of tables cannot realize loops.
example : check 3 [[true, true], [true, true]] [] = false := by decide

-- Reject a family with more than `K` tables, even when its orders realize the matrix.
example : check 3 antichain [[0, 1], [1, 0], [0, 1], [1, 0]] = false := by decide

-- Reject a ragged matrix.
example : check 3 [[false, false], [false]] witness = false := by decide

-- An incomplete frame decodes as no matrix, so the decision problem rejects it.
example : bitDecode (α := List (List Bool)) [true] = none := by decide
example : partialOrderDimensionFixedDec 3 [true] = false := rfl

-- The accepted certificate shows that the antichain has dimension at most `4`.
example : partialOrderDimensionFixedDec 4 (bitEncode antichain) = true := by
  have h := sound (check_iff.mp (show check 4 antichain witness = true by decide))
  simp [partialOrderDimensionFixedDec, bitDecode_bitEncode, h]

end CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionFixedMemNP
