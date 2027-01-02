/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP

/-!
# Tests for the two-processor unit-time job shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan
open MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan
  (UnitMultiPurposeJobShopInstance)

example : unitMultiprocessorTaskJobShopMakespanDec ∈ Cslib.Complexity.NP :=
  unitMultiprocessorTaskJobShopMakespan_mem_NP

-- Parallel first tasks; the second task of the first job occupies both processors.
private abbrev shop : UnitMultiPurposeJobShopInstance := (2, [[[1], [1, 2]], [[2]]], 2)

example : check shop [[(0, [1]), (1, [1, 2])], [(0, [2])]] = true := by decide

-- The two tasks at time 1 conflict on processor 2 alone.
example : check shop [[(0, [1]), (1, [1, 2])], [(1, [2])]] = false := by decide

-- A certificate cannot remove that requirement to make a collision disappear.
example : check shop [[(0, [1]), (1, [1])], [(1, [2])]] = false := by decide

-- Reversing a job violates precedence even if no two tasks use the same slot.
example : check (2, [[[1], [2]]], 2) [[(1, [1]), (0, [2])]] = false := by decide

-- Identical jobs in nonadjacent positions are distinct, so sharing a slot is forbidden.
example : check (2, [[[1]], [[2]], [[1]]], 2) [[(0, [1])], [(0, [2])], [(0, [1])]] = false := by
  decide

-- No collision, but starting at the bound is too late.
example : check shop [[(0, [1]), (1, [1, 2])], [(2, [2])]] = false := by decide

-- A repeated processor is allowed, but a processor outside the shop is not.
example : check (2, [[[1, 1]]], 1) [[(0, [1, 1])]] = true := by decide
example : check (2, [[[3]]], 1) [[(0, [3])]] = false := by decide

-- A truncated certificate does not decode.
example : bitDecode (α := Certificate) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP
