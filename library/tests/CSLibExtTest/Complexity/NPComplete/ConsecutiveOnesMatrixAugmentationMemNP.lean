/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP

/-!
# Tests for the consecutive ones matrix augmentation verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

example : consecutiveOnesMatrixAugmentationDec ∈ Cslib.Complexity.NP :=
  consecutiveOnesMatrixAugmentation_mem_NP

-- No width-sized witness is needed when there are no rows.
example : verify ((1024, [], 1), [], []) = true := by decide

-- A zero bound, a short row and an undecodable input are all rejected.
example : verify ((0, [], 0), [], []) = false := by decide

example : verify ((1, [[]], 1), [0], []) = false := by decide

example : (bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) []).any
    (fun i => verify (i, [], [])) = false := by decide

-- The input width may use the noncanonical code for 2.
example : (bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance)
    (delimit [false] ++ bitEncode (([[true, false]], 1) : List (List Bool) × ℕ))).any
      (fun i => verify (i, [0, 1], [])) = true := by decide +kernel

-- Two rows and no columns give no triples to check.
example : verify ((0, [[], []], 1), [], []) = true := by decide +kernel

-- The two distinct payloads for 2 cannot fake the missing index 1.
example : isOrder (encodeNat 3) (delimit [] ++ delimit [false] ++ delimit [false, true]) =
    false := by decide

private def gap : ConsecutiveOnesMatrixAugmentationInstance := (3, [[true, false, true]], 1)

-- Keeping the order 0, 1, 2, the middle cell must be filled. Two entries exceed the budget.
example : verify (gap, [0, 1, 2], []) = false := by decide +kernel

example : verify (gap, [0, 1, 2], [(0, 1)]) = true := by decide +kernel

example : verify (gap, [0, 1, 2], [(0, 1), (0, 1)]) = false := by decide +kernel

-- Placing column 2 next to 0 instead needs no change.
example : verify (gap, [0, 2, 1], []) = true := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP
