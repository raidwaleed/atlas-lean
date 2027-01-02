/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ComparativeDivisibilityMemNP

/-! # Tests of the comparative divisibility verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility

open MetaMathlibExt.BitstringEncoding

example : comparativeDivisibilityDec ∈ Cslib.Complexity.NP := comparativeDivisibility_mem_NP

-- The instances `([2, 4], [3])` and `([3], [6])` are those of the definition tests in
-- `CSLibExtTest/Complexity/NPComplete/ComparativeDivisibilityDefs.lean`.

example : Check ([2, 4], [3]) 2 := by decide
example : ¬ Check ([2, 4], [3]) 3 := by decide

-- Counting `3` as a multiple of `2` would turn this strict inequality into a tie.
example : Check ([2], [3]) 2 := by decide

-- A nonzero remainder does not count as a multiple.
example : ¬ Check ([5], []) 2 := by decide

-- The divisor `3` divides the entry `3` and the entry `6`: one entry on each side is not more.
example : ¬ Check ([3], [6]) 3 := by decide

-- Repeated entries count separately.
example : Check ([3, 3], [6]) 3 := by decide

-- An entry `0` makes the instance malformed, although every positive divisor divides it.
example : ¬ Check ([0], []) 1 := by decide
example : ¬ Check ([2, 4], [0]) 2 := by decide

-- The divisor is read from the noncanonical payload `[false]`, which stands for `2`.
example : (bitDecode (α := ℕ) [false]).elim false (fun c => decide (Check ([6], [9]) c)) =
    true := by
  have h : bitDecode (α := ℕ) [false] = some 2 := by decide +kernel
  rw [h]
  decide

end MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility
