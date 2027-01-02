/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.Numerical3DMMemNP

/-!
# Tests for the NP membership of NUMERICAL 3-DIMENSIONAL MATCHING

The instance `A = (1, 2)`, `B = (2, 1)`, `C = (1, 1)` with target `4` is matched by `p = (0, 1)`
and `q = (1, 0)`: `1 + 2 + 1 = 4` and `2 + 1 + 1 = 4`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

open MetaMathlibExt.BitstringEncoding

example : numerical3DMDec ∈ Cslib.Complexity.NP := numerical3DM_mem_NP

private def small : Numerical3DMInstance := ([1, 2], [2, 1], [1, 1], 4)

-- The certificate `(R, P, Q)` of `p = (0, 1)` and `q = (1, 0)`.
private def matched : List (ℕ × ℕ) × List ℕ × List ℕ := ([(0, 1), (1, 0)], [0, 1], [1, 0])

/-- As in `mem_NP_of_polyRaw`, accept a bit string exactly when it decodes to an instance and
certificate that pass `check`, returning `false` on a failed decode. -/
private def checkEncoded (bits : List Bool) : Bool :=
  (bitDecode (α := Numerical3DMInstance × List (ℕ × ℕ) × List ℕ × List ℕ) bits).elim false
    fun z => check z.1 z.2

-- The check passes before and after encoding the pair.
example : check small matched = true := by decide
example : checkEncoded (bitEncode (small, matched)) = true := by
  rw [checkEncoded, bitDecode_bitEncode]
  decide

-- With `B = (2, 5)`, `p = (0, 0)` makes both sums `4`, but it is not a permutation.
example : check ([1, 1], [2, 5], [1, 1], 4) ([(0, 0), (0, 1)], [0, 0], [0, 1]) = false := by
  decide

-- An index past the end of `B` is rejected, as is a list `P` that is not the column of `R`.
example : check small ([(0, 1), (2, 0)], [0, 2], [1, 0]) = false := by decide
example : check small ([(0, 1), (1, 0)], [1, 0], [1, 0]) = false := by decide

-- A wrong target, and lists `B` and `C` of different lengths, are rejected.
example : check ([1, 2], [2, 1], [1, 1], 5) matched = false := by decide
example : check ([1, 2], [2], [1, 1], 4) matched = false := by decide

-- The encoded pair with a repeated value of `p` is still rejected.
example : checkEncoded (bitEncode (([1, 1], [2, 5], [1, 1], 4),
    [(0, 0), (0, 1)], [0, 0], [0, 1])) = false := by
  rw [checkEncoded, bitDecode_bitEncode]
  decide

-- Bit strings that do not decode are rejected.
example : checkEncoded (delimit [true] ++ []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
