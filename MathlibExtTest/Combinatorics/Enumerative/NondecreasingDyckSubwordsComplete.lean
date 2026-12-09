/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwordsComplete

namespace MetaMathlibExt.NondecreasingDyckSubwordsCompleteTest

open DyckStep

/-- Positive nonzero test for `nondecreasingDyck_subword_DDU`: `d_{DDU}(3) = 1`. -/
example : nondecreasingDyckSubwordTotal [D, D, U] 3 = 1 := by
  have h := nondecreasingDyck_subword_DDU.2.2 3 (by decide)
  have hf : Nat.fib 6 = 8 := by decide
  have hl : lucasNumber 6 = 18 := by decide
  rw [hf, hl] at h
  omega

/-- Positive nonzero test for `nondecreasingDyck_subword_DDU`: `d_{DDU}(4) = 5`. -/
example : nondecreasingDyckSubwordTotal [D, D, U] 4 = 5 := by
  have h := nondecreasingDyck_subword_DDU.2.2 4 (by decide)
  have hf : Nat.fib 8 = 21 := by decide
  have hl : lucasNumber 8 = 47 := by decide
  rw [hf, hl] at h
  omega

/-- Positive nonzero test for `nondecreasingDyck_subword_DDU`: `d_{DDU}(5) = 19`. -/
example : nondecreasingDyckSubwordTotal [D, D, U] 5 = 19 := by
  have h := nondecreasingDyck_subword_DDU.2.2 5 (by decide)
  have hf : Nat.fib 10 = 55 := by decide
  have hl : lucasNumber 10 = 123 := by decide
  rw [hf, hl] at h
  omega

/-- Negative boundary test for `nondecreasingDyck_subword_DDU`: dropping `3 ≤ n` at `n = 0` fails,
since `10 * d_{DDU}(0) = 0 ≠ (-13) * F_0 + 5 * L_0 = 10`. -/
example :
    10 * (nondecreasingDyckSubwordTotal [D, D, U] 0 : ℤ) ≠
      (10 * (0 : ℤ) - 13) * (Nat.fib (2 * 0) : ℤ) +
        (-4 * (0 : ℤ) + 5) * (lucasNumber (2 * 0) : ℤ) := by
  decide +kernel

end MetaMathlibExt.NondecreasingDyckSubwordsCompleteTest
