/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialModTwoRunLengthNarayanaPadovan

/-! # Tests for Narayana and shifted Padovan binomial parity sums -/

namespace MathlibExtTest.NumberTheory.BinomialModTwoRunLengthNarayanaPadovan

open MetaMathlibExt

private def narayanaSum (n : ℕ) : ℤ :=
  ((∑ k ∈ Finset.range (n + 1), ((n - k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ)

private def padovanFiveSum (n : ℕ) : ℤ :=
  ((∑ k ∈ Finset.range (n + 1), ((7 * k - n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ)

-- Empty product at n = 0 and single runs of lengths 3, 4, 5, 6.
example : narayanaSum 0 = 1 := by
  rw [narayanaSum, runLengthTransform_choose_sub_six_mul_narayanaCows, runLengthTransform_zero]

example : narayanaSum 7 = 2 := by
  rw [narayanaSum, runLengthTransform_choose_sub_six_mul_narayanaCows]; decide

example : narayanaSum 15 = 3 := by
  rw [narayanaSum, runLengthTransform_choose_sub_six_mul_narayanaCows]; decide

example : narayanaSum 63 = 6 := by
  rw [narayanaSum, runLengthTransform_choose_sub_six_mul_narayanaCows]; decide

-- In binary 2015 = 11111011111 has two runs of length 5: N_6 * N_6 = 4 * 4 = 16.
example : narayanaSum 2015 = 16 := by
  rw [narayanaSum, runLengthTransform_choose_sub_six_mul_narayanaCows]; decide

example : padovanFiveSum 0 = 1 := by
  rw [padovanFiveSum, runLengthTransform_choose_seven_mul_sub_padovan_five, runLengthTransform_zero]

example : padovanFiveSum 7 = 2 := by
  rw [padovanFiveSum, runLengthTransform_choose_seven_mul_sub_padovan_five]; decide

example : padovanFiveSum 15 = 2 := by
  rw [padovanFiveSum, runLengthTransform_choose_seven_mul_sub_padovan_five]; decide

example : padovanFiveSum 63 = 4 := by
  rw [padovanFiveSum, runLengthTransform_choose_seven_mul_sub_padovan_five]; decide

-- In binary 2015 = 11111011111 has two runs of length 5: p_7 * p_7 = 3 * 3 = 9.
example : padovanFiveSum 2015 = 9 := by
  rw [padovanFiveSum, runLengthTransform_choose_seven_mul_sub_padovan_five]; decide

end MathlibExtTest.NumberTheory.BinomialModTwoRunLengthNarayanaPadovan
