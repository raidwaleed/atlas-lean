/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasComplete
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- Positive test for `choose_mul_choose_eq_sum_santosBeta`: at `p = 1, q = 1, x = 2, z = 1`,
-- the product is `C(4, 1) * C(2, 1) = 8`.
example :
    (∑ i ∈ range (1 + 1 + 1), santosBeta i 1 1 1 * Ring.choose (2 * (2 : ℂ) + 1) i) = 8 := by
  have h := (choose_mul_choose_eq_sum_santosBeta 1 1 (2 : ℂ) (1 : ℂ)).symm
  rw [h]
  norm_num

-- Positive test for `bishopsWhite_eq_quasi`: on the 3×3 board there are 5 white squares,
-- so `bishopsWhite 3 1 = 5`.
private theorem bishopsWhite_three_one : bishopsWhite 3 1 = 5 := by
  rw [bishopsWhite_eq_sum]
  have h0 : extStirlingSecond 3 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      extStirlingSecond_natCast]
    decide
  have h1 : extStirlingSecond 2 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, extStirlingSecond_natCast]
    decide
  norm_num [sum_range_succ, Nat.choose, h0, h1]

example :
    (∑ d ∈ range (2 * 1 + 1),
      bishopColorQuasiCoeff 1 d (-((3 % 2 : ℕ) : ℂ)) * (3 : ℂ) ^ d) = 5 := by
  have h : (bishopsWhite 3 1 : ℂ) =
      ∑ d ∈ range (2 * 1 + 1), bishopColorQuasiCoeff 1 d (-((3 % 2 : ℕ) : ℂ)) * (3 : ℂ) ^ d := by
    simpa using bishopsWhite_eq_quasi 3 1
  rw [← h, bishopsWhite_three_one]
  norm_num

-- Positive test for `bishopsBlack_eq_quasi`: on the 3×3 board there are 4 black squares,
-- so `bishopsBlack 3 1 = 4`.
private theorem bishopsBlack_three_one : bishopsBlack 3 1 = 4 := by
  rw [bishopsBlack_eq_sum]
  have h0 : extStirlingSecond 3 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      extStirlingSecond_natCast]
    decide
  have h1 : extStirlingSecond 2 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, extStirlingSecond_natCast]
    decide
  norm_num [sum_range_succ, Nat.choose, h0, h1]

example :
    (∑ d ∈ range (2 * 1 + 1),
      bishopColorQuasiCoeff 1 d ((3 % 2 : ℕ) : ℂ) * (3 : ℂ) ^ d) = 4 := by
  have h : (bishopsBlack 3 1 : ℂ) =
      ∑ d ∈ range (2 * 1 + 1), bishopColorQuasiCoeff 1 d ((3 % 2 : ℕ) : ℂ) * (3 : ℂ) ^ d := by
    simpa using bishopsBlack_eq_quasi 3 1
  rw [← h, bishopsBlack_three_one]
  norm_num

-- Positive test for `bishopsSquare_eq_quasi`: on the 3×3 board there are 9 squares for 1 bishop.
private theorem bishopsSquare_three_one : bishopsSquare 3 1 = 9 := by
  rw [bishopsSquare_eq_sum]
  have h33 : extStirlingSecond 3 3 = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, extStirlingSecond_natCast]
    decide
  have h32 : extStirlingSecond 3 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      extStirlingSecond_natCast]
    decide
  have h22 : extStirlingSecond 2 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, extStirlingSecond_natCast]
    decide
  norm_num [sum_range_succ, Nat.choose, h33, h32, h22]

example :
    (∑ d ∈ range (2 * 1 + 1),
      (∑ j ∈ range (1 + 1), ∑ i ∈ range (d + 1),
        bishopColorQuasiCoeff j i (-((3 % 2 : ℕ) : ℂ)) *
          bishopColorQuasiCoeff (1 - j) (d - i) ((3 % 2 : ℕ) : ℂ)) * (3 : ℂ) ^ d) = 9 := by
  have h : (bishopsSquare 3 1 : ℂ) =
      ∑ d ∈ range (2 * 1 + 1),
        (∑ j ∈ range (1 + 1), ∑ i ∈ range (d + 1),
          bishopColorQuasiCoeff j i (-((3 % 2 : ℕ) : ℂ)) *
            bishopColorQuasiCoeff (1 - j) (d - i) ((3 % 2 : ℕ) : ℂ)) * (3 : ℂ) ^ d := by
    simpa using bishopsSquare_eq_quasi 3 1
  rw [← h, bishopsSquare_three_one]
  norm_num

-- Positive test for `sum_anassasBelow_eq`: on the 3×3 board there are 22 placements of 2 anassas.
private theorem sum_anassasBelow_three_two :
    (∑ p ∈ range (2 + 1), (anassasBelow 3 2 p : ℚ)) = 22 := by
  rw [sum_anassasBelow_eq 3 2]
  have h31 : extStirlingSecond 3 1 = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      extStirlingSecond_natCast]
    decide
  have h32 : extStirlingSecond 3 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      extStirlingSecond_natCast]
    decide
  norm_num [sum_range_succ, prod_range_succ, Nat.choose, h31, h32]

example :
    (∑ j ∈ range ((2 + 1) / 2 + 1),
      (∏ t ∈ range j, ((3 : ℚ) - 2 + j - t)) * extStirlingSecond 3 ((3 : ℤ) - 2 + j) *
        (2 : ℚ) ^ ((2 : ℤ) - 2 * j) *
        ((if j = 0 then 0 else ((2 - j).choose (j - 1) : ℚ)) + ((2 - j + 1).choose j : ℚ))) =
      22 := by
  have h := sum_anassasBelow_eq 3 2
  simpa [sum_anassasBelow_three_two] using h.symm

-- Positive test for `sum_anassasBelow_eq_poly`: the polynomial formula agrees with 22 at `(3, 2)`.
example :
    (∑ d ∈ range (2 * 2 + 1),
      (∑ i ∈ Icc d (2 * 2), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
        ∑ j ∈ range (min ((2 + 1) / 2) (2 * 2 - i) + 1),
          (2 : ℚ) ^ ((2 : ℤ) - 2 * j) *
            ((if j = 0 then 0 else ((2 - j).choose (j - 1) : ℚ)) + ((2 - j + 1).choose j : ℚ)) *
            (j.factorial : ℚ) *
            ∑ p ∈ Icc (i - 2) (2 - j), (twoAssocStirlingSecond (p + 2 - j) p : ℚ) *
              ∑ b ∈ range (j + 1),
                (p.choose b : ℚ) * ((2 : ℕ).choose (j - b) : ℚ) * (b.choose (2 + p - i) : ℚ)) *
        (3 : ℚ) ^ d) = 22 := by
  have h := sum_anassasBelow_eq_poly 3 2
  simpa [sum_anassasBelow_three_two] using h.symm

-- Negative boundary test 1: omitting the negation on the parity argument `m % 2` in
-- `bishopsWhite_eq_quasi` fails for odd `m = 3, k = 1` (gives `4` instead of `5`).
example :
    (bishopsWhite 3 1 : ℂ) ≠
      ∑ d ∈ range (2 * 1 + 1), bishopColorQuasiCoeff 1 d ((3 % 2 : ℕ) : ℂ) * (3 : ℂ) ^ d := by
  have h : (bishopsBlack 3 1 : ℂ) =
      ∑ d ∈ range (2 * 1 + 1), bishopColorQuasiCoeff 1 d ((3 % 2 : ℕ) : ℂ) * (3 : ℂ) ^ d := by
    simpa using bishopsBlack_eq_quasi 3 1
  rw [← h, bishopsWhite_three_one, bishopsBlack_three_one]
  norm_num

-- Negative boundary test 2: dropping the top term `i = p + q` from
-- `choose_mul_choose_eq_sum_santosBeta` fails at `p = 1, q = 1, x = 2, z = 1`.
example :
    Ring.choose (2 * (2 : ℂ) + 1 - 1) 1 * Ring.choose (2 : ℂ) 1 ≠
      ∑ i ∈ range (1 + 1), santosBeta i 1 1 1 * Ring.choose (2 * (2 : ℂ) + 1) i := by
  have hfull := choose_mul_choose_eq_sum_santosBeta 1 1 (2 : ℂ) (1 : ℂ)
  rw [sum_range_succ] at hfull
  have htop : santosBeta 2 1 1 1 * Ring.choose (2 * (2 : ℂ) + 1) 2 ≠ 0 := by
    have hbeta : santosBeta 2 1 1 1 = 1 := by
      simp only [santosBeta, Nat.reduceSub, Icc_self, sum_singleton, pow_one,
        Nat.choose_self, Nat.cast_one, mul_one, sum_range_succ, range_one, Nat.cast_zero]
      norm_num
    have hch : Ring.choose (2 * (2 : ℂ) + 1) 2 = 10 := by
      have h5 : (2 * (2 : ℂ) + 1) = ((5 : ℕ) : ℂ) := by norm_num
      rw [h5, Ring.choose_natCast]
      norm_num [Nat.choose]
    rw [hbeta, hch]
    norm_num
  intro heq
  apply htop
  have hfull' : Ring.choose (2 * (2 : ℂ) + 1 - 1) 1 * Ring.choose (2 : ℂ) 1 =
      (∑ i ∈ range (1 + 1), santosBeta i 1 1 1 * Ring.choose (2 * (2 : ℂ) + 1) i) +
        santosBeta 2 1 1 1 * Ring.choose (2 * (2 : ℂ) + 1) 2 := by
    simpa using hfull
  linear_combination heq - hfull'
