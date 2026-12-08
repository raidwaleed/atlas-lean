/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.PowerSeries.BinomialConvolutionRationalComplete

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Algebra.PowerSeries.BinomialConvolutionRationalComplete

-- Positive nonzero test for `prod_one_sub_mul_eq_resultant` with `m = 2, n = 2` over `ℚ`:
-- `α = ![2, 3]`, `β = ![5, 7]` gives `(1 - 10X)(1 - 14X)(1 - 15X)(1 - 21X)`.
example :
    (-1 : ℚ[X]) ^ (2 * 2) * Polynomial.resultant
        (∏ i : Fin 2, (1 - C (C (![(2 : ℚ), 3] i)) * X))
        (∏ j : Fin 2, (X - C (C (![(5 : ℚ), 7] j) * X))) 2 2 =
      (1 - C 10 * X) * (1 - C 14 * X) * (1 - C 15 * X) * (1 - C 21 * X) := by
  have h := (prod_one_sub_mul_eq_resultant (K := ℚ) 2 2 ![2, 3] ![5, 7]).symm
  rw [h, Fin.prod_univ_two]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

-- Positive test when one `α_i = 0` (so `f` has strictly smaller `natDegree` than the formal
-- degree `m = 2`), verifying that formal degree `m` still yields the exact identity.
example :
    (-1 : ℚ[X]) ^ (2 * 1) * Polynomial.resultant
        (∏ i : Fin 2, (1 - C (C (![(0 : ℚ), 3] i)) * X))
        (∏ j : Fin 1, (X - C (C (![(4 : ℚ)] j) * X))) 2 1 =
      1 - C 12 * X := by
  have h := (prod_one_sub_mul_eq_resultant (K := ℚ) 2 1 ![0, 3] ![4]).symm
  rw [h]
  simp [Fin.prod_univ_two]
  rw [← map_mul]
  norm_num

-- Negative boundary test: the sign factor `(-1)^(m * n)` is essential when `m * n` is odd.
-- For `m = 1, n = 1, α = ![2], β = ![3]` over `ℚ`, the unsigned resultant equals `-(1 - 6X)`,
-- which disagrees with `1 - 6X`.
example :
    ∏ i : Fin 1, ∏ j : Fin 1, (1 - C (![(2 : ℚ)] i * ![(3 : ℚ)] j) * X) ≠
      Polynomial.resultant
        (∏ i : Fin 1, (1 - C (C (![(2 : ℚ)] i)) * X))
        (∏ j : Fin 1, (X - C (C (![(3 : ℚ)] j) * X))) 1 1 := by
  have h := prod_one_sub_mul_eq_resultant (K := ℚ) 1 1 ![2] ![3]
  intro heq
  rw [← heq] at h
  have hzero : 2 * (1 - C (6 : ℚ) * X) = 0 := by
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h
    norm_num at h
    linear_combination h
  have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hzero
  norm_num at hc

-- Negative boundary test: choosing a formal degree smaller than `m` (here `0` instead of `1`
-- for `m = 1, n = 1, α = ![2], β = ![3]`) breaks the resultant identity.
example :
    ∏ i : Fin 1, ∏ j : Fin 1, (1 - C (![(2 : ℚ)] i * ![(3 : ℚ)] j) * X) ≠
      (-1 : ℚ[X]) ^ (1 * 1) * Polynomial.resultant
        (∏ i : Fin 1, (1 - C (C (![(2 : ℚ)] i)) * X))
        (∏ j : Fin 1, (X - C (C (![(3 : ℚ)] j) * X))) 0 1 := by
  intro heq
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, mul_one, pow_one] at heq
  have hc := congrArg (fun p : ℚ[X] => p.coeff 1) heq
  simp [Polynomial.coeff_one] at hc

end MathlibExtTest.Algebra.PowerSeries.BinomialConvolutionRationalComplete
