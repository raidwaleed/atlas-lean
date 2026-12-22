/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaLambdaEvenEqSumRegular
import Mathlib.Tactic.Ring

/-!
# Tests for the even coefficients of λ
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaLambdaEvenEqSumRegular

local notation "B" => (qEulerProduct 2 * invOfUnit (qEulerProduct 1) 1) ^ 3

-- Before the first square contributes, the coefficient is unchanged.
example : coeff 4 mockThetaLambda = coeff 2 B := by
  have h : (Finset.Icc 1 2).filter (fun k : ℕ => 3 * k ^ 2 ≤ 2) = ∅ := by decide
  simpa only [h, Finset.sum_empty, mul_zero, add_zero] using
    mockThetaLambda_even_eq_sum_regular 2

-- At the second square, both signs occur and the new term uses the constant coefficient.
example : coeff 24 mockThetaLambda =
    coeff 12 B - 2 * coeff 9 B + 2 * coeff 0 B := by
  have h : (Finset.Icc 1 12).filter (fun k : ℕ => 3 * k ^ 2 ≤ 12) = {1, 2} := by decide
  rw [show 24 = 2 * 12 by decide, mockThetaLambda_even_eq_sum_regular, h,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  change coeff 12 B + 2 * ((-1 : ℤ) ^ 1 * coeff 9 B + (-1) ^ 2 * coeff 0 B) = _
  ring

end MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaLambdaEvenEqSumRegular
