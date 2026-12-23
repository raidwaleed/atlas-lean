/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaSigmaOddEqSumRegular

/-! # Tests for the odd-coefficient sum for σ -/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaSigmaOddEqSumRegular

local notation "B" => (qEulerProduct 2 * invOfUnit (qEulerProduct 1) 1) ^ 2

example : coeff 7 mockThetaSigma = coeff 3 B + coeff 0 B := by
  have h := mockThetaSigma_odd_eq_sum_regular 3
  simpa [Finset.sum_filter, Finset.sum_range_succ] using h

end MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaSigmaOddEqSumRegular
