/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVOddEqSumRegular

/-!
# Tests for the odd-coefficient sum formula

The cases of degrees eleven and thirteen check the exclusion and inclusion of the
triangular offset six in `MetaMathlibExt.mockThetaV_odd_eq_sum_regular`.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaVOddEqSumRegular

local notation "B" => qEulerProduct 4 * invOfUnit (qEulerProduct 1) 1

example : coeff 11 mockThetaV = coeff 5 B + coeff 3 B := by
  simpa [Finset.sum_filter, Finset.sum_range_succ]
    using mockThetaV_odd_eq_sum_regular 5

example : coeff 13 mockThetaV = coeff 6 B + coeff 4 B + coeff 0 B := by
  simpa [Finset.sum_filter, Finset.sum_range_succ]
    using mockThetaV_odd_eq_sum_regular 6

end MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaVOddEqSumRegular
