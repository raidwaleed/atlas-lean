/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PolynomialExponentialMoments

/-! # Tests for polynomial exponential moments -/

open MathlibExt Polynomial

example (c z : ℂ) (hz : z ≠ 0) :
    (∫ x in (0 : ℝ)..1, c * Complex.exp (z * x)) = (c * Complex.exp z - c) / z := by
  simpa using integral_polynomial_mul_exp_unit 0 (C c) z (natDegree_C c).le hz

-- The first derivative contributes with a minus sign.
example (z : ℂ) (hz : z ≠ 0) :
    (∫ x in (0 : ℝ)..1, (x : ℂ) * Complex.exp (z * x)) =
      Complex.exp z / z - (Complex.exp z - 1) / z ^ 2 := by
  simpa [Finset.sum_range_succ, sub_eq_add_neg] using
    integral_polynomial_mul_exp_unit 1 X z natDegree_X_le hz
