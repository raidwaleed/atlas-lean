/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.CauchyExponentDerivative
import Mathlib.Tactic.NormNum

/-!
# The first exponent derivative on the circle of radius one half

For coefficient index zero, the first parameter derivative at zero inserts the negative
principal logarithm of $1-w$ in the integral with kernel $1/w$.
-/

open MathlibExt.Analysis.Complex

example : deriv (fun s : ℂ => (2 * Real.pi * Complex.I)⁻¹ *
    (∮ w in C(0, 1 / 2), Complex.exp (s * -Complex.log (1 - w)) / w)) 0 =
    (2 * Real.pi * Complex.I)⁻¹ * (∮ w in C(0, 1 / 2), -Complex.log (1 - w) / w) := by
  simpa using (cauchy_coefficient_exponent_derivative 0 (r := 1 / 2)
    (by norm_num) (by norm_num)).2 1 0
