/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SeshadriConstantEckl2008
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.NormNum

/-!
# Tests for the ten-point Seshadri lower bound
-/

open MathlibExt.AlgebraicGeometry.SeshadriConstant
open MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

example : (4 : ℝ) ≤ 13 * seshadriConstant10 := by
  simpa only [mul_comm] using
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 13)).mp eckl2008LowerBound_wanted

example : (3 / 10 : ℝ) < seshadriConstant10 :=
  lt_of_lt_of_le (by norm_num : (3 / 10 : ℝ) < 4 / 13) eckl2008LowerBound_wanted

-- The first polynomial has degree zero in the outer variable of the resultant.
example {x : Fin 10 → AffinePoint} (hx : Function.Injective fun i => x i 1) :
    ∑ i, multiplicity (MvPolynomial.X 1) (x i) * multiplicity (MvPolynomial.X 0) (x i) ≤ 1 := by
  have hf : Irreducible (MvPolynomial.X 1 : PlanePolynomial) :=
    MvPolynomial.prime_X.irreducible
  have hd : ¬(MvPolynomial.X 1 : PlanePolynomial) ∣ MvPolynomial.X 0 := by
    rw [MvPolynomial.X_dvd_X]
    decide
  simpa using plane_bezout hx hf (MvPolynomial.X_ne_zero _) hd
