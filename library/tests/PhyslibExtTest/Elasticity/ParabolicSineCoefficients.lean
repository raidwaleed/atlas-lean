/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Elasticity.ParabolicSineCoefficients

/-!
# Tests: sine coefficients of the parabolic deflection

## i. Overview

The coefficients for `n = 1` and `n = 2`.

## ii. Key results

Examples that use the theorem `sineCoeff_parabolicDeflection`.

## iii. Table of contents

- A. The first two coefficients

## iv. References

The conventions are those of `PhyslibExt.Elasticity.ParabolicSineCoefficients`.
-/

/-! ## A. The first two coefficients -/

/-- The coefficient of `sin (π x)` is `-4 / (5 π³)`. -/
example : 2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * Real.sin (Real.pi * x)) =
    -4 / (5 * Real.pi ^ 3) := by
  simpa using BeamModes.sineCoeff_parabolicDeflection 1

/-- The coefficient of `sin (2 π x)` is zero. -/
example : 2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * Real.sin (2 * Real.pi * x)) = 0 := by
  have h := BeamModes.sineCoeff_parabolicDeflection 2
  rw [ite_eq_left (by decide)] at h
  exact_mod_cast h
