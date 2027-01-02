/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ReflectedPair

open scoped ComplexConjugate

/-- A real root inside the punctured disk is paired with its reciprocal. -/
example (a : ℝ) (z : ℂ) (ha : 0 < |a|) (ha' : |a| < 1) (hz : ‖z‖ = 1) :
    (z / (z - a) + z / (z - 1 / (a : ℂ))).re = 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real] at ha ha'
  simpa only [Complex.conj_ofReal] using MathlibExt.re_reflected_pair_on_unit_circle a z ha ha' hz

/-- At the excluded origin Lean's total division gives two unit contributions. -/
example : ((1 : ℂ) / (1 - 0) + 1 / (1 - 1 / conj (0 : ℂ))).re = 1 + 1 := by
  simp

/-- At the excluded fixed point `a = z = 1`, both quotients are zero in Lean. -/
example : ((1 : ℂ) / (1 - 1) + 1 / (1 - 1 / conj (1 : ℂ))).re = 0 := by
  simp
