/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The test transform for the zeta explicit formula

The positive phase has no frequency scale factor. Both transforms are defined for every
complex-valued test on the real line. Integrability is a separate condition on the weighted
test at the argument in question.
-/

@[expose] public section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt.NumberTheory.ExplicitFormula

/-- The positive-phase test transform at a complex frequency `z`. The integral uses Lebesgue
measure on the real line and is zero if its integrand is not integrable. -/
noncomputable def weilTest (k : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, k u * exp (I * z * u)

/-- The test transform in the zeta coordinate `s`, with frequency `(s - 1/2) / I` and the
same zero convention for a nonintegrable integrand. -/
noncomputable def weilZetaTest (k : ℝ → ℂ) (s : ℂ) : ℂ :=
  weilTest k ((s - 1 / 2) / I)

/-- In the zeta coordinate the exponential has exponent `(s - 1/2) * u`. -/
theorem weilZetaTest_eq_integral (k : ℝ → ℂ) (s : ℂ) :
    weilZetaTest k s = ∫ u : ℝ, k u * exp ((s - 1 / 2) * u) := by
  simp only [weilZetaTest, weilTest, mul_div_cancel₀ _ I_ne_zero]

/-- Reflection about `1/2` negates the frequency, without conjugating the test. -/
theorem weilZetaTest_one_sub (k : ℝ → ℂ) (s : ℂ) :
    weilZetaTest k (1 - s) = weilTest k (-((s - 1 / 2) / I)) := by
  unfold weilZetaTest
  rw [show (1 : ℂ) - s - 1 / 2 = -(s - 1 / 2) by ring, neg_div]

/-- The point of ordinate `t` on the critical line gives real frequency `t`. -/
theorem weilZetaTest_criticalLine (k : ℝ → ℂ) (t : ℝ) :
    weilZetaTest k (1 / 2 + I * t) = weilTest k t := by
  rw [weilZetaTest, add_sub_cancel_left, mul_div_cancel_left₀ _ I_ne_zero]

/-- The reflected point of ordinate `-t` gives real frequency `-t`. -/
theorem weilZetaTest_criticalLine_neg (k : ℝ → ℂ) (t : ℝ) :
    weilZetaTest k (1 / 2 - I * t) = weilTest k (-t) := by
  simpa only [ofReal_neg, mul_neg, ← sub_eq_add_neg] using weilZetaTest_criticalLine k (-t)

/-- A continuous test of compact support is integrable against the positive-phase kernel
at every complex frequency, even if the kernel is unbounded on the whole line. -/
theorem integrable_weilTest_integrand {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    (z : ℂ) : Integrable (fun u : ℝ => k u * exp (I * z * u)) := by
  have he : Continuous (fun u : ℝ => exp (I * z * u)) := by fun_prop
  exact (hk.mul he).integrable_of_hasCompactSupport hc.mul_right

/-- Multiplying the test by a complex scalar multiplies its transform by that scalar. -/
theorem weilTest_const_mul (c : ℂ) (k : ℝ → ℂ) (z : ℂ) :
    weilTest (fun u => c * k u) z = c * weilTest k z := by
  simp only [weilTest, mul_assoc, integral_const_mul]

/-- The transform of a sum is the sum of the transforms when both weighted tests are
integrable at `z`. -/
theorem weilTest_add {k g : ℝ → ℂ} {z : ℂ}
    (hk : Integrable (fun u : ℝ => k u * exp (I * z * u)))
    (hg : Integrable (fun u : ℝ => g u * exp (I * z * u))) :
    weilTest (fun u => k u + g u) z = weilTest k z + weilTest g z := by
  simp only [weilTest, add_mul, integral_add hk hg]

/-- Conjugating a transform value conjugates the test and sends `z` to `-conj z`. -/
theorem conj_weilTest (k : ℝ → ℂ) (z : ℂ) :
    conj (weilTest k z) = weilTest (fun u => conj (k u)) (-conj z) := by
  simp only [weilTest, ← integral_conj, map_mul, ← exp_conj, conj_I, conj_ofReal, neg_mul, mul_neg]

/-- In the zeta coordinate, conjugation conjugates both the test and the argument. -/
theorem conj_weilZetaTest (k : ℝ → ℂ) (s : ℂ) :
    conj (weilZetaTest k s) = weilZetaTest (fun u => conj (k u)) (conj s) := by
  simp [weilZetaTest, conj_weilTest, map_ofNat]

end MathlibExt.NumberTheory.ExplicitFormula
