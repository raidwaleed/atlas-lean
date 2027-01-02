/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cosine integral of a Gaussian on the positive half-line

`gaussian_half_line_cosine` uses angular frequency `x`, so the phase is `x * y`.
-/

open MeasureTheory Set

namespace MathlibExt

/-- **Cosine integral of the Gaussian.** For every real `x`, the function
`y ↦ exp (-y² / 2) * cos (x * y)` is Lebesgue integrable on `[0, ∞)`, and its integral there
is `√(π / 2) * exp (-x² / 2)`. -/
public theorem gaussian_half_line_cosine (x : ℝ) :
    let f := fun y : ℝ => Real.exp (-(y ^ 2) / 2) * Real.cos (x * y)
    IntegrableOn f (Ici 0) ∧
      (∫ y in Ici 0, f y) = Real.sqrt (Real.pi / 2) * Real.exp (-(x ^ 2) / 2) := by
  intro f
  let g (y : ℝ) := Complex.exp ((↑(x * y) : ℂ) * Complex.I) * (Real.exp (-(y ^ 2) / 2) : ℂ)
  have hg : Integrable g := by
    refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).mono'
      (by unfold g; fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [show -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2) / 2 by ring]
    simp only [g, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_refl]
  have hre : f = fun y => Complex.reCLM (g y) := by
    funext y
    simp only [f, g, Complex.reCLM_apply, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    exact mul_comm _ _
  refine ⟨hre.symm ▸ (Complex.reCLM.integrable_comp hg).integrableOn, ?_⟩
  -- The full-line transform has coefficient √(2π), twice the half-line coefficient.
  have hroot : (Real.pi / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * Real.sqrt (Real.pi / 2) : ℝ) : ℂ) := by
    have hs : Real.sqrt (Real.pi / (1 / 2)) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show Real.pi / (1 / 2) = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [← hs, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have hfull : (∫ y, f y) = 2 * (Real.sqrt (Real.pi / 2) * Real.exp (-(x ^ 2) / 2)) := by
    have hform (y : ℝ) : g y = Complex.exp (Complex.I * x * y) *
        Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2) := by
      unfold g
      rw [Complex.ofReal_exp]
      push_cast
      congr 2 <;> ring
    rw [hre, Complex.reCLM.integral_comp_comm hg]
    simp_rw [hform]
    rw [fourierIntegral_gaussian (b := 1 / 2) (by norm_num), hroot,
      show (4 : ℂ) * (1 / 2) = 2 by norm_num,
      show -(x : ℂ) ^ 2 / 2 = ((-(x ^ 2) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re, mul_assoc]
  have heven (y : ℝ) : f |y| = f y := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · simp [f, abs_of_nonpos hy]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [integral_Ici_eq_integral_Ioi, ← integral_comp_abs, ← hfull]
  simp_rw [heven]

end MathlibExt
