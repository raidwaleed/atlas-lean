/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharpness of the `L¹` bound for real-rooted trigonometric polynomials

The polynomial `(e^{iθ} - 1) / 2` satisfies every hypothesis of the bound and attains the value `4`.
The constant polynomial `1` has no zero and its integral exceeds `4`, so the hypothesis that a zero
exists cannot be dropped.
-/

open Complex Set
open MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted

private noncomputable def extremal (k : ℕ) : ℂ := if k = 0 then -(1 / 2) else 1 / 2

private lemma trigPoly_extremal (θ : ℂ) : trigPoly 1 extremal θ = (exp (I * θ) - 1) / 2 := by
  simp [trigPoly, extremal, Finset.sum_range_succ]
  ring

private lemma norm_trigPoly_extremal (θ : ℝ) :
    ‖trigPoly 1 extremal θ‖ = |Real.sin (θ / 2)| := by
  rw [trigPoly_extremal, norm_div, norm_exp_I_mul_ofReal_sub_one]
  simp

/-- The proved bound applies to `(e^{iθ} - 1) / 2`: all its hypotheses hold. -/
example : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly 1 extremal θ‖ ≤ 4 := by
  refine realRootedTrigPolynomialIntegralLeFour_holds 1 extremal
    ⟨0, by simp [trigPoly_extremal]⟩ (fun θ hθ => ?_) (fun θ _ => ?_)
    ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
  · rw [trigPoly_extremal, div_eq_zero_iff, or_iff_left two_ne_zero, sub_eq_zero,
      exp_eq_one_iff] at hθ
    obtain ⟨k, hk⟩ := hθ
    have h : θ = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ I_ne_zero
      rw [hk]
      push_cast
      ring
    rw [h, ofReal_im]
  · rw [norm_trigPoly_extremal]
    exact Real.abs_sin_le_one _
  · rw [norm_trigPoly_extremal, Real.sin_pi_div_two, abs_one]

/-- The constant `4` is attained by `(e^{iθ} - 1) / 2`. -/
example : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly 1 extremal θ‖ = 4 := by
  have h : ∀ θ ∈ uIcc 0 (2 * Real.pi), ‖trigPoly 1 extremal θ‖ = Real.sin (θ / 2) :=
    fun θ hθ => by
      rw [uIcc_of_le (by positivity)] at hθ
      rw [norm_trigPoly_extremal, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_comp_div _ two_ne_zero,
    integral_sin]
  norm_num

/-- Without a zero the bound fails: the constant polynomial `1` has integral `2 π > 4`. -/
example : (∀ θ : ℂ, trigPoly 0 (fun _ => 1) θ ≠ 0) ∧
    (∀ θ : ℝ, ‖trigPoly 0 (fun _ => 1) θ‖ = 1) ∧
    4 < ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly 0 (fun _ => 1) θ‖ := by
  have h : ∀ θ : ℂ, trigPoly 0 (fun _ => 1) θ = 1 := fun θ => by simp [trigPoly]
  refine ⟨fun θ => by simp [h], fun θ => by simp [h], ?_⟩
  simp only [h, norm_one, intervalIntegral.integral_const, smul_eq_mul]
  linarith [Real.pi_gt_three]
