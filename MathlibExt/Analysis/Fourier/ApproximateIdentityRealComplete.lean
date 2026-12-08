/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Fourier.ApproximateIdentityReal
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fejér means on `ℝ` in `L¹`

Proves `tendsto_eLpNorm_sub_fejerMean` by rewriting the Fejér mean for `N > 0` via Fubini's
theorem as the convolution of `f` with the rescaled Fejér kernel `u ↦ N * K (N * u)` where
`K u = sinc (u / 2) ^ 2 / (2 * π)`, establishing `Integrable K` and `∫ u, K u = 1` via
Fourier inversion on the tent function `max (1 - |ξ|) 0`, and applying
`tendsto_eLpNorm_convolution_rescale_sub`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

open MeasureTheory Filter Topology Real
open scoped Convolution ENNReal FourierTransform

private noncomputable def fejerKernel (u : ℝ) : ℝ :=
  Real.sinc (u / 2) ^ 2 / (2 * π)

private def tent (ξ : ℝ) : ℝ :=
  max (1 - |ξ|) 0

private lemma fejerKernel_nonneg (u : ℝ) : 0 ≤ fejerKernel u :=
  div_nonneg (sq_nonneg _) (by positivity)

private lemma fejerKernel_le_bound (u : ℝ) :
    ‖fejerKernel u‖ ≤ (4 / π) * (1 + u ^ 2)⁻¹ := by
  rw [Real.norm_of_nonneg (fejerKernel_nonneg u)]
  have hpi : 0 < π := Real.pi_pos
  have hden : 0 < 1 + u ^ 2 := by positivity
  by_cases hu : |u| ≤ 1
  · have hs : Real.sinc (u / 2) ^ 2 ≤ 1 := by
      have := Real.abs_sinc_le_one (u / 2)
      nlinarith [sq_abs (Real.sinc (u / 2)), abs_nonneg (Real.sinc (u / 2))]
    have hu2 : u ^ 2 ≤ 1 := by
      nlinarith [sq_abs u, abs_nonneg u]
    have h1 : fejerKernel u ≤ 1 / (2 * π) := by
      unfold fejerKernel
      exact div_le_div_of_nonneg_right hs (by positivity)
    have h2 : 1 / (2 * π) ≤ (4 / π) * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 h2
  · push Not at hu
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, abs_zero] at hu
      linarith
    have hu2_gt : 1 < u ^ 2 := by
      nlinarith [sq_abs u, abs_nonneg u]
    have hs : Real.sinc (u / 2) ^ 2 ≤ 4 / u ^ 2 := by
      rw [Real.sinc_of_ne_zero (div_ne_zero hu0 two_ne_zero), div_pow]
      have hsin : Real.sin (u / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (u / 2)
      calc Real.sin (u / 2) ^ 2 / (u / 2) ^ 2
          ≤ 1 / (u / 2) ^ 2 := div_le_div_of_nonneg_right hsin (by positivity)
        _ = 4 / u ^ 2 := by field_simp [hu0]; ring
    have h1 : fejerKernel u ≤ 2 / (π * u ^ 2) := by
      unfold fejerKernel
      calc Real.sinc (u / 2) ^ 2 / (2 * π)
          ≤ (4 / u ^ 2) / (2 * π) := div_le_div_of_nonneg_right hs (by positivity)
        _ = 2 / (π * u ^ 2) := by field_simp [hpi.ne', hu0]; ring
    have h2 : 2 / (π * u ^ 2) ≤ (4 / π) * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 h2

private lemma integrable_fejerKernel : Integrable fejerKernel := by
  have hcont : Continuous fejerKernel :=
    ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2).div_const (2 * π)
  exact (integrable_inv_one_add_sq.const_mul (4 / π)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fejerKernel_le_bound)

private lemma integral_tent_exp (u : ℝ) :
    ∫ ξ in (-1 : ℝ)..1, ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) =
      ((Real.sinc (u / 2) ^ 2 : ℝ) : ℂ) := by
  have hSplit :
      ∫ ξ in (-1 : ℝ)..1, ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) =
      (∫ ξ in (-1 : ℝ)..0, ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I)) +
      (∫ ξ in (0 : ℝ)..1, ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun ξ : ℝ =>
        ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I)) := by
      have ht : Continuous tent := ((continuous_const.sub continuous_abs).max continuous_const)
      exact (Complex.continuous_ofReal.comp ht).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const))
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hSplit]
  have hNeg :
      ∫ ξ in (-1 : ℝ)..0, ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) =
      ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (-((u : ℂ) * (ξ : ℂ) * Complex.I)) := by
    have hComp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun ξ : ℝ => ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I))
    rw [neg_zero] at hComp
    rw [← hComp]
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    have htent : tent (-ξ) = 1 - ξ := by
      simp only [tent, abs_neg, abs_of_nonneg hξ.1]
      exact max_eq_left (by linarith [hξ.2])
    rw [htent]
    congr 2
    push_cast
    ring
  have hPos :
      ∫ ξ in (0 : ℝ)..1, ((tent ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) =
      ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    have htent : tent ξ = 1 - ξ := by
      simp only [tent, abs_of_nonneg hξ.1]
      exact max_eq_left (by linarith [hξ.2])
    rw [htent]
  rw [hNeg, hPos]
  have hcont1 : Continuous (fun ξ : ℝ =>
      ((1 - ξ : ℝ) : ℂ) * Complex.exp (-((u : ℂ) * (ξ : ℂ) * Complex.I))) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))
  have hcont2 : Continuous (fun ξ : ℝ =>
      ((1 - ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  rw [← intervalIntegral.integral_add
    (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hReal :
      ∫ ξ in (0 : ℝ)..1,
        (((1 - ξ : ℝ) : ℂ) * Complex.exp (-((u : ℂ) * (ξ : ℂ) * Complex.I)) +
          ((1 - ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I)) =
      ((∫ ξ in (0 : ℝ)..1, 2 * (1 - ξ) * Real.cos (u * ξ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have hcos : Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) +
        Complex.exp (-((u : ℂ) * (ξ : ℂ) * Complex.I)) = ((2 * Real.cos (u * ξ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      push_cast
      have hne : (2 : ℂ) ≠ 0 := two_ne_zero
      field_simp [hne]
    calc ((1 - ξ : ℝ) : ℂ) * Complex.exp (-((u : ℂ) * (ξ : ℂ) * Complex.I)) +
          ((1 - ξ : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I)
        = ((1 - ξ : ℝ) : ℂ) * (Complex.exp ((u : ℂ) * (ξ : ℂ) * Complex.I) +
            Complex.exp (-((u : ℂ) * (ξ : ℂ) * Complex.I))) := by ring
      _ = ((1 - ξ : ℝ) : ℂ) * ((2 * Real.cos (u * ξ) : ℝ) : ℂ) := by rw [hcos]
      _ = ((2 * (1 - ξ) * Real.cos (u * ξ) : ℝ) : ℂ) := by push_cast; ring
  rw [hReal]
  congr 1
  by_cases hu : u = 0
  · subst hu
    have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 * (1 - ξ) * Real.cos (0 * ξ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 ξ := by
        simpa using (hasDerivAt_id ξ).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ξ) ξ := by
        simpa using hasDerivAt_pow 2 ξ
      convert h1.sub h2 using 1
      simp only [zero_mul, Real.cos_zero, mul_one]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun ξ : ℝ => 2 * (1 - ξ) * Real.cos (0 * ξ)).intervalIntegrable
        _ _)]
    simp [Real.sinc_zero]
    norm_num
  · let F : ℝ → ℝ := fun x => 2 * ((1 - x) * Real.sin (u * x) / u - Real.cos (u * x) / u ^ 2)
    have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (2 * (1 - ξ) * Real.cos (u * ξ)) ξ := by
      intro ξ _
      have hux : HasDerivAt (fun x : ℝ => u * x) u ξ := by
        simpa using (hasDerivAt_id ξ).const_mul u
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (u * x)) (Real.cos (u * ξ) * u) ξ :=
        (Real.hasDerivAt_sin (u * ξ)).comp ξ hux
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (u * x)) (-Real.sin (u * ξ) * u) ξ :=
        (Real.hasDerivAt_cos (u * ξ)).comp ξ hux
      have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) ξ :=
        (hasDerivAt_id ξ).const_sub (1 : ℝ)
      have hprod := ((h1x.mul hsin).div_const u).sub (hcos.div_const (u ^ 2))
      convert hprod.const_mul 2 using 1
      field_simp [hu]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun ξ : ℝ => 2 * (1 - ξ) * Real.cos (u * ξ)).intervalIntegrable
        _ _)]
    have hcos_half : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (u / 2)
      have hsq := Real.sin_sq_add_cos_sq (u / 2)
      have hmul : 2 * (u / 2) = u := by ring
      rw [hmul] at h2
      linarith
    rw [Real.sinc_of_ne_zero (div_ne_zero hu two_ne_zero)]
    simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero]
    field_simp [hu]
    nlinarith [hcos_half]

private lemma integral_fejerKernel_eq_one : ∫ u : ℝ, fejerKernel u = 1 := by
  let g : ℝ → ℂ := fun ξ => ((tent ξ : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_abs).max continuous_const)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (fun ξ hξ => ?_)
    by_contra hnot
    rw [Function.mem_support] at hξ
    apply hξ
    have habs : 1 < |ξ| := by
      rw [Set.mem_Icc] at hnot
      rw [lt_abs]
      push Not at hnot
      by_cases h1 : -1 ≤ ξ
      · left; exact hnot h1
      · right; linarith
    simp only [g, tent, max_eq_right (show 1 - |ξ| ≤ 0 by linarith), Complex.ofReal_zero]
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hFg : ∀ w : ℝ, 𝓕 g w = ((Real.sinc (π * w) ^ 2 : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_eq']
    have hSupport : ∫ v : ℝ, Complex.exp ((↑(-2 * π * inner ℝ v w) * Complex.I)) • g v =
        ∫ v in (-1 : ℝ)..1,
          ((tent v : ℝ) : ℂ) * Complex.exp (((-2 * π * w : ℝ) : ℂ) * (v : ℂ) * Complex.I) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
      funext v
      by_cases hIoc : v ∈ Set.Ioc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hIoc]
        simp only [smul_eq_mul, g, RCLike.inner_apply, conj_trivial]
        rw [mul_comm]
        congr 2
        push_cast
        ring
      · rw [Set.indicator_of_notMem hIoc]
        have habs : 1 ≤ |v| := by
          rw [Set.mem_Ioc] at hIoc
          push Not at hIoc
          by_cases h1 : -1 < v
          · exact le_trans (hIoc h1).le (le_abs_self v)
          · have hle : v ≤ -1 := not_lt.mp h1
            rw [abs_of_neg (by linarith)]
            linarith
        simp only [smul_eq_mul, g, tent, max_eq_right (show 1 - |v| ≤ 0 by linarith),
          Complex.ofReal_zero, mul_zero]
    rw [hSupport, integral_tent_exp (-2 * π * w)]
    congr 2
    have harg : -2 * π * w / 2 = -(π * w) := by ring
    rw [harg, Real.sinc_neg]
  have hFg_eq : 𝓕 g = fun w : ℝ => ((Real.sinc (π * w) ^ 2 : ℝ) : ℂ) := funext hFg
  have hFg_int : Integrable (𝓕 g) := by
    rw [hFg_eq]
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have h1 : Integrable (fun w : ℝ => fejerKernel (2 * π * w)) :=
      integrable_fejerKernel.comp_mul_left' h2pi
    have h2 : Integrable (fun w : ℝ => Real.sinc (π * w) ^ 2) := by
      have hEq : (fun w : ℝ => Real.sinc (π * w) ^ 2) =
          fun w : ℝ => (2 * π) * fejerKernel (2 * π * w) := by
        funext w
        simp only [fejerKernel]
        have harg : 2 * π * w / 2 = π * w := by ring
        rw [harg, mul_div_cancel₀ _ h2pi]
      rw [hEq]
      exact h1.const_mul (2 * π)
    exact Complex.ofRealCLM.integrable_comp h2
  have hInv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) 0
  rw [Real.fourierInv_eq', hFg_eq] at hInv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, g, tent, abs_zero, sub_zero, max_eq_left zero_le_one,
    Complex.ofReal_one] at hInv
  have hSincInt : ∫ w : ℝ, Real.sinc (π * w) ^ 2 = 1 := by
    have hC : ((∫ w : ℝ, Real.sinc (π * w) ^ 2 : ℝ) : ℂ) = 1 := by
      have hOf := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ))
        (f := fun w : ℝ => Real.sinc (π * w) ^ 2)
      exact hOf.symm.trans hInv
    exact Complex.ofReal_injective hC
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hComp := Measure.integral_comp_mul_left (g := fejerKernel) (a := 2 * π)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos), smul_eq_mul] at hComp
  have hEq : (fun w : ℝ => fejerKernel (2 * π * w)) =
      fun w : ℝ => (2 * π)⁻¹ * Real.sinc (π * w) ^ 2 := by
    funext w
    simp only [fejerKernel, div_eq_inv_mul]
    have harg : 2⁻¹ * (2 * π * w) = π * w := by ring
    rw [harg]
  rw [hEq, integral_const_mul, hSincInt, mul_one] at hComp
  have hne : (2 * π)⁻¹ ≠ 0 := inv_ne_zero h2pi_pos.ne'
  have hMul := congrArg (fun x => (2 * π) * x) hComp
  simp only [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at hMul
  exact hMul.symm

private lemma fejerMean_eq_scaledConvolution {f : ℝ → ℂ} (hf : Integrable f)
    {N : ℝ} (hN : 0 < N) (x : ℝ) :
    (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) *
            Complex.exp (x * ξ * Complex.I) =
      ((fun u => (N⁻¹)⁻¹ * fejerKernel (u / N⁻¹))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  have hN_le : -N ≤ N := by linarith
  have hInner : ∀ ξ : ℝ,
      ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I) =
      ∫ y : ℝ, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp (((x - y : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) * f y := by
    intro ξ
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1
    funext y
    have hExp : Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (x * ξ * Complex.I) =
        Complex.exp (((x - y : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * (Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I)
        = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            (Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (x * ξ * Complex.I)) * f y := by
          ring
      _ = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            Complex.exp (((x - y : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) * f y := by
          rw [hExp]
  simp_rw [hInner]
  rw [intervalIntegral.integral_of_le hN_le]
  let F : ℝ × ℝ → ℂ := fun p =>
    ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) *
      Complex.exp (((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) * f p.2
  have hF_int : Integrable F ((volume.restrict (Set.Ioc (-N) N)).prod volume) := by
    have hMeas : AEStronglyMeasurable F ((volume.restrict (Set.Ioc (-N) N)).prod volume) := by
      have h1 : Continuous (fun p : ℝ × ℝ =>
          ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) *
            Complex.exp (((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I)) := by
        have ht : Continuous (fun p : ℝ × ℝ => max (1 - |p.1 / N|) 0) :=
          (continuous_const.sub ((continuous_fst.div_const N).abs)).max continuous_const
        have he : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
              (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)
        exact (Complex.continuous_ofReal.comp ht).mul he
      exact h1.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
    have hDom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖)
        ((volume.restrict (Set.Ioc (-N) N)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hf.norm
    refine hDom.mono' hMeas (Eventually.of_forall fun p => ?_)
    have hExpNorm : ‖Complex.exp (((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I)‖ = 1 := by
      have hArg : ((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I =
          (((x - p.2) * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hArg, Complex.norm_exp_ofReal_mul_I]
    have hTentLe : ‖((max (1 - |p.1 / N|) 0 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [abs_nonneg (p.1 / N)]) zero_le_one
    calc ‖F p‖ = ‖((max (1 - |p.1 / N|) 0 : ℝ) : ℂ)‖ *
            ‖Complex.exp (((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I)‖ * ‖f p.2‖ := by
          simp only [F, norm_mul]
      _ ≤ 1 * 1 * ‖f p.2‖ := by rw [hExpNorm]; gcongr
      _ = 1 * ‖f p.2‖ := by ring
  rw [MeasureTheory.integral_integral_swap hF_int, ← integral_const_mul]
  have hXi : ∀ y : ℝ,
      (1 / (2 * π) : ℂ) *
        (∫ ξ in Set.Ioc (-N) N,
          ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            Complex.exp (((x - y : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) * f y) =
      ((N * fejerKernel (N * (x - y)) : ℝ) : ℂ) * f y := by
    intro y
    rw [integral_mul_const, ← mul_assoc, ← intervalIntegral.integral_of_le hN_le]
    congr 1
    have hComp := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) (c := N) hN.ne'
      (f := fun ξ : ℝ => ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp (((x - y : ℝ) : ℂ) * (ξ : ℂ) * Complex.I))
    have hLim1 : N * (-1 : ℝ) = -N := by ring
    have hLim2 : N * (1 : ℝ) = N := by ring
    rw [hLim1, hLim2] at hComp
    have hIntegrand :
        (fun t : ℝ => ((max (1 - |(N * t) / N|) 0 : ℝ) : ℂ) *
          Complex.exp (((x - y : ℝ) : ℂ) * ((N * t : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ => ((tent t : ℝ) : ℂ) *
          Complex.exp (((N * (x - y) : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      funext t
      have hdiv : N * t / N = t := mul_div_cancel_left₀ t hN.ne'
      rw [hdiv]
      congr 2
      push_cast
      ring
    rw [hIntegrand, integral_tent_exp (N * (x - y))] at hComp
    have hNinv : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    have hIntVal : ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp (((x - y : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) =
        (N : ℂ) * ((Real.sinc (N * (x - y) / 2) ^ 2 : ℝ) : ℂ) := by
      have hMul := congrArg (fun z : ℂ => (N : ℂ) * z) hComp
      simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hNinv, one_mul] at hMul
      exact hMul.symm
    rw [hIntVal]
    simp only [fejerKernel, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  simp_rw [hXi]
  rw [convolution_def]
  have hSub := integral_sub_left_eq_self
    (fun y : ℝ => ((N * fejerKernel (N * y) : ℝ) : ℂ) * f (x - y)) volume x
  have hEq1 : (fun y : ℝ => ((N * fejerKernel (N * (x - y)) : ℝ) : ℂ) * f y) =
      fun y : ℝ => ((N * fejerKernel (N * (x - y)) : ℝ) : ℂ) * f (x - (x - y)) := by
    funext y
    rw [sub_sub_cancel]
  rw [hEq1, hSub]
  congr 1
  funext u
  simp only [ContinuousLinearMap.lsmul_apply, inv_inv, div_inv_eq_mul, mul_comm u N,
    Complex.real_smul]

/-- **Fejér means of the Fourier integral in `L¹(ℝ)`** (FourierAnalysis notes, Section 1,
Theorem 3). For `f ∈ L¹(ℝ)` with `f̂(ξ) = ∫ f(y) e^{-iyξ} dy`, the means
`σ_N(x) = (1/2π) ∫_{-N}^{N} (1 - |ξ/N|)⁺ f̂(ξ) e^{ixξ} dξ` converge to `f` in `L¹` as `N → ∞`. -/
public theorem tendsto_eLpNorm_sub_fejerMean {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0) := by
  have hConv := (tendsto_eLpNorm_convolution_rescale_sub integrable_fejerKernel
    integral_fejerKernel_eq_one hf).comp tendsto_inv_atTop_nhdsGT_zero
  refine hConv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  dsimp only [Function.comp_def]
  have hNeg : (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
      ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I)) =
      -(fun x : ℝ =>
        ((fun u => (N⁻¹)⁻¹ * fejerKernel (u / N⁻¹))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) := by
    funext x
    simp only [Pi.neg_apply, neg_sub, fejerMean_eq_scaledConvolution hf hN x]
  rw [hNeg, eLpNorm_neg]

end MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted
