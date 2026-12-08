/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ApproximateIdentityRealComplete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace MathlibExtTest.Analysis.Fourier.ApproximateIdentityRealComplete

open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

/-- Positive nonzero test for `tendsto_eLpNorm_sub_fejerMean`:
the indicator of `(0, 1]` has nonzero `L¹` norm (`1`) and its Fejér means converge to it in `L¹`. -/
theorem fejerMean_indicator_Ioc_positive :
    let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ))
    eLpNorm f 1 volume = 1 ∧
      Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0) := by
  intro f
  have hf : Integrable f :=
    (integrableOn_const (C := (1 : ℂ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  refine ⟨?_, tendsto_eLpNorm_sub_fejerMean hf⟩
  change eLpNorm ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))) 1 volume = 1
  rw [eLpNorm_indicator_const (s := Set.Ioc (0 : ℝ) 1) (c := (1 : ℂ))
    measurableSet_Ioc.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
  simp [Real.volume_Ioc]

/-- Genuine negative boundary test: dropping `hf : Integrable f` for the nonzero constant function
`f ≡ 1` makes the Fourier integral `∫ y, exp (-i y ξ) * 1 dy = 0` (by non-integrability), so every
Fejér mean vanishes identically and `eLpNorm (f - σ_N) 1 volume = ⊤`, which does not tend to `0`. -/
theorem fejerMean_fails_for_nonintegrable_const :
    let f : ℝ → ℂ := fun _ => (1 : ℂ)
    ¬ Integrable f ∧
      ¬ Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0) := by
  intro f
  have hNotInt : ∀ ξ : ℝ, ¬ Integrable (fun y : ℝ => Complex.exp (-(y * ξ * Complex.I)) * f y) := by
    intro ξ hInt
    have hNorm : (fun y : ℝ => ‖Complex.exp (-(y * ξ * Complex.I)) * f y‖) = fun _ => (1 : ℝ) := by
      funext y
      have hArg : -(y * ξ * Complex.I) = (((-(y * ξ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      simp only [f, mul_one, hArg, Complex.norm_exp_ofReal_mul_I]
    have hConst : Integrable (fun _ : ℝ => (1 : ℝ)) volume := by
      rw [← hNorm]
      exact hInt.norm
    have hBad := (integrable_const_iff (c := (1 : ℝ)) (μ := (volume : Measure ℝ))).mp hConst
    rcases hBad with h0 | hFin
    · exact one_ne_zero h0
    · have hLt : (volume : Measure ℝ) Set.univ < ⊤ := hFin.measure_univ_lt_top
      simp at hLt
  refine ⟨?_, ?_⟩
  · intro hInt
    exact hNotInt 0 (by simpa [f] using hInt)
  · intro hLim
    have hTop : (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) = fun _ => ⊤ := by
      funext N
      have hZero : ∀ ξ : ℝ, ∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y = 0 :=
        fun ξ => integral_undef (hNotInt ξ)
      simp only [hZero, mul_zero, zero_mul, intervalIntegral.integral_zero, sub_zero]
      change eLpNorm (fun _ : ℝ => (1 : ℂ)) 1 volume = ⊤
      rw [eLpNorm_const (1 : ℂ) one_ne_zero (NeZero.ne _)]
      simp
    rw [hTop] at hLim
    have hEq : (⊤ : ENNReal) = 0 := tendsto_nhds_unique tendsto_const_nhds hLim
    exact ENNReal.top_ne_zero hEq

end MathlibExtTest.Analysis.Fourier.ApproximateIdentityRealComplete
