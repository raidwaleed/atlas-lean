/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.Spectrum
public import MathlibExt.Analysis.FractalUncertainty.ScaleGeometry
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Elementary operations on compact spectra

The normalization of the spectral dilation yields exact composition on the physical side.
Multiplication by an inverse Fourier integral becomes convolution of compact spectra,
so its support can be followed without taking a closure at each scale.
-/

open MeasureTheory FourierTransform Metric Set
open scoped Convolution Pointwise RealInnerProductSpace

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F G : E → ℂ} {r : ℝ}

/-- The spectral change of variables corresponding to the map `x ↦ r • x` in space. -/
@[expose] public noncomputable def dilateSpectrum (r : ℝ) (F : E → ℂ) (x : E) : ℂ :=
  (r ^ Module.finrank ℝ E)⁻¹ • F (r⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A dilated function can be nonzero only over the old support. -/
public lemma support_dilate {x : E} (hx : x ∈ Function.support (dilateSpectrum r F)) :
    r⁻¹ • x ∈ Function.support F := by
  contrapose hx
  simp only [Function.mem_support, not_not] at hx ⊢
  rw [dilateSpectrum, hx, smul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Dilation by a positive scalar preserves compact support. -/
public lemma compact_dilate (hF : HasCompactSupport F) (hr : 0 < r) :
    HasCompactSupport (dilateSpectrum r F) :=
  (hF.comp_smul (inv_ne_zero hr.ne')).comp_left
    (g := fun z ↦ (r ^ Module.finrank ℝ E)⁻¹ • z) (smul_zero _)

/-- A positive dilation preserves the class of compact square-integrable spectra. -/
public theorem Spectrum.dilate (hF : Spectrum F) (hr : 0 < r) : Spectrum (dilateSpectrum r F) := by
  have hi := hF.integrable.comp_smul (inv_ne_zero hr.ne')
  have hs := (memLp_two_iff_integrable_sq_norm hF.mem.aestronglyMeasurable).mp hF.mem
  have hm : MemLp (fun z ↦ F (r⁻¹ • z)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
      (hs.comp_smul (inv_ne_zero hr.ne'))
  exact ⟨compact_dilate hF.compact hr, hm.const_smul (r ^ Module.finrank ℝ E)⁻¹⟩

/-- For `r > 0`, the inverse integral after spectral dilation at `x` is the original
inverse integral at `r • x`. -/
public lemma inverse_dilate (hr : 0 < r) (F : E → ℂ) (x : E) :
    𝓕⁻ (dilateSpectrum r F) x = 𝓕⁻ F (r • x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun y ↦ Real.fourierChar ⟪y, x⟫ • dilateSpectrum r F y
  have he := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  have hpoint (y : E) : g (r • y) = (r ^ Module.finrank ℝ E)⁻¹ •
      (Real.fourierChar ⟪y, r • x⟫ • F y) := by
    simp only [g, dilateSpectrum, inv_smul_smul₀ hr.ne', real_inner_smul_left,
      real_inner_smul_right, Circle.smul_def, Complex.real_smul, smul_eq_mul]
    ring
  simp_rw [hpoint] at he
  rw [integral_smul] at he
  have h := congrArg (fun z : ℂ ↦ (r ^ Module.finrank ℝ E) • z) he.symm
  simpa only [smul_inv_smul₀ (pow_ne_zero _ hr.ne')] using h

/-- The Jacobian of positive dilation for square mass. -/
public lemma mass_comp_smul (hr : 0 < r) (f : E → ℂ) :
    mass volume (fun x ↦ f (r • x)) = (r ^ Module.finrank ℝ E)⁻¹ * mass volume f :=
  Measure.integral_comp_smul_of_nonneg volume (fun y ↦ ‖f y‖ ^ 2) r (hR := hr.le)

/-- Convolution with a continuous compact spectrum preserves the class and implements
pointwise multiplication by its inverse Fourier transform. -/
public lemma Spectrum.multiply (hF : Spectrum F) (hG : Continuous G) (hc : HasCompactSupport G) :
    ∃ U, Spectrum U ∧ Function.support U ⊆ Function.support G + Function.support F ∧
      ∀ x, 𝓕⁻ U x = 𝓕⁻ G x * 𝓕⁻ F x := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let U := G ⋆[L, volume] F
  have hu : HasCompactSupport U := hc.convolution L hF.compact
  have ht : Continuous U := hc.continuous_convolution_left L hG hF.integrable.locallyIntegrable
  refine ⟨U, ⟨hu, ht.memLp_of_hasCompactSupport hu⟩, support_convolution_subset L, ?_⟩
  intro x
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq (hG.integrable_of_hasCompactSupport hc) hF.integrable _

end FractalUncertainty
