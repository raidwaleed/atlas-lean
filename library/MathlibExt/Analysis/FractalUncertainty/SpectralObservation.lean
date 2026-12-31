/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.ThickObservation
public import MathlibExt.Analysis.FractalUncertainty.Spectrum
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.Ring

/-!
# Observing inverse transforms from bounds on their moments

Compute directional derivatives before applying Plancherel. A radial envelope for the
moments suffices, with no dimensional loss in the derivative order.
-/

open MeasureTheory FourierTransform Real Filter Metric VectorFourier
open scoped RealInnerProductSpace

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → ℂ}

/-- Multiplying a compactly supported `L²` spectrum by a continuous function preserves
both properties, without any global bound on the multiplier. -/
public lemma Spectrum.mul_continuous (hF : Spectrum F) {m : E → ℂ} (hm : Continuous m) :
    Spectrum (fun x ↦ m x * F x) := by
  obtain ⟨C, hC⟩ := hF.compact.isCompact.exists_bound_of_continuousOn hm.continuousOn
  refine ⟨hF.compact.mul_left (f := m), hF.mem.of_le_mul (c := C)
    (hm.aestronglyMeasurable.mul hF.mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)⟩
  by_cases hx : x ∈ tsupport F
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

private lemma directional (hF : Spectrum F) (v y : E) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ 𝓕⁻ F (y + a • v))
      (𝓕⁻ (fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫) * F ξ) (y + t • v)) t := by
  have hi : Integrable (fun ξ ↦ ‖ξ‖ * ‖F ξ‖) := by
    simpa only [norm_mul, Complex.norm_of_nonneg (norm_nonneg _)] using
      (hF.mul_continuous (show Continuous fun ξ : E ↦ (‖ξ‖ : ℂ) by fun_prop)).integrable.norm
  have hj : Integrable (fourierSMulRight (innerSL ℝ) F) := by
    refine (hi.const_mul (2 * π * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖)).mono'
      hF.mem.aestronglyMeasurable.fourierSMulRight (Eventually.of_forall fun ξ ↦ ?_)
    exact (norm_fourierSMulRight_le _ _ _).trans_eq (mul_assoc _ _ _)
  have ha : HasDerivAt (fun s : ℝ ↦ -(y + s • v)) (-v) t := by
    change HasDerivAt (-(fun s : ℝ ↦ y + s • v)) (-v) t
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add y).neg
  have h := (Real.hasFDerivAt_fourier hF.integrable hi _).comp_hasDerivAt t ha
  rw [Real.fourier_continuousLinearMap_apply hj] at h
  simp only [Real.fourierInv_eq_fourier_neg]
  convert h using 2
  · congr 2
  funext ξ
  rw [fourierSMulRight_apply, innerSL_apply_apply ℝ, inner_neg_right, Complex.real_smul,
    Complex.ofReal_neg, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma frequency_factor {v : E} (hv : ‖v‖ ≤ 1) (ξ : E) :
    ‖2 * π * Complex.I * ⟪ξ, v⟫‖ ≤ 2 * π * ‖ξ‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_of_nonneg pi_pos.le,
    Complex.norm_I, mul_one, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm ξ v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)) (by positivity)

/-- Let `p ∈ (0,1]`, `ε,A > 0`. Suppose the measurable observation set contains a closed
`p/4`-ball centered within `1/2` of each point. For every compactly supported `L²` spectrum
whose squared radial moments with factor `(2π‖ξ‖)^(2j)` have integral at most
`B * jetWeight A j ^ 2` with `B ≥ 0`, its mass is controlled by `ε * B` plus a uniform
multiple of the observed mass of its inverse transform. -/
public theorem spectral_observation (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A p ε : ℝ} (hA : 0 < A) (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : Set E, MeasurableSet V →
      (∀ x, ∃ c ∈ closedBall x (1 / 2), closedBall c (p / 4) ⊆ V) →
      ∀ (F : E → ℂ) (B : ℝ), 0 ≤ B → Spectrum F →
      (∀ j : ℕ, (∫ ξ, ((2 * π * ‖ξ‖) ^ j * ‖F ξ‖) ^ 2) ≤ B * jetWeight A j ^ 2) →
      mass volume F ≤ ε * B + C * mass volume (V.indicator (𝓕⁻ F)) := by
  obtain ⟨C, hC, h⟩ := thick_observation (volume : Measure E) hA hp hp' hε
  refine ⟨C, hC, ?_⟩
  intro V hV holes F B hB hF hbound
  rw [← hF.mass_inverse]
  apply h V hV holes _ B hB hF.inverse_mem
  intro v hv
  let a := fun ξ : E ↦ 2 * π * Complex.I * ⟪ξ, v⟫
  let G := fun (j : ℕ) ξ ↦ a ξ ^ j * F ξ
  have hg (j) : Spectrum (G j) := hF.mul_continuous (by unfold a; fun_prop)
  refine ⟨fun j ↦ 𝓕⁻ (G j), by simp [G], ?_, ?_, fun j ↦ (hg j).inverse_mem, ?_⟩
  · intro j
    have hc : Continuous (𝓕 (G j)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hg j).integrable
    simpa only [Function.comp_def, ← Real.fourierInv_eq_fourier_neg] using hc.comp continuous_neg
  · intro j y t
    simpa only [G, a, pow_succ', mul_assoc] using directional (hg j) v y t
  intro j
  rw [(hg j).mass_inverse]
  have hm : Integrable (fun ξ ↦ ((2 * π * ‖ξ‖) ^ j * ‖F ξ‖) ^ 2) := by
    have he (ξ : E) : ‖(((2 * π * ‖ξ‖) ^ j : ℝ) : ℂ)‖ = (2 * π * ‖ξ‖) ^ j :=
      Complex.norm_of_nonneg (by positivity)
    simpa only [norm_mul, he] using
      (hF.mul_continuous (show Continuous fun ξ : E ↦ (((2 * π * ‖ξ‖) ^ j : ℝ) : ℂ)
        by fun_prop)).mem.norm.integrable_sq
  refine le_trans (integral_mono (hg j).mem.norm.integrable_sq hm ?_) (hbound j)
  intro ξ
  simp only [G, norm_mul (a ξ ^ j), norm_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (frequency_factor hv ξ) j) (norm_nonneg _)) _

end FractalUncertainty
