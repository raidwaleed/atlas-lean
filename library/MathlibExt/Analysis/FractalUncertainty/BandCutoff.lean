/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.BandKernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Band-limited cutoffs of bounded sets

At resolution `r` convolve the indicator of a neighborhood with the same probability
density after a change of scale. The support cost in frequency space is at most `M/r`,
where `M` depends only on the tolerated leakage and the relative width.
-/

open MeasureTheory FourierTransform Metric Set Filter
open scoped Convolution RealInnerProductSpace Pointwise

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma convolve_indicator {P : E → ℝ} {A : E → ℂ} (hi : Integrable P)
    (ha : Continuous A) (hs : HasCompactSupport A) (he : ∀ z, 𝓕⁻ A z = (P z : ℂ))
    {U : Set E} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) :
    ∃ G : E → ℂ, Continuous G ∧ Function.support G ⊆ Function.support A ∧
      ∀ x : E, 𝓕⁻ G x = ((∫ z in (fun y ↦ x - y) ⁻¹' U, P z : ℝ) : ℂ) := by
  let f := U.indicator (fun _ ↦ (1 : ℂ))
  have hf : Integrable f := (integrable_indicator_iff hu).mpr
    (integrableOn_const hb.measure_lt_top.ne)
  have ht : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf
  let K := 𝓕⁻ A
  have hK : K = fun z ↦ (P z : ℂ) := funext he
  have hk : Integrable K := by rw [hK]; exact hi.ofReal
  have hai : Integrable A := ha.integrable_of_hasCompactSupport hs
  have hc : Continuous (𝓕 A) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hai
  have hr (x : E) : K x = 𝓕 A (-x) := Real.fourierInv_eq_fourier_neg A x
  have hr' : 𝓕 A = (fun x ↦ K (-x)) := by funext x; simp [hr]
  have he' : 𝓕 K = A := ha.fourier_fourierInv_eq hai (hr' ▸ hk.comp_neg)
  have hkc : Continuous K := (funext hr).symm ▸ hc.comp continuous_neg
  have hm : BddAbove (range fun x ↦ ‖K x‖) := by
    refine ⟨∫ z, ‖A z‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    change ‖K x‖ ≤ _
    rw [hr]
    exact Real.norm_fourier_le_integral_norm A _
  let L := ContinuousLinearMap.mul ℂ ℂ
  let g := K ⋆[L, volume] f
  have hg : Continuous g := hm.continuous_convolution_left_of_integrable L hkc hf
  have hgi : Integrable g := hk.integrable_convolution L hf
  have heq : 𝓕 g = fun z ↦ A z * 𝓕 f z := by
    funext z
    rw [← he']
    exact Real.fourier_mul_convolution_eq hk hf z
  have hgc : Continuous (𝓕 g) := heq.symm ▸ ha.mul ht
  have hgs : Function.support (𝓕 g) ⊆ Function.support A := by
    apply Function.support_subset_iff'.mpr
    intro x hx
    simp only [Function.mem_support, not_not] at hx
    simp only [heq, hx, zero_mul]
  refine ⟨𝓕 g, hgc, hgs, ?_⟩
  rw [hg.fourierInv_fourier_eq hgi (hgc.integrable_of_hasCompactSupport (hs.mono hgs))]
  intro x
  have hmeas : MeasurableSet ((fun y ↦ x - y) ⁻¹' U) := hu.preimage (by fun_prop)
  rw [← integral_complex_ofReal, ← integral_indicator hmeas]
  unfold g L
  rw [convolution_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : x - z ∈ U <;> simp [f, hK, hz]

/-- For width `p > 0` and leakage `ε > 0` there is an `M > 0` such that for bounded `X`
and `r > 0` the inverse transform of a continuous spectrum supported within radius `M/r`
has modulus at least `1-ε` on `X`, at most one everywhere, and at most `ε` outside the
open `p*r` neighborhood of `X`. -/
public theorem exists_band_cutoff {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ X : Set E, Bornology.IsBounded X → ∀ r : ℝ, 0 < r →
      ∃ G : E → ℂ, Continuous G ∧ HasCompactSupport G ∧
        (∀ ξ ∈ Function.support G, ‖ξ‖ ≤ M / r) ∧ (∀ x, ‖𝓕⁻ G x‖ ≤ 1) ∧
        (∀ x ∈ X, 1 - ε ≤ ‖𝓕⁻ G x‖) ∧ (∀ x ∉ thickening (p * r) X, ‖𝓕⁻ G x‖ ≤ ε) := by
  obtain ⟨P, A, hi, hn, hm, ha, hs, he⟩ := exists_band_kernel E
  obtain ⟨R, hR, ht⟩ := small_tail hi hm hε
  obtain ⟨B, hB⟩ := hs.isCompact.isBounded.subset_closedBall 0
  let L := 2 * R / p
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L * (|B| + 1), by positivity, ?_⟩
  intro X hX r hr
  let b := L / r
  have hb : 0 < b := div_pos hL hr
  have hbr : b * (p * r) = 2 * R := by unfold b L; field_simp
  let U := thickening R (b • X)
  obtain ⟨G, hg, hgs, hg'⟩ := convolve_indicator hi ha hs he
    (show MeasurableSet U from isOpen_thickening.measurableSet) (hX.smul₀ b).thickening
  have hgc := hs.mono hgs
  let H := dilateSpectrum b G
  have hH : Continuous H := by unfold H dilateSpectrum; fun_prop
  let V := fun x : E ↦ (fun z ↦ b • x - z) ⁻¹' U
  have heq (x : E) : ‖𝓕⁻ H x‖ = ∫ z in V x, P z := by
    unfold H
    rw [inverse_dilate hb, hg', Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hn)]
  refine ⟨H, hH, compact_dilate hgc hb, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    have h₀ := mem_closedBall.mp (hB (subset_tsupport A (hgs (support_dilate hξ))))
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hb] at h₀
    rw [show L * (|B| + 1) / r = b * (|B| + 1) by unfold b; ring]
    exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) hb.le)
  · intro x
    rw [heq]
    exact (setIntegral_le_integral hi (Eventually.of_forall hn)).trans_eq hm
  · intro x hx
    rw [heq]
    have hsub : ball (0 : E) R ⊆ V x := by
      intro z hz
      apply mem_thickening_iff.mpr
      exact ⟨b • x, smul_mem_smul_set hx, by rwa [dist_self_sub_left, ← mem_ball_zero_iff]⟩
    have h₁ := setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall fun z ↦ @hsub z)
    have h₂ := integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := R)) hi
    linarith
  intro x hx
  rw [heq]
  refine le_trans (setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn) ?_) ht
  refine Eventually.of_forall fun z hz hball ↦ ?_
  obtain ⟨u, hu, hdist⟩ := mem_thickening_iff.mp (show b • x - z ∈ U from hz)
  obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hu
  apply hx
  refine mem_thickening_iff.mpr ⟨y, hy, ?_⟩
  have htr := dist_triangle (b • x) (b • x - z) (b • y)
  rw [dist_smul₀, Real.norm_of_nonneg hb.le, dist_self_sub_right] at htr
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [hbr]
  linarith [mem_ball_zero_iff.mp hball]

end FractalUncertainty
