/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SquareMass
public import Mathlib.Analysis.Fourier.LpSpace
import MathlibExt.Analysis.Fourier.HausdorffYoungSchwartz
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrable representatives of the inverse Fourier transform

For the iteration we keep an actual compactly supported function in frequency space.
Reflection identifies the inverse transform on these representatives with the inverse
isometry on `L²`.
-/

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp ℂ 2 (volume : Measure E)

private lemma inverse_reflect (f : L²) :
    𝓕⁻ f = Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) (𝓕 f) := by
  let P := Measure.measurePreserving_neg (volume : Measure E)
  let R : L² →ₗᵢ[ℂ] L² := Lp.compMeasurePreservingₗᵢ ℂ Neg.neg P
  change 𝓕⁻ f = R (𝓕 f)
  apply DenseRange.induction_on (p := fun u : L² ↦ 𝓕⁻ u = R (𝓕 u))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq (Lp.fourierTransformₗᵢ E ℂ).symm.continuous
      (R.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  intro u
  simp only [toLpCLM_apply, toLp_fourier_eq, toLp_fourierInv_eq]
  apply Lp.ext
  have h₁ := (𝓕⁻ u).coeFn_toLp (p := 2) two_ne_zero (volume : Measure E)
  have h₂ := (𝓕 u).coeFn_toLp (p := 2) two_ne_zero (volume : Measure E)
  have h₃ := Lp.coeFn_compMeasurePreserving ((𝓕 u).toLp 2) P
  refine h₁.trans (EventuallyEq.trans ?_ h₃.symm)
  refine EventuallyEq.trans ?_ (P.quasiMeasurePreserving.ae_eq_comp h₂).symm
  exact Eventually.of_forall fun x ↦ by
    simp only [fourierInv_coe, fourier_coe, Function.comp_apply, Real.fourierInv_eq_fourier_neg]

variable {F : E → ℂ}

/-- For an integrable square-integrable spectrum, the inverse Fourier integral represents
the inverse isometry. -/
public theorem inverse_ae (hi : Integrable F) (hm : MemLp F 2) :
    𝓕⁻ F =ᵐ[volume] (𝓕⁻ (hm.toLp F) : L²) := by
  rw [inverse_reflect]
  have he := MathlibExt.Analysis.Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 hi hm
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm
  refine EventuallyEq.trans ?_
    ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp he)
  exact Eventually.of_forall fun x ↦ Real.fourierInv_eq_fourier_neg F x

/-- A square-integrable spectrum of compact support. The function may be discontinuous. -/
public structure Spectrum (F : E → ℂ) : Prop where
  compact : HasCompactSupport F
  mem : MemLp F 2

/-- A square-integrable spectrum of compact support is integrable. -/
public lemma Spectrum.integrable (hF : Spectrum F) : Integrable F := by
  have hi := (hF.mem.locallyIntegrable (by norm_num)).integrableOn_isCompact hF.compact.isCompact
  exact hi.integrable_of_forall_notMem_eq_zero (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)

/-- The inverse Fourier integral of a compactly supported `L²` spectrum belongs to `L²`. -/
public lemma Spectrum.inverse_mem (hF : Spectrum F) : MemLp (𝓕⁻ F) 2 :=
  (memLp_congr_ae (inverse_ae hF.integrable hF.mem)).mpr (Lp.memLp _)

/-- An integrable `L²` spectrum has the same square mass as its inverse Fourier integral,
without a compact support assumption. -/
public theorem mass_inverse_of_integrable (hi : Integrable F) (hm : MemLp F 2) :
    mass volume (𝓕⁻ F) = mass volume F := by
  have he : mass volume (𝓕⁻ F) = mass volume (𝓕⁻ (hm.toLp F) : L²) := by
    refine integral_congr_ae ?_
    filter_upwards [inverse_ae hi hm] with x hx
    rw [hx]
  rw [he, mass_Lp, ← norm_toLp_sq hm]
  exact congrArg (fun t : ℝ ↦ t ^ 2) ((Lp.fourierTransformₗᵢ E ℂ).symm.norm_map _)

/-- The inverse Fourier integral preserves square mass for a compactly supported `L²`
spectrum. -/
public lemma Spectrum.mass_inverse (hF : Spectrum F) : mass volume (𝓕⁻ F) = mass volume F :=
  mass_inverse_of_integrable hF.integrable hF.mem

/-- If an `L²` input has Fourier transform zero a.e. outside a bounded measurable set,
there is a compact `L²` spectrum vanishing everywhere off the set whose inverse integral
represents the input almost everywhere. -/
public theorem exists_spectrum (f : L²) {Y : Set E} (hY : MeasurableSet Y)
    (hb : Bornology.IsBounded Y) (hf : (𝓕 f : L²) =ᵐ[volume.restrict Yᶜ] 0) :
    ∃ F : E → ℂ, Spectrum F ∧ Function.support F ⊆ Y ∧ 𝓕⁻ F =ᵐ[volume] f := by
  let F := Y.indicator (𝓕 f : L²)
  have hs : Function.support F ⊆ Y := Set.support_indicator_subset
  have hu : Spectrum F := ⟨HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
    (hs.trans subset_closure), (Lp.memLp _).indicator hY.nullMeasurableSet⟩
  refine ⟨F, hu, hs, (inverse_ae hu.integrable hu.mem).trans ?_⟩
  have hℱ : hu.mem.toLp F = 𝓕 f := by
    apply Lp.ext
    refine hu.mem.coeFn_toLp.trans ?_
    filter_upwards [(ae_restrict_iff' hY.compl).mp hf] with x hx
    by_cases hy : x ∈ Y
    · exact Set.indicator_of_mem hy _
    exact (Set.indicator_of_notMem hy _).trans (hx hy).symm
  rw [hℱ, fourierInv_fourier_eq]

end FractalUncertainty
