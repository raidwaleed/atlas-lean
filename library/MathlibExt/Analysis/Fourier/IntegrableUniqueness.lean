/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.AngularWaveMultipliers
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Uniqueness of the angular Fourier transform on integrable functions -/

public section

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace AngularFourier

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Two integrable complex functions on Euclidean space with equal angular Fourier
transforms at every frequency agree almost everywhere for Lebesgue measure. -/
theorem ae_eq_of_fourier_eq {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ ξ, fourier f ξ = fourier g ξ) : f =ᵐ[volume] g := by
  have hcyclic : 𝓕 f = 𝓕 g := by
    funext ξ
    have hπ : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simpa only [fourier, inv_smul_smul₀ hπ] using h ((2 * Real.pi) • ξ)
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro p hp hs
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ p) := hs.comp_left rfl
  let q := hcomp.toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ p) by fun_prop)
  have pair (a : E → ℂ) (ha : Integrable a) :
      (∫ x, p x • a x) = ∫ ξ, (𝓕⁻ q) ξ • 𝓕 a ξ := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := (volume : Measure E)) (L := innerₗ E) Real.continuous_fourierChar
      continuous_inner (𝓕⁻ q).integrable ha
    rw [flip_innerₗ] at hswap
    change (∫ x, (𝓕 (𝓕⁻ q)) x • a x) = ∫ ξ, (𝓕⁻ q) ξ • 𝓕 a ξ at hswap
    rw [FourierTransform.fourier_fourierInv_eq] at hswap
    rw [← hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => Complex.real_smul)
  rw [pair f hf, pair g hg, hcyclic]

/-- In dimension `n ≥ 1`, an integrable complex function whose angular Fourier transform
vanishes at every frequency is zero almost everywhere. Two integrable functions with the
same transform agree almost everywhere. The phase is `exp (-i x ⋅ ξ)`, with no factor of
`2π`. The dimension bound is unnecessary because the comparison also holds in dimension zero. -/
theorem zero_transform_and_ae (_hn : 1 ≤ n) {f : E → ℂ} (hf : Integrable f) :
    ((∀ ξ, fourier f ξ = 0) → f =ᵐ[volume] 0) ∧
      ∀ g : E → ℂ, Integrable g → (∀ ξ, fourier f ξ = fourier g ξ) → f =ᵐ[volume] g := by
  refine ⟨fun h => ae_eq_of_fourier_eq hf (integrable_zero _ _ _) ?_,
    fun _ hg => ae_eq_of_fourier_eq hf hg⟩
  intro ξ
  rw [h]
  simp [fourier_eq_integral]

end AngularFourier
