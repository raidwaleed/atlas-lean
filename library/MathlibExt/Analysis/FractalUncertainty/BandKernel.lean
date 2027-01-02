/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SpectralOperations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A positive averaging kernel of bounded frequency support

Square the inverse Fourier transform of a real even bump. The integral is computed by
Plancherel, while the compact support of the spectrum follows from convolution.
-/

open MeasureTheory FourierTransform Metric Set Filter
open scoped ComplexConjugate Convolution Topology Pointwise RealInnerProductSpace

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma conj_inverse_even (g : E → ℂ) (hg : ∀ z, conj (g (-z)) = g z) (x : E) :
    conj (𝓕⁻ g x) = 𝓕⁻ g x := by
  rw [Real.fourierInv_eq', ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul, map_mul, hg, inner_neg_left, ← Complex.exp_conj,
    map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

private lemma inverse_const_mul (a : ℂ) (u : E → ℂ) (x : E) :
    𝓕⁻ (fun z ↦ a * u z) x = a * 𝓕⁻ u x := by
  simp only [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul, mul_left_comm a]

/-- In any finite-dimensional real inner product space there is a nonnegative probability
density `P` equal to the inverse transform of a continuous compactly supported function. -/
public theorem exists_band_kernel (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ (P : E → ℝ) (A : E → ℂ), Integrable P ∧ (∀ x, 0 ≤ P x) ∧ (∫ x, P x) = 1 ∧
      Continuous A ∧ HasCompactSupport A ∧ ∀ x, 𝓕⁻ A x = (P x : ℂ) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let g := fun z ↦ (b z : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp b.continuous
  have hc : HasCompactSupport g := b.hasCompactSupport.comp_left (g := Complex.ofReal)
    Complex.ofReal_zero
  have hs : Spectrum g := ⟨hc, hg.memLp_of_hasCompactSupport hc⟩
  have h₀ : g 0 = 1 := by
    have h : (0 : E) ∈ closedBall (0 : E) b.rIn := mem_closedBall_self b.rIn_pos.le
    simp [g, b.one_of_mem_closedBall h]
  let m := mass volume g
  have hm : 0 < m := by
    have hi := (memLp_two_iff_integrable_sq_norm hs.mem.aestronglyMeasurable).mp hs.mem
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E)) (hg.norm.pow 2)
      hi (fun _ ↦ sq_nonneg _) (by simp [h₀])
  let P := fun x ↦ m⁻¹ * ‖𝓕⁻ g x‖ ^ 2
  let U := g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g
  have hU : Continuous U := hc.continuous_convolution_left _ hg hs.integrable.locallyIntegrable
  have hUc : HasCompactSupport U := hc.convolution _ hc
  have hi := (memLp_two_iff_integrable_sq_norm
    hs.inverse_mem.aestronglyMeasurable).mp hs.inverse_mem
  let A := fun z ↦ (m⁻¹ : ℝ) * U z
  refine ⟨P, A, hi.const_mul _, fun x ↦ mul_nonneg (by positivity) (sq_nonneg _), ?_,
    continuous_const.mul hU, hUc.mul_left (f := fun _ ↦ ((m⁻¹ : ℝ) : ℂ)), ?_⟩
  · unfold P
    rw [integral_const_mul, show (∫ x, ‖𝓕⁻ g x‖ ^ 2) = m from hs.mass_inverse,
      inv_mul_cancel₀ hm.ne']
  intro x
  have he : 𝓕⁻ U x = 𝓕⁻ g x * 𝓕⁻ g x := by
    simp only [Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_mul_convolution_eq hs.integrable hs.integrable _
  have hr := conj_inverse_even g (fun z ↦ by simp [g, b.neg]) x
  have hp : 𝓕⁻ g x * 𝓕⁻ g x = (‖𝓕⁻ g x‖ : ℂ) ^ 2 := by
    simpa only [hr] using Complex.conj_mul' (𝓕⁻ g x)
  unfold A P
  rw [inverse_const_mul, he, hp, Complex.ofReal_mul, Complex.ofReal_pow]

/-- For any integrable real function of integral one and `ε > 0`, the integral outside
some ball of positive radius about zero is at most `ε`. -/
public lemma small_tail {P : E → ℝ} (hi : Integrable P) (hm : (∫ x, P x) = 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ (∫ x in (ball (0 : E) R)ᶜ, P x) ≤ ε := by
  have h := tendsto_setIntegral_of_monotone (s := fun n : ℕ ↦ ball (0 : E) n)
    (fun _ ↦ measurableSet_ball) (fun i j hij ↦ ball_subset_ball (by exact_mod_cast hij))
    hi.integrableOn
  rw [iUnion_ball_nat, setIntegral_univ, hm] at h
  obtain ⟨n, hn, hn'⟩ := ((h.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n, by exact_mod_cast hn', ?_⟩
  have he := integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := (n : ℝ))) hi
  rw [hm] at he
  linarith

end FractalUncertainty
