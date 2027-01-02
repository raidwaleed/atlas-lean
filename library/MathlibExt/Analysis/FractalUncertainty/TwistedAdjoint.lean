/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.TwistedPartials
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# The formal adjoint on compactly supported smooth functions

After conjugation by the half-density the integration by parts takes place in ordinary
Lebesgue measure. The two terms involving the potential cancel in the product rule.
-/

open MeasureTheory Complex
open scoped ContDiff ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E × E → ℂ} {Φ : E × E → ℝ}

/-- Smooth compactly supported complex-valued functions on pairs of real vectors. -/
public abbrev IsTest (f : E × E → ℂ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Applying the forward operator for a smooth potential preserves test functions. -/
public lemma IsTest.fwd (hf : IsTest f) (hΦ : ContDiff ℝ ∞ Φ) (v : E) :
    IsTest (forward Φ v f) := ⟨smooth_twisted hΦ hf.1 _ _ v, compact_twisted hf.2 _ _ _ v⟩

/-- Applying the backward operator for a smooth potential preserves test functions. -/
public lemma IsTest.bwd (hf : IsTest f) (hΦ : ContDiff ℝ ∞ Φ) (v : E) :
    IsTest (backward Φ v f) := ⟨smooth_twisted hΦ hf.1 _ _ v, compact_twisted hf.2 _ _ _ v⟩

/-- A test function multiplied by a smooth function is a test function. -/
public lemma IsTest.mul (hf : IsTest f) (hg : ContDiff ℝ ∞ g) :
    IsTest (fun x ↦ f x * g x) := ⟨hf.1.mul hg, hf.2.mul_right (f' := g)⟩

/-- Complex conjugation preserves test functions. -/
public lemma IsTest.conjugate (hf : IsTest f) : IsTest (fun x ↦ conj (f x)) :=
  ⟨conjCLE.contDiff.comp hf.1, hf.2.comp_left (g := conj) (map_zero _)⟩

/-- The sum of two test functions is a test function. -/
public lemma IsTest.add (hf : IsTest f) (hg : IsTest g) :
    IsTest (fun x ↦ f x + g x) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- The difference of two test functions is a test function. -/
public lemma IsTest.sub (hf : IsTest f) (hg : IsTest g) :
    IsTest (fun x ↦ f x - g x) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- A finite sum of test functions is a test function. -/
public lemma IsTest.sum {ι : Type} {u : Finset ι} {F : ι → E × E → ℂ}
    (h : ∀ i ∈ u, IsTest (F i)) : IsTest (fun z ↦ ∑ i ∈ u, F i z) := by
  refine ⟨ContDiff.sum (fun i hi ↦ (h i hi).1), ?_⟩
  simpa only [← Finset.sum_apply] using HasCompactSupport.finset_sum (f := F)
    (fun i hi ↦ (h i hi).2)

private lemma partial_product (hΦ : ContDiff ℝ ∞ Φ) (hf : IsTest f) (hg : IsTest g)
    (v : E) (z : E × E) : partialPair I v (fun x ↦ conj (f x) * g x) z =
      conj (f z) * forward Φ v g z + conj (backward Φ v f z) * g z := by
  have hr : ContDiff ℝ ∞ (fun x ↦ (Φ x : ℂ)) := ofRealCLM.contDiff.comp hΦ
  have h₁ := partialPair_conj hf.1 (-I) v z
  have h₂ := partialPair_conj hr (-I) v z
  simp only [map_neg, conj_I, neg_neg, conj_ofReal] at h₁ h₂
  rw [partialPair_mul hf.conjugate.1 hg.1, h₁]
  simp only [forward, backward, twisted, map_add, map_mul, map_div₀, map_neg, map_one,
    map_ofNat, ← h₂]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (E × E)} [μ.IsAddHaarMeasure]

/-- A smooth compactly supported function is integrable for any additive Haar measure. -/
public lemma IsTest.integrable (hf : IsTest f) : Integrable f μ :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

/-- The derivative of a test function in a fixed real direction is integrable. -/
public lemma IsTest.deriv_integrable (hf : IsTest f) (w : E × E) :
    Integrable (fun x ↦ fderiv ℝ f x w) μ :=
  ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hf.2.fderiv_apply ℝ w)

private lemma integral_derivative_zero (hf : IsTest f) (w : E × E) :
    (∫ z, fderiv ℝ f z w ∂μ) = 0 := by
  have hi : Integrable (fun z ↦ fderiv ℝ (fun _ : E × E ↦ (1 : ℂ)) z w * f z) μ := by
    simp
  have hj : Integrable (fun z ↦ 1 * fderiv ℝ f z w) μ := by
    simpa only [one_mul] using hf.deriv_integrable (μ := μ) w
  have hk : Integrable (fun z ↦ 1 * f z) μ := by simpa using hf.integrable (μ := μ)
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hk
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hf.1.differentiable (by simp) x)

/-- The constant-coefficient partial of a test function integrates to zero. -/
public lemma IsTest.integral_partialPair (hf : IsTest f) (c : ℂ) (v : E) :
    (∫ z, partialPair c v f z ∂μ) = 0 := by
  unfold partialPair
  rw [integral_add (hf.deriv_integrable _) ((hf.deriv_integrable _).const_mul _),
    integral_const_mul, integral_derivative_zero hf, integral_derivative_zero hf, mul_zero,
    add_zero]

/-- For smooth compactly supported functions and a smooth real potential, `backward`
is the negative adjoint of `forward` for an additive Haar measure. -/
public theorem integral_forward (hΦ : ContDiff ℝ ∞ Φ) (hf : IsTest f) (hg : IsTest g) (v : E) :
    (∫ z, conj (f z) * forward Φ v g z ∂μ) = -∫ z, conj (backward Φ v f z) * g z ∂μ := by
  have hi := (hf.conjugate.mul hg.1).integral_partialPair (μ := μ) I v
  simp_rw [partial_product hΦ hf hg] at hi
  rw [integral_add (hf.conjugate.mul (hg.fwd hΦ v).1).integrable
    ((hf.bwd hΦ v).conjugate.mul hg.1).integrable] at hi
  exact eq_neg_of_add_eq_zero_left hi

/-- For a smooth potential and compactly supported smooth inputs, `forward` is the
negative adjoint of `backward` for any additive Haar measure. -/
public theorem integral_backward (hΦ : ContDiff ℝ ∞ Φ) (hf : IsTest f) (hg : IsTest g) (v : E) :
    (∫ z, conj (f z) * backward Φ v g z ∂μ) = -∫ z, conj (forward Φ v f z) * g z ∂μ := by
  have h := congrArg (conj : ℂ → ℂ) (integral_forward (μ := μ) hΦ hg hf v)
  rw [map_neg, ← integral_conj, ← integral_conj] at h
  simp only [map_mul, starRingEnd_self_apply, mul_comm] at h ⊢
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

end FractalUncertainty
