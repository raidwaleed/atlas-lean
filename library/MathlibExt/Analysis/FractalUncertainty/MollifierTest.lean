/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SquareMean
public import MathlibExt.Analysis.FractalUncertainty.TestEnergy
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Testing twisted derivatives against a translated bump

In a local average the constant-coefficient part transfers to the bump exactly. The
potential term leaves a commutator controlled by its oscillation on the support.
-/

open MeasureTheory ContinuousLinearMap Filter Set Metric Complex
open scoped ComplexConjugate ContDiff Convolution

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (E × E)} [μ.IsAddHaarMeasure]
  {f : E × E → ℂ} {Φ : E × E → ℝ}

/-- Test against the complex-valued translate of the reflected real bump. -/
@[expose] public noncomputable def bumpTest (μ : Measure (E × E))
    (k : ContDiffBump (0 : E × E)) (x y : E × E) : ℂ := k.normed μ (x - y)

variable (k : ContDiffBump (0 : E × E))

/-- Each translated bump is a smooth compactly supported test. -/
public lemma isTest_bumpTest (x : E × E) : IsTest (bumpTest μ k x) := by
  have h : ContDiff ℝ ∞ (k.normed μ) := k.contDiff_normed
  exact ⟨ofRealCLM.contDiff.comp (h.comp (contDiff_const.sub contDiff_id)),
    (k.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left
      (g := Complex.ofReal) ofReal_zero⟩

/-- The pairing with the translated test is the local mean. -/
public lemma integral_bumpTest (x : E × E) (f : E × E → ℂ) :
    (∫ y, conj (bumpTest μ k x y) * f y ∂μ) = localMean μ k f x := by
  simp only [localMean_eq, bumpTest, conj_ofReal, real_smul]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma bumpTest_deriv (x y v : E × E) :
    fderiv ℝ (bumpTest μ k x) y v = -(fderiv ℝ (k.normed μ) (x - y) v : ℂ) := by
  have hd : HasFDerivAt (fun w ↦ x - w) (-(ContinuousLinearMap.id ℝ (E × E))) y :=
    ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
  have hk : ContDiff ℝ 1 (k.normed μ) := k.contDiff_normed
  have he := (ofRealCLM.hasFDerivAt.comp y
    ((hk.differentiable_one _).hasFDerivAt.comp y hd)).fderiv
  change fderiv ℝ (ofRealCLM ∘ (k.normed μ ∘ (x - ·))) y v = _
  rw [he]
  simp

private lemma localMean_deriv (hf : LocallyIntegrable f μ) (x v : E × E) :
    fderiv ℝ (localMean μ k f) x v = -∫ y, fderiv ℝ (bumpTest μ k x) y v * f y ∂μ := by
  have hk : ContDiff ℝ 1 (k.normed μ) := k.contDiff_normed
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  have hc := k.hasCompactSupport_normed (μ := μ)
  unfold localMean
  rw [← convolution_flip L, (hc.hasFDerivAt_convolution_right L.flip hf hk x).fderiv,
    convolution_precompR_apply L.flip hf (hc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero),
    convolution_def]
  simp only [L, flip_apply, lsmul_apply, real_smul, bumpTest_deriv, neg_mul, integral_neg,
    neg_neg]

private lemma partialMean (hf : LocallyIntegrable f μ) (x : E × E) (c : ℂ) (v : E) :
    partialPair c v (localMean μ k f) x = -∫ y, partialPair c v (bumpTest μ k x) y * f y ∂μ := by
  have ht := isTest_bumpTest (μ := μ) k x
  have hi (w : E × E) : Integrable (fun y ↦ fderiv ℝ (bumpTest μ k x) y w * f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const) (ht.2.fderiv_apply ℝ w)
  rw [partialPair, localMean_deriv k hf, localMean_deriv k hf]
  simp only [partialPair, add_mul, mul_assoc c]
  rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul]
  ring

/-- The zero-order coefficient in a twisted partial. -/
@[expose] public noncomputable def coefficient (Φ : E × E → ℝ) (b c : ℂ) (v : E) (x : E × E) : ℂ :=
  b * partialPair c v (fun w ↦ (Φ w : ℂ)) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The zero-order coefficient is smooth when the potential is smooth. -/
public lemma smooth_coefficient (hΦ : ContDiff ℝ ∞ Φ) (b c : ℂ) (v : E) :
    ContDiff ℝ ∞ (coefficient Φ b c v) :=
  contDiff_const.mul (smooth_partialPair (ofRealCLM.contDiff.comp hΦ) _ _)

/-- For a smooth potential and a locally integrable input, if the coefficient differs
from its center value by at most `ε` in the averaging ball, the twisted partial of the
local mean differs from testing with the negative formal adjoint by at most `ε` times
the local mean of the absolute value. -/
public theorem twisted_localMean_error (hΦ : ContDiff ℝ ∞ Φ) (hf : LocallyIntegrable f μ)
    (b c : ℂ) (v : E) (x : E × E) {ε : ℝ}
    (ho : ∀ y, dist x y < k.rOut → ‖coefficient Φ b c v x - coefficient Φ b c v y‖ ≤ ε) :
    ‖twisted Φ b c v (localMean μ k f) x +
      ∫ y, conj (twisted Φ (-(conj b)) (conj c) v (bumpTest μ k x) y) * f y ∂μ‖ ≤
        ε * localMean μ k (fun y ↦ ‖f y‖) x := by
  let g := bumpTest μ k x
  let a := coefficient Φ b c v
  have hg : IsTest g := isTest_bumpTest k x
  have ha : ContDiff ℝ ∞ a := smooth_coefficient hΦ b c v
  have hr : ContDiff ℝ ∞ (fun x ↦ (Φ x : ℂ)) := ofRealCLM.contDiff.comp hΦ
  have hc : (fun z ↦ conj (g z)) = g := by funext z; simp [g, bumpTest]
  have he (y) : conj (twisted Φ (-(conj b)) (conj c) v g y) * f y =
      partialPair c v g y * f y - (g y * a y) * f y := by
    have hp := partialPair_conj hg.1 (conj c) v y
    have hq := partialPair_conj hr (conj c) v y
    simp only [starRingEnd_self_apply, hc] at hp
    simp only [starRingEnd_self_apply, conj_ofReal] at hq
    simp only [twisted, map_add, map_mul, map_neg, starRingEnd_self_apply, ← hp, ← hq,
      show conj (g y) = g y from congrFun hc y, a, coefficient]
    ring
  have hi {u : E × E → ℂ} (hu : IsTest u) : Integrable (fun y ↦ u y * f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport hu.1.continuous hu.2
  have hp : IsTest (partialPair c v g) :=
    ⟨smooth_partialPair hg.1 c v, compact_partialPair hg.2 c v⟩
  change ‖twisted Φ b c v (localMean μ k f) x +
    ∫ y, conj (twisted Φ (-(conj b)) (conj c) v g y) * f y ∂μ‖ ≤ _
  have hmean : localMean μ k f x = ∫ y, g y * f y ∂μ := by
    rw [← integral_bumpTest]
    simp only [g, bumpTest, conj_ofReal]
  simp_rw [he]
  rw [integral_sub (hi hp) (hi (hg.mul ha)), twisted, partialMean k hf, hmean]
  change ‖-(∫ y, partialPair c v g y * f y ∂μ) + a x * (∫ y, g y * f y ∂μ) + _‖ ≤ _
  rw [neg_add_eq_sub, sub_add_sub_cancel, ← integral_const_mul,
    ← integral_sub ((hi hg).const_mul _) (hi (hg.mul ha)), localMean_eq, ← integral_const_mul]
  have hnorm : Integrable (fun y ↦ k.normed μ (x - y) • ‖f y‖) μ := by
    simpa only [norm_smul, Real.norm_of_nonneg (k.nonneg_normed _), smul_eq_mul] using
      (localMean_integrable k hf x).norm
  refine norm_integral_le_of_norm_le (hnorm.const_mul ε) (Eventually.of_forall fun y ↦ ?_)
  change ‖a x * (g y * f y) - g y * a y * f y‖ ≤ ε * (k.normed μ (x - y) * ‖f y‖)
  rw [show a x * (g y * f y) - g y * a y * f y = (a x - a y) * (g y * f y) by ring,
    norm_mul, norm_mul, show ‖g y‖ = k.normed μ (x - y) by
      change ‖(k.normed μ (x - y) : ℂ)‖ = _
      rw [norm_real, Real.norm_of_nonneg (k.nonneg_normed _)]]
  by_cases hy : k.normed μ (x - y) = 0
  · simp [hy]
  have hh : x - y ∈ Function.support (k.normed μ) := hy
  rw [k.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm] at hh
  exact mul_le_mul_of_nonneg_right (ho y hh) (mul_nonneg (k.nonneg_normed _) (norm_nonneg _))

end FractalUncertainty
