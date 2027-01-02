/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.MollifierTest
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting off a local average

Take the cutoff radius large enough to make its gradient small, then choose the averaging
radius small enough on that compact support. No global uniform continuity of the
coefficients is required.
-/

open MeasureTheory Set Metric Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Parameters for local regularization at tolerance `ε`: a compactly supported cutoff
of small derivative and a bump on whose translates the potential gradient varies by at
most `ε` whenever the center lies in the cutoff's support. -/
public structure Regularizer (Φ : E × E → ℝ) (ε : ℝ) where
  cut : E × E → ℝ
  smooth : ContDiff ℝ ∞ cut
  compact : HasCompactSupport cut
  range : ∀ x, cut x ∈ Icc (0 : ℝ) 1
  one : ∀ x, ‖x‖ ≤ ε⁻¹ → cut x = 1
  grad : ∀ x, ‖fderiv ℝ cut x‖ ≤ ε
  bump : ContDiffBump (0 : E × E)
  radius : bump.rOut ≤ ε
  ratio : bump.rOut ≤ 2 * bump.rIn
  osc : ∀ x, cut x ≠ 0 → ∀ y, dist x y < bump.rOut →
    ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ ε

namespace Regularizer

variable {Φ : E × E → ℝ} {ε : ℝ}

/-- Every smooth potential admits a regularizer at each positive tolerance. -/
public theorem exists_of_smooth (hΦ : ContDiff ℝ ∞ Φ) (hε : 0 < ε) :
    Nonempty (Regularizer Φ ε) := by
  let b : ContDiffBump (0 : E × E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨M, hM, hm⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv hb 1
  let R := (M + 1) / ε
  have hR : 0 < R := by unfold R; positivity
  let cut : E × E → ℝ := fun x ↦ b (R⁻¹ • x)
  have hc : HasCompactSupport cut := b.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hu := (isCompact_closedBall (0 : E × E) (r + 1)).uniformContinuousOn_of_continuous
    (hΦ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let t := min ε (min 1 δ)
  have ht : 0 < t := by unfold t; positivity
  let k : ContDiffBump (0 : E × E) := ⟨t / 2, t, half_pos ht, half_lt_self ht⟩
  refine ⟨cut, hb.comp (contDiff_id.const_smul R⁻¹), hc, fun _ ↦ ⟨b.nonneg, b.le_one⟩,
    ?_, ?_, k, min_le_left _ _, (show t ≤ 2 * (t / 2) by linarith), ?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hR]
    change ‖x‖ ≤ R * 1
    rw [mul_one]
    refine hx.trans ?_
    unfold R
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  · intro x
    unfold cut
    rw [← norm_iteratedFDeriv_one, iteratedFDeriv_comp_const_smul _ (hb.of_le (by simp)),
      pow_one, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
    refine (hm 1 le_rfl _).trans ?_
    rw [show R * ε = M + 1 from div_mul_cancel₀ _ hε.ne']
    linarith
  · intro x hx y hy
    have hxr := mem_closedBall_zero_iff.mp (hr (subset_tsupport cut hx))
    have hy1 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _) : t ≤ 1)
    have hyd := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _) : t ≤ δ)
    have hyr : ‖y‖ ≤ r + 1 := by
      rw [dist_eq_norm] at hy1
      linarith [norm_le_norm_add_norm_sub x y]
    have hdist := (hd x (mem_closedBall_zero_iff.mpr (by linarith)) y
      (mem_closedBall_zero_iff.mpr hyr) hyd).le
    rwa [dist_eq_norm] at hdist

variable (r : Regularizer Φ ε)

omit [FiniteDimensional ℝ E] in
private lemma bound_partial {u : E × E → ℝ} (hu : ContDiff ℝ ∞ u) {v : E} (hv : ‖v‖ = 1)
    {c : ℂ} (hc : ‖c‖ = 1) (x : E × E) :
    ‖partialPair c v (fun z ↦ (u z : ℂ)) x‖ ≤ 2 * ‖fderiv ℝ u x‖ := by
  rw [partialPair_real hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hc, one_mul, norm_real, norm_real]
  refine (add_le_add ((fderiv ℝ u x).le_opNorm _) ((fderiv ℝ u x).le_opNorm _)).trans ?_
  simp [Prod.norm_mk, hv, two_mul]

omit [FiniteDimensional ℝ E] in
private lemma oscillation (hΦ : ContDiff ℝ ∞ Φ) {v : E} (hv : ‖v‖ = 1)
    {b c : ℂ} (hb : ‖b‖ = 1 / 2) (hc : ‖c‖ = 1) (x : E × E) (hx : r.cut x ≠ 0)
    (y : E × E) (hy : dist x y < r.bump.rOut) :
    ‖coefficient Φ b c v x - coefficient Φ b c v y‖ ≤ ε := by
  let A := fderiv ℝ Φ x - fderiv ℝ Φ y
  have hA (z : E × E) (hz : ‖z‖ = 1) : ‖(A z : ℂ)‖ ≤ ε := by
    rw [norm_real]
    exact (A.le_opNorm _).trans (by rw [hz, mul_one]; exact r.osc x hx y hy)
  have he : coefficient Φ b c v x - coefficient Φ b c v y =
      b * ((A (v, 0) : ℂ) + c * (A (0, v) : ℂ)) := by
    simp only [coefficient, partialPair_real hΦ, A, sub_apply, ofReal_sub]
    ring
  rw [he, norm_mul, hb]
  have h₁ := hA (v, 0) (by simp [Prod.norm_mk, hv])
  have h₂ := hA (0, v) (by simp [Prod.norm_mk, hv])
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [norm_mul, hc, one_mul]
  linarith

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure (E × E)} [μ.IsAddHaarMeasure]
  {f : E × E → ℂ}

/-- Regularize by averaging and then multiplying by the compact cutoff. -/
@[expose] public noncomputable def apply (μ : Measure (E × E)) (f : E × E → ℂ) (x : E × E) : ℂ :=
  (r.cut x : ℂ) * localMean μ r.bump f x

/-- Regularization of a locally integrable function is a smooth test. -/
public lemma test (hf : LocallyIntegrable f μ) : IsTest (r.apply μ f) := by
  have hc : ContDiff ℝ ∞ (fun y ↦ (r.cut y : ℂ)) := ofRealCLM.contDiff.comp r.smooth
  have hs : HasCompactSupport (fun y ↦ (r.cut y : ℂ)) :=
    r.compact.comp_left (g := Complex.ofReal) ofReal_zero
  exact ⟨hc.mul (localMean_smooth _ hf), hs.mul_right (f' := localMean μ r.bump f)⟩

/-- For a smooth potential, a locally integrable input, a regularizer at `ε > 0`, and
a unit real direction, the error in regularizing either twisted partial is at most
`3 * ε` times the local average of the norm, provided the derivative coefficient has norm
one and the potential coefficient has norm one half. The second term is the cutoff times
the pairing with the negative adjoint applied to the translated bump. -/
public lemma error (hΦ : ContDiff ℝ ∞ Φ) (hε : 0 < ε) (hf : LocallyIntegrable f μ)
    {b c : ℂ} (hb : ‖b‖ = 1 / 2) (hc : ‖c‖ = 1) {v : E} (hv : ‖v‖ = 1) (x : E × E) :
    ‖twisted Φ b c v (r.apply μ f) x + (r.cut x : ℂ) *
      ∫ y, conj (twisted Φ (-(conj b)) (conj c) v (bumpTest μ r.bump x) y) * f y ∂μ‖ ≤
        3 * ε * localMean μ r.bump (fun y ↦ ‖f y‖) x := by
  let u := fun y ↦ (r.cut y : ℂ)
  let g := localMean μ r.bump f
  let B := localMean μ r.bump (fun y ↦ ‖f y‖) x
  let a := ∫ y, conj (twisted Φ (-(conj b)) (conj c) v (bumpTest μ r.bump x) y) * f y ∂μ
  have hu : ContDiff ℝ ∞ u := ofRealCLM.contDiff.comp r.smooth
  have hg : ContDiff ℝ ∞ g := localMean_smooth _ hf
  have hB : ‖g x‖ ≤ B := norm_localMean_le (μ := μ) r.bump f x
  have hB0 := (norm_nonneg _).trans hB
  have hprod : twisted Φ b c v (r.apply μ f) x + u x * a =
      partialPair c v u x * g x + u x * (twisted Φ b c v g x + a) := by
    change twisted Φ b c v (fun z ↦ u z * g z) x + _ = _
    rw [twisted, partialPair_mul hu hg, twisted]
    ring
  change ‖twisted Φ b c v (r.apply μ f) x + u x * a‖ ≤ 3 * ε * B
  rw [hprod]
  have h1 : ‖partialPair c v u x * g x‖ ≤ 2 * ε * B := by
    rw [norm_mul]
    have he := (bound_partial r.smooth hv hc x).trans
      (mul_le_mul_of_nonneg_left (r.grad x) (by norm_num : (0 : ℝ) ≤ 2))
    exact mul_le_mul he hB (norm_nonneg _) (by positivity)
  have h2 : ‖u x * (twisted Φ b c v g x + a)‖ ≤ ε * B := by
    by_cases hx : r.cut x = 0
    · simp only [u, hx, ofReal_zero, zero_mul, norm_zero]
      positivity
    have he := twisted_localMean_error r.bump hΦ hf b c v x (r.oscillation hΦ hv hb hc x hx)
    have hx' : ‖u x‖ ≤ 1 := by
      unfold u
      rw [norm_real, Real.norm_of_nonneg (r.range x).1]
      exact (r.range x).2
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans he
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Regularizer
end FractalUncertainty
