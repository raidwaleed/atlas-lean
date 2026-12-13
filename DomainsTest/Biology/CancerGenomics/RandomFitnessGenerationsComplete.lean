/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RandomFitnessGenerationsComplete

/-!
# Tests for first-generation limit theorems under bounded random fitness increments

Focused positive tests exercising `firstGeneration_laplace_limit` and
`firstGeneration_poisson_limit` at the nonzero parameter choice $V_0 = 1$, $a_0 = 2$, $d_0 = 1$,
$u_1 = 1$, $b = 1$, $g \equiv 1$ ($\lambda_0 = 1$, $\alpha = 1/2$), together with a negative
boundary test showing that when $g \equiv 0$ (violating only $g(b) > 0$), the power-law lower
tail bound of `firstGeneration_laplace_limit` genuinely fails.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open MathlibExt.Probability.StableDistribution
open WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

namespace DomainsTest.Biology.CancerGenomics.RandomFitnessGenerationsComplete

/-- Positive test for `firstGeneration_laplace_limit` at $V_0 = 1$, $a_0 = 2$, $d_0 = 1$,
$u_1 = 1$, $b = 1$, $g \equiv 1$ ($\lambda_0 = 1$, $\alpha = 1/2$). -/
example :
    (∀ θ : ℝ, 0 ≤ θ → Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * firstScale 2 1 1 t * n))
        ∂(firstGenerationLaw 1 2 1 1 1 (fun _ => 1) t)) atTop
      (𝓝 (exp (-(1 * 1 * θ ^ (((2 : ℝ) - 1) / (2 - 1 + 1)) * firstConst 1 2 (2 - 1) 1))))) ∧
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V =
        exp (-(1 * 1 * θ ^ (((2 : ℝ) - 1) / (2 - 1 + 1)) * firstConst 1 2 (2 - 1) 1))) ∧
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale 2 1 1 t * n)
        ∂(firstGenerationLaw 1 2 1 1 1 (fun _ => 1) t)) atTop (𝓝 (∫ v, φ v ∂V))) ∧
      MathlibExt.Probability.StableDistribution.IsStable V (((2 : ℝ) - 1) / (2 - 1 + 1)) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ v in atTop,
        C₁ * v ^ (-(((2 : ℝ) - 1) / (2 - 1 + 1))) ≤ V.real (Ioi v) ∧
          V.real (Ioi v) ≤ C₂ * v ^ (-(((2 : ℝ) - 1) / (2 - 1 + 1))) :=
  firstGeneration_laplace_limit (V₀ := 1) (a₀ := 2) (d₀ := 1) (u₁ := 1) (b := 1) (G := 1)
    (g := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    measurable_const (fun _ _ => ⟨by norm_num, by norm_num⟩) continuousWithinAt_const (by norm_num)

/-- Positive test for `firstGeneration_poisson_limit` at $V_0 = 1$, $a_0 = 2$, $d_0 = 1$,
$u_1 = 1$, $b = 1$, $g \equiv 1$ ($\lambda_0 = 1$, $\alpha = 1/2$). -/
example :
    (∀ z : ℝ, 0 < z → Tendsto (fun t : ℝ =>
        firstClusterIntensity 1 2 1 1 1 (fun _ => 1) t {n : ℕ | z < firstScale 2 1 1 t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst 1 2 (2 - 1) 1 * 1 * 1 *
        z ^ (-(((2 : ℝ) - 1) / (2 - 1 + 1))))))) ∧
    ∀ V : Measure ℝ, IsProbabilityMeasure V →
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale 2 1 1 t * n)
        ∂(firstGenerationLaw 1 2 1 1 1 (fun _ => 1) t)) atTop (𝓝 (∫ v, φ v ∂V))) →
      ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-∫ z, (1 - exp (-(θ * z)))
        ∂(poissonMeanMeasure (poissonConst 1 2 (2 - 1) 1 * 1 * 1) (((2 : ℝ) - 1) / (2 - 1 + 1)))) :=
  firstGeneration_poisson_limit (V₀ := 1) (a₀ := 2) (d₀ := 1) (u₁ := 1) (b := 1) (G := 1)
    (g := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    measurable_const (fun _ _ => ⟨by norm_num, by norm_num⟩) continuousWithinAt_const (by norm_num)

/-- Negative boundary test: when $g \equiv 0$, all hypotheses of `firstGeneration_laplace_limit`
except $g(b) > 0$ hold, yet the conclusion fails because the limiting law is $\delta_0$ and
satisfies no positive power-law lower tail bound $C_1 v^{-1/2} \le P(V > v)$. -/
example :
    ¬ ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V =
        exp (-(1 * 1 * θ ^ (((2 : ℝ) - 1) / (2 - 1 + 1)) * firstConst 0 2 (2 - 1) 1))) ∧
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ v in atTop,
        C₁ * v ^ (-(((2 : ℝ) - 1) / (2 - 1 + 1))) ≤ V.real (Ioi v) := by
  rintro ⟨V, hVprob, hV0, hVlap, C₁, hC₁, htail⟩
  -- With g(b) = 0, firstConst 0 2 1 1 = 0, so ∫ exp(-v) ∂V = 1, forcing V (Ioi v) = 0 for v > 0
  have hL1 : ∫ v, exp (-(1 * v)) ∂V = 1 := by
    have h := hVlap 1 zero_le_one
    simp only [firstConst, zero_div, zero_mul, mul_zero, neg_zero, exp_zero] at h
    exact h
  have hzero : ∀ v : ℝ, 0 < v → V.real (Ioi v) = 0 := by
    intro v hv
    have hae : ∀ᵐ x ∂V, 0 ≤ x := by
      rw [ae_iff]; convert hV0 using 2; ext x; simp [not_le]
    have hint : Integrable (fun x => exp (-(1 * x))) V := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (by linarith)
    have hsub0 : ∫ x, (1 - exp (-(1 * x))) ∂V = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul, hL1, sub_self]
    have hle : (1 - exp (-v)) * V.real (Ioi v) ≤ ∫ x, (1 - exp (-(1 * x))) ∂V := by
      have h1 : (1 - exp (-v)) * V.real (Ioi v) =
          ∫ x, (Ioi v).indicator (fun _ => 1 - exp (-v)) x ∂V := by
        rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
      rw [h1]
      refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi)
        ((integrable_const (1 : ℝ)).sub hint) ?_
      filter_upwards [hae] with x hx
      by_cases hxv : v < x
      · rw [indicator_of_mem hxv]
        have : exp (-(1 * x)) ≤ exp (-v) := exp_le_exp.2 (by linarith)
        linarith
      · rw [indicator_of_notMem hxv]
        have : exp (-(1 * x)) ≤ 1 := exp_le_one_iff.2 (by linarith)
        linarith
    have hpos : 0 < 1 - exp (-v) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
    have hle0 : (1 - exp (-v)) * V.real (Ioi v) ≤ 0 := hle.trans hsub0.le
    have hnonpos : V.real (Ioi v) ≤ 0 := nonpos_of_mul_nonpos_right hle0 hpos
    exact le_antisymm hnonpos measureReal_nonneg
  obtain ⟨v, hv1, hv0⟩ := (htail.and (eventually_gt_atTop (0 : ℝ))).exists
  rw [hzero v hv0] at hv1
  have hpos : 0 < C₁ * v ^ (-(((2 : ℝ) - 1) / (2 - 1 + 1))) :=
    mul_pos hC₁ (Real.rpow_pos_of_pos hv0 _)
  linarith

end DomainsTest.Biology.CancerGenomics.RandomFitnessGenerationsComplete
