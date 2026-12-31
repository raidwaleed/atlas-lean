/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ConditionalExpectation.ConditionalLaw

/-!
# Tests for the conditional expectation through a conditional law

* Given the trivial σ-algebra, every variable is independent, so the conditional expectation of
  $f(c, Z)$ is the integral of $f(c, \cdot)$ against the law of $Z$. The example assumes a
  probability measure and a measurable $Z$.
* A variable $Z$ measurable for $m$ has the Dirac masses $\delta_{Z(\omega)}$ as conditional law,
  so the conditional expectation of $f(Q, Z)$ is $f(Q, Z)$ itself. The example assumes a finite
  measure, a sub-σ-algebra $m$, and $Q$ and $Z$ measurable for $m$.
* For $Z$ with values in a nonempty standard Borel space, some family $\rho$ gives the
  conditional expectation of $f(Q, Z)$ as $\int f(Q, z)\,\rho_\omega(dz)$. The example assumes a
  finite measure, a sub-σ-algebra $m$, $Q$ measurable for $m$ and $Z$ measurable.
-/

namespace MathlibExtTest.Probability.ConditionalExpectation.ConditionalLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Given the trivial σ-algebra, the conditional expectation of $f(c, Z)$ is
$\int f(c, z)\,d\mu_Z(z)$. -/
example {Ω 𝓠 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓠] [MeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → 𝓩} (hZ : Measurable Z) (c : 𝓠)
    {f : 𝓠 × 𝓩 → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[fun ω ↦ f (c, Z ω) | ⊥] =ᵐ[μ] fun _ ↦ ∫⁻ z, f (c, z) ∂(μ.map Z) :=
  condLExp_comp_prod_ae_eq_lintegral_of_indep (Q := fun _ ↦ c) bot_le measurable_const hZ
    (indep_bot_left _) hf

/-- A variable measurable for $m$ has its Dirac masses as conditional law, so the conditional
expectation of $f(Q, Z)$ given $m$ is $f(Q, Z)$. -/
example {Ω 𝓠 𝓩 : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓠] [MeasurableSpace 𝓩]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Q : Ω → 𝓠} (hQ : Measurable[m] Q)
    {Z : Ω → 𝓩} (hZ : Measurable[m] Z) {f : 𝓠 × 𝓩 → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[fun ω ↦ f (Q ω, Z ω) | m] =ᵐ[μ] fun ω ↦ f (Q ω, Z ω) := by
  have h := condLExp_comp_prod_ae_eq_lintegral (μ := μ) hm hQ (hZ.mono hm le_rfl)
    (@Kernel.deterministic Ω 𝓩 m _ Z hZ) (fun s hs B hB ↦ ?_) hf
  · filter_upwards [h] with ω hω
    rw [hω, Kernel.deterministic_apply]
    exact lintegral_dirac' _ (hf.comp measurable_prodMk_left)
  · simp_rw [Kernel.deterministic_apply' hZ _ hB]
    have hind : ∀ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Z ω) = (Z ⁻¹' B).indicator 1 ω :=
      fun ω ↦ by by_cases h : Z ω ∈ B <;> simp [h]
    simp_rw [hind]
    rw [lintegral_indicator_one (hm _ (hZ hB)), Measure.restrict_apply (hm _ (hZ hB)),
      Set.inter_comm]

/-- For $Z$ with values in a nonempty standard Borel space, a regular conditional distribution
gives the conditional expectation of $f(Q, Z)$. -/
example {Ω 𝓠 𝓩 : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓠] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {Q : Ω → 𝓠} (hQ : Measurable[m] Q) {Z : Ω → 𝓩} (hZ : Measurable[mΩ] Z)
    {f : 𝓠 × 𝓩 → ℝ≥0∞} (hf : Measurable f) :
    ∃ ρ : Ω → Measure 𝓩,
      μ⁻[fun ω ↦ f (Q ω, Z ω) | m] =ᵐ[μ] fun ω ↦ ∫⁻ z, f (Q ω, z) ∂(ρ ω) := by
  obtain ⟨ρ, hρ⟩ := exists_regularConditionalDistribution_family_of_le (μ := μ) hm hZ
  exact ⟨ρ, condLExp_comp_prod_ae_eq_lintegral_of_regularConditionalDistribution hρ hQ hf⟩

end MathlibExtTest.Probability.ConditionalExpectation.ConditionalLaw
