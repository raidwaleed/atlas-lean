/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.RegularConditionalDistribution
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Conditional expectation through a conditional law

Let $\mathcal G$ be a sub-σ-algebra, $Q$ a $\mathcal G$-measurable random variable and $Z$ a random
variable whose conditional law given $\mathcal G$ is a kernel $\kappa$: for every
$\mathcal G$-measurable set $s$ and measurable set $B$,
$\mathbb P(s \cap \{Z \in B\}) = \int_s \kappa(\omega)(B)\,d\mathbb P(\omega)$. Then for every
measurable $f \ge 0$, almost surely, with conditional expectations in $[0, \infty]$,
$$
\mathbb E[f(Q, Z) \mid \mathcal G](\omega) = \int f(Q(\omega), z)\,\kappa(\omega)(dz).
$$

* `condLExp_comp_prod_ae_eq_lintegral`: the statement above.
* `condLExp_comp_prod_ae_eq_lintegral_of_indep`: the case of $Z$ independent of $\mathcal G$, with
  the constant kernel equal to the law of $Z$.
* `condLExp_comp_prod_ae_eq_lintegral_of_regularConditionalDistribution`: the case of a regular
  conditional distribution of $Z$ given $\mathcal G$, which exists when $Z$ takes values in a
  standard Borel space (`exists_regularConditionalDistribution_family_of_le`).

## Proof

The right side is $\mathcal G$-measurable, so it suffices to compare integrals over a
$\mathcal G$-measurable set $s$. On $s$, the law of $(Q, Z)$ and the mixture over $\omega$ of
$\delta_{Q(\omega)} \otimes \kappa(\omega)$ agree on measurable rectangles, by the hypothesis on
$\kappa$, hence everywhere (`ext_of_generate_finite`); integrating $f$ against both gives the two
sides.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓠 𝓩 : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓠] [MeasurableSpace 𝓩]
  {μ : Measure[mΩ] Ω} {Q : Ω → 𝓠} {Z : Ω → 𝓩}

/-- **Conditional expectation through a conditional law. Let $\mu$ be a finite measure, $m$ a
sub-σ-algebra, $Q$ an $m$-measurable random variable, $Z$ a measurable random variable and
$\kappa$ an s-finite kernel, measurable for $m$, with
$\mu(s \cap Z^{-1}(B)) = \int_s \kappa(\omega)(B)\,d\mu(\omega)$ for every $m$-measurable set
$s$ and every measurable set $B$. Then for every measurable function $f \ge 0$ on the pairs,
$\mu$-almost everywhere, the conditional expectation of $f(Q, Z)$ given $m$, in $[0, \infty]$,
equals $\int f(Q(\omega), z)\,\kappa(\omega)(dz)$.**

Source: derived here. -/
theorem condLExp_comp_prod_ae_eq_lintegral [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hQ : Measurable[m] Q) (hZ : Measurable[mΩ] Z) (κ : @Kernel Ω 𝓩 m _) [IsSFiniteKernel κ]
    (hκ : ∀ s, MeasurableSet[m] s → ∀ B, MeasurableSet B →
      μ (s ∩ Z ⁻¹' B) = ∫⁻ ω in s, κ ω B ∂μ)
    {f : 𝓠 × 𝓩 → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[fun ω ↦ f (Q ω, Z ω) | m] =ᵐ[μ] fun ω ↦ ∫⁻ z, f (Q ω, z) ∂(κ ω) := by
  -- the kernel `ω ↦ δ_{Q ω} ⊗ κ ω` on the pairs
  set η : @Kernel Ω (𝓠 × 𝓩) m _ :=
    Kernel.prod (Kernel.deterministic Q hQ : @Kernel Ω 𝓠 m _) κ with hη
  have hηm : Measurable[mΩ] fun ω ↦ η ω := η.measurable.mono hm le_rfl
  have hηapp : ∀ ω, η ω = (κ ω).map (Prod.mk (Q ω)) := fun ω ↦ by
    rw [hη, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  have hηint : ∀ ω, ∫⁻ x, f x ∂(η ω) = ∫⁻ z, f (Q ω, z) ∂(κ ω) := fun ω ↦ by
    rw [hηapp, lintegral_map hf measurable_prodMk_left]
  -- the right side is measurable for `m`
  have hY : Measurable[m] fun ω ↦ ∫⁻ z, f (Q ω, z) ∂(κ ω) := by
    have := @Measurable.lintegral_kernel Ω (𝓠 × 𝓩) m _ η f hf
    simpa [hηint] using this
  symm
  refine ae_eq_condLExp hm μ _ hY fun s hs ↦ ?_
  -- on `s`, the laws of `(Q, Z)` and of `δ_Q ⊗ κ` agree
  have hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      (μ.restrict s).map (fun ω ↦ (Q ω, Z ω)) (A ×ˢ B) = (μ.restrict s).bind η (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.map_apply ((hQ.mono hm le_rfl).prodMk hZ) (hA.prod hB),
      Measure.bind_apply (hA.prod hB) hηm.aemeasurable, Measure.restrict_apply
        ((hQ.mono hm le_rfl).prodMk hZ (hA.prod hB))]
    have hset : (fun ω ↦ (Q ω, Z ω)) ⁻¹' A ×ˢ B ∩ s = (s ∩ Q ⁻¹' A) ∩ Z ⁻¹' B := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      tauto
    rw [hset, hκ _ (hs.inter (hQ hA)) B hB]
    simp_rw [hη, Kernel.prod_apply_prod, Kernel.deterministic_apply' hQ _ hA]
    have hind : ∀ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Q ω) * κ ω B =
        (Q ⁻¹' A).indicator (fun ω ↦ κ ω B) ω := fun ω ↦ by
      by_cases h : Q ω ∈ A <;> simp [h]
    simp_rw [hind]
    rw [lintegral_indicator (hm _ (hQ hA)), Measure.restrict_restrict (hm _ (hQ hA)), inter_comm]
  have hmeas : (μ.restrict s).map (fun ω ↦ (Q ω, Z ω)) = (μ.restrict s).bind η := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect A B hA hB
    · rw [← univ_prod_univ]
      exact hrect _ _ MeasurableSet.univ MeasurableSet.univ
  calc ∫⁻ ω in s, ∫⁻ z, f (Q ω, z) ∂(κ ω) ∂μ = ∫⁻ ω in s, ∫⁻ x, f x ∂(η ω) ∂μ := by
        simp_rw [hηint]
    _ = ∫⁻ x, f x ∂((μ.restrict s).bind η) :=
        (Measure.lintegral_bind hηm.aemeasurable hf.aemeasurable).symm
    _ = ∫⁻ ω in s, f (Q ω, Z ω) ∂μ := by
        rw [← hmeas, lintegral_map hf ((hQ.mono hm le_rfl).prodMk hZ)]

/-- **Conditional expectation with an independent variable. Let $\mu$ be a probability measure,
$m$ a sub-σ-algebra, $Q$ an $m$-measurable random variable and $Z$ a measurable random variable
independent of $m$. Then for every measurable function $f \ge 0$ on the pairs, $\mu$-almost
everywhere, the conditional expectation of $f(Q, Z)$ given $m$, in $[0, \infty]$, equals
$\int f(Q(\omega), z)\,d\mu_Z(z)$, where $\mu_Z$ is the law of $Z$.**

Source: derived here. -/
theorem condLExp_comp_prod_ae_eq_lintegral_of_indep [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (hQ : Measurable[m] Q) (hZ : Measurable[mΩ] Z)
    (hind : Indep m (MeasurableSpace.comap Z inferInstance) μ) {f : 𝓠 × 𝓩 → ℝ≥0∞}
    (hf : Measurable f) :
    μ⁻[fun ω ↦ f (Q ω, Z ω) | m] =ᵐ[μ] fun ω ↦ ∫⁻ z, f (Q ω, z) ∂(μ.map Z) := by
  refine condLExp_comp_prod_ae_eq_lintegral hm hQ hZ
    (@Kernel.const Ω 𝓩 m _ (μ.map Z)) (fun s hs B hB ↦ ?_) hf
  rw [(Indep_iff _ _ μ).1 hind s (Z ⁻¹' B) hs ⟨B, hB, rfl⟩]
  simp only [Kernel.const_apply]
  rw [setLIntegral_const, Measure.map_apply hZ hB, mul_comm]

/-- **Conditional expectation through a regular conditional distribution. Let $\mu$ be a finite
measure, $m$ a sub-σ-algebra, $Q$ an $m$-measurable random variable and $\rho$ a regular
conditional distribution of a random variable $Z$ given $m$ under $\mu$. Then for every
measurable function $f \ge 0$ on the pairs, $\mu$-almost everywhere, the conditional expectation
of $f(Q, Z)$ given $m$, in $[0, \infty]$, equals $\int f(Q(\omega), z)\,\rho_\omega(dz)$.**

Source: derived here. -/
theorem condLExp_comp_prod_ae_eq_lintegral_of_regularConditionalDistribution [IsFiniteMeasure μ]
    {ρ : Ω → Measure 𝓩} (hρ : RegularConditionalDistribution ρ Z m μ) (hQ : Measurable[m] Q)
    {f : 𝓠 × 𝓩 → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[fun ω ↦ f (Q ω, Z ω) | m] =ᵐ[μ] fun ω ↦ ∫⁻ z, f (Q ω, z) ∂(ρ ω) := by
  have hm := hρ.conditioning_le
  -- the family `ρ` as a finite kernel measurable for `m`
  have hκm : Measurable[m] ρ :=
    Measure.measurable_of_measurable_coe (mβ := m) ρ fun _ hA ↦ hρ.measurable_eval hA
  have : @IsFiniteKernel Ω 𝓩 m _ (@Kernel.mk Ω 𝓩 m _ ρ hκm) :=
    ⟨⟨1, ENNReal.one_lt_top, fun ω ↦ hρ.mass_le_one ω⟩⟩
  refine condLExp_comp_prod_ae_eq_lintegral (μ := μ) hm hQ hρ.measurable_target
    (@Kernel.mk Ω 𝓩 m _ ρ hκm) (fun s hs B hB ↦ ?_) hf
  have hne : ∀ ω, ρ ω B ≠ ∞ :=
    fun ω ↦ ((measure_mono (Set.subset_univ B)).trans (hρ.mass_le_one ω)).trans_lt
      ENNReal.one_lt_top |>.ne
  have hpre : MeasurableSet (Z ⁻¹' B) := hρ.measurable_target hB
  -- the real integral of `ρ(B)` over `s` is the measure of `s ∩ Z⁻¹(B)`
  have hint : ∫ ω in s, (ρ ω B).toReal ∂μ = μ.real (s ∩ Z ⁻¹' B) := by
    rw [setIntegral_congr_ae (hm s hs) (hρ.ae_eq_condexp hB |>.mono fun ω h _ ↦ h),
      setIntegral_condExp hm ((integrable_const 1).indicator hpre) hs,
      integral_indicator hpre, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply hpre, Set.inter_comm]
  have hmeas : Measurable[m] fun ω ↦ ρ ω B := hρ.measurable_eval hB
  change μ (s ∩ Z ⁻¹' B) = ∫⁻ ω in s, ρ ω B ∂μ
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← hint,
    ofReal_integral_eq_lintegral_ofReal]
  · exact lintegral_congr fun ω ↦ ENNReal.ofReal_toReal (hne ω)
  · refine Integrable.of_bound (C := 1) (hmeas.mono hm le_rfl).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_) |>.restrict
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (((measure_mono (Set.subset_univ B)).trans (hρ.mass_le_one ω)).trans ENNReal.ofReal_one.ge)
  · exact Filter.Eventually.of_forall fun ω ↦ ENNReal.toReal_nonneg

end ProbabilityTheory
