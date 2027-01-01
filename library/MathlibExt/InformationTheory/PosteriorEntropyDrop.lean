/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.KLDivBoundedDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Entropy drop of a finite parameter as a sum of divergences

For a joint law $\rho$ of an observation $Z$, in any measurable space, and a parameter $B$ with
finitely many values and measurable singletons, the entropy of $B$ minus the mean entropy of its
posterior law given $Z$ is the weighted sum of the Kullback–Leibler divergences $D$ of the
conditional laws of $Z$ from the law of $Z$:

$$H(\alpha) - \int H(\psi(z))\,d\nu(z) = \sum_{b:\alpha_b>0} \alpha_b D(\rho_b \| \nu),$$

where $\alpha$ is the law of $B$, $\nu$ the law of $Z$, $\rho_b$ the law of $Z$ given $B = b$ and
$\psi$ a posterior kernel, a Markov kernel with $\nu \otimes \psi$ the joint law. Every divergence
in the sum is finite. The entropy is in nats, the divergence is Mathlib's.

* `entropy_sub_integral_entropy_eq_sum_klDiv`: the identity.
* `klDiv_map_cond_ne_top`: finiteness of the divergences.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 3, Facts 5 and 6, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.KLDivBoundedDensity

namespace MathlibExt.InformationTheory.PosteriorEntropyDrop

variable {𝒵 ℬ : Type*} [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [Fintype ℬ]
  [MeasurableSingletonClass ℬ]

omit [Fintype ℬ] in
-- The mass of a point under a kernel is measurable in the argument.
private lemma measurable_real_singleton (κ : Kernel 𝒵 ℬ) (b : ℬ) :
    Measurable fun z => (κ z).real {b} :=
  (κ.measurable_coe (measurableSet_singleton b)).ennreal_toReal

omit [Fintype ℬ] in
-- Given the value `b` of the parameter, the law of the observation has density
-- `κ(z, {b}) / P(B = b)` with respect to the law of the observation.
private lemma map_cond_eq_withDensity (ρ : Measure (𝒵 × ℬ)) [IsFiniteMeasure ρ] (κ : Kernel 𝒵 ℬ)
    [IsFiniteKernel κ] (hρ : ρ.map Prod.fst ⊗ₘ κ = ρ) {b : ℬ} (hpos : 0 < ρ.real {p | p.2 = b}) :
    (ρ[|{p | p.2 = b}]).map Prod.fst =
      (ρ.map Prod.fst).withDensity fun z => ENNReal.ofReal (ρ.real {p | p.2 = b})⁻¹ * κ z {b} := by
  have hS : MeasurableSet {p : 𝒵 × ℬ | p.2 = b} := measurable_snd (measurableSet_singleton b)
  ext C hC
  rw [Measure.map_apply measurable_fst hC, cond_apply hS, withDensity_apply _ hC,
    lintegral_const_mul _ (κ.measurable_coe (measurableSet_singleton b)),
    ← Measure.compProd_apply_prod hC (measurableSet_singleton b), hρ,
    ENNReal.ofReal_inv_of_pos hpos, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 2
  ext p
  simp [and_comm]

omit [Fintype ℬ] in
/-- **For a probability measure $\rho$, the joint law of an observation and a parameter with
finitely many values and measurable singletons, and a value $b$ whose probability $\alpha_b$ under
$\rho$ is positive, the Kullback–Leibler divergence $D(\rho_b \,\|\, \nu)$ of the law $\rho_b$ of
the observation given $b$ from the law $\nu$ of the observation is finite.** Let $\rho$ be a
probability measure on $\mathcal Z \times \mathcal B$, the joint law of an observation and a
parameter with finitely many values and measurable singletons, $\nu$ its first marginal,
$\alpha_b = \rho(\mathcal Z \times \{b\})$ and $\rho_b$ the law of the observation given that the
parameter is $b$.

Since $\alpha_b \rho_b \le \nu$, finiteness under a domination applies.

Source: derived here. -/
theorem klDiv_map_cond_ne_top (ρ : Measure (𝒵 × ℬ)) [IsProbabilityMeasure ρ] {b : ℬ}
    (hpos : 0 < ρ.real {p | p.2 = b}) :
    klDiv ((ρ[|{p | p.2 = b}]).map Prod.fst) (ρ.map Prod.fst) ≠ ∞ := by
  have hS : MeasurableSet {p : 𝒵 × ℬ | p.2 = b} := measurable_snd (measurableSet_singleton b)
  have hS0 : ρ {p | p.2 = b} ≠ 0 := (ENNReal.toReal_pos_iff.1 hpos).1.ne'
  have := cond_isProbabilityMeasure (μ := ρ) hS0
  refine klDiv_ne_top_of_smul_le (c := (ρ.real {p | p.2 = b}).toNNReal)
    (Real.toNNReal_pos.2 hpos) (Measure.le_iff.2 fun C hC => ?_)
  have hc : ((ρ.real {p | p.2 = b}).toNNReal : ℝ≥0∞) = ρ {p | p.2 = b} := by
    rw [← ENNReal.ofReal.eq_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [smul_apply, Measure.map_apply measurable_fst hC, cond_apply hS,
    Measure.map_apply measurable_fst hC, ENNReal.smul_def, smul_eq_mul, ← mul_assoc, hc,
    ENNReal.mul_inv_cancel hS0 (measure_ne_top _ _), one_mul]
  exact measure_mono Set.inter_subset_right

/-- **For a probability measure $\rho$, the joint law of an observation and a parameter with
finitely many values and measurable singletons, and a Markov kernel $\psi$ from observations to
parameters with $\nu \otimes \psi = \rho$, where $\nu$ is the law of the observation,
$H(\alpha) - \int H(\psi(z)) \, d\nu(z) = \sum_{b : \alpha_b > 0} \alpha_b D(\rho_b \,\|\, \nu)$,
with $\alpha$ the law of the parameter, $\rho_b$ the law of the observation given $b$, $H$ the
entropy and $D$ the Kullback–Leibler divergence, in nats.** Let $\rho$ be a probability measure on
$\mathcal Z \times \mathcal B$, the joint law of an observation and a parameter with finitely many
values and measurable singletons, $\nu$ its first marginal,
$\alpha_b = \rho(\mathcal Z \times \{b\})$, $\rho_b$ the law of the observation given that the
parameter is $b$, and $\psi$ a Markov kernel from $\mathcal Z$ to $\mathcal B$ with
$\nu \otimes \psi = \rho$, a posterior law of the parameter given the observation.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 3, Facts 5 and 6, in substance. Derived
here: the statement for an observation in any measurable space, with a posterior kernel. -/
theorem entropy_sub_integral_entropy_eq_sum_klDiv (ρ : Measure (𝒵 × ℬ)) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝒵 ℬ) [IsMarkovKernel κ] (hρ : ρ.map Prod.fst ⊗ₘ κ = ρ) :
    ∑ b, negMulLog (ρ.real {p | p.2 = b}) -
        ∫ z, ∑ b, negMulLog ((κ z).real {b}) ∂(ρ.map Prod.fst) =
      ∑ b ∈ Finset.univ.filter (fun b => 0 < ρ.real {p | p.2 = b}),
        ρ.real {p | p.2 = b} *
          (klDiv ((ρ[|{p | p.2 = b}]).map Prod.fst) (ρ.map Prod.fst)).toReal := by
  set ν := ρ.map Prod.fst with hν
  have hS : ∀ b : ℬ, MeasurableSet {p : 𝒵 × ℬ | p.2 = b} := fun b =>
    measurable_snd (measurableSet_singleton b)
  set α : ℬ → ℝ := fun b => ρ.real {p | p.2 = b} with hα
  set f : ℬ → 𝒵 → ℝ := fun b z => (κ z).real {b} with hf
  have hfm : ∀ b, Measurable (f b) := fun b => measurable_real_singleton κ b
  have hf01 : ∀ b z, f b z ∈ Set.Icc (0 : ℝ) 1 := fun b z =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  -- the measure of a box
  have hbox : ∀ b (C : Set 𝒵), MeasurableSet C →
      ρ (C ×ˢ {b}) = ∫⁻ z in C, κ z {b} ∂ν := by
    intro b C hC
    rw [← hρ, Measure.compProd_apply_prod hC (measurableSet_singleton b)]
  -- the mean of the posterior probability of `b` is its prior probability
  have hmean : ∀ b, ∫ z, f b z ∂ν = α b := by
    intro b
    have h := hbox b Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, Set.univ_prod] at h
    simp only [hf, hα, measureReal_def]
    rw [integral_toReal (κ.measurable_coe (measurableSet_singleton b)).aemeasurable
      (Eventually.of_forall fun z => measure_lt_top _ _), ← h]
    rfl
  have hα0 : ∀ b, 0 ≤ α b := fun b => measureReal_nonneg
  have hρS : ∀ b, ρ {p | p.2 = b} = ENNReal.ofReal (α b) := fun b => by
    simp only [hα, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- bounded measurable functions are integrable under the probability measure `ν`
  have hbdd : ∀ g : 𝒵 → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → Integrable g ν := fun g hg hgb =>
    Integrable.of_bound (C := 1) hg.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgb z)
  have hnm : ∀ b, Measurable fun z => negMulLog (f b z) := fun b =>
    Real.continuous_negMulLog.measurable.comp (hfm b)
  have hnb : ∀ b z, |negMulLog (f b z)| ≤ 1 := fun b z => by
    rw [abs_of_nonneg (Real.negMulLog_nonneg (hf01 b z).1 (hf01 b z).2)]
    linarith [Real.negMulLog_le_one_sub_self (hf01 b z).1, (hf01 b z).1]
  have hfint : ∀ b, Integrable (f b) ν := fun b => hbdd _ (hfm b) fun z => by
    rw [abs_of_nonneg (hf01 b z).1]; exact (hf01 b z).2
  -- the term of one value of the parameter
  have hterm : ∀ b, negMulLog (α b) - ∫ z, negMulLog (f b z) ∂ν =
      if 0 < α b then α b * (klDiv ((ρ[|{p | p.2 = b}]).map Prod.fst) ν).toReal else 0 := by
    intro b
    split_ifs with hpos
    · have hwd := map_cond_eq_withDensity ρ κ hρ hpos
      have hac : (ρ[|{p | p.2 = b}]).map Prod.fst ≪ ν := hwd ▸ withDensity_absolutelyContinuous _ _
      have hrn : ∀ᵐ z ∂ν, (((ρ[|{p | p.2 = b}]).map Prod.fst).rnDeriv ν z).toReal =
          (α b)⁻¹ * f b z := by
        rw [hwd]
        filter_upwards [Measure.rnDeriv_withDensity ν
          ((κ.measurable_coe (measurableSet_singleton b)).const_mul _)] with z hz
        rw [hz, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (hα0 b))]
        rfl
      have hint : ∫ z, klFun (((ρ[|{p | p.2 = b}]).map Prod.fst).rnDeriv ν z).toReal ∂ν =
          ∫ z, klFun ((α b)⁻¹ * f b z) ∂ν :=
        integral_congr_ae (hrn.mono fun z hz => by simp only [hz])
      rw [toReal_klDiv_eq_integral_klFun hac, hint, ← integral_const_mul]
      have hpt : ∀ z, α b * klFun ((α b)⁻¹ * f b z) =
          α b - f b z - f b z * log (α b) - negMulLog (f b z) := by
        intro z
        rw [klFun_apply, Real.negMulLog]
        rcases eq_or_lt_of_le (hf01 b z).1 with h | h
        · rw [← h]
          simp
        · rw [Real.log_mul (inv_ne_zero hpos.ne') h.ne', Real.log_inv]
          field_simp
          ring
      simp_rw [hpt]
      have i1 : Integrable (fun z => α b - f b z) ν := (integrable_const _).sub (hfint b)
      have i2 : Integrable (fun z => f b z * log (α b)) ν := (hfint b).mul_const _
      have i3 : Integrable (fun z => negMulLog (f b z)) ν := hbdd _ (hnm b) (hnb b)
      have i12 : Integrable (fun z => α b - f b z - f b z * log (α b)) ν := i1.sub i2
      have i0 : Integrable (fun _ : 𝒵 => α b) ν := integrable_const _
      rw [integral_sub i12 i3, integral_sub i1 i2, integral_sub i0 (hfint b), integral_const,
        integral_mul_const, hmean, probReal_univ, one_smul, Real.negMulLog]
      ring
    · have hzero : α b = 0 := le_antisymm (not_lt.1 hpos) (hα0 b)
      have hfz : f b =ᵐ[ν] 0 := by
        have h := hmean b
        rw [hzero] at h
        exact (integral_eq_zero_iff_of_nonneg (fun z => (hf01 b z).1) (hfint b)).1 h
      rw [hzero, Real.negMulLog_zero, integral_congr_ae (g := fun _ => (0 : ℝ))
        (hfz.mono fun z hz => by simp [show f b z = 0 from hz]), integral_zero, sub_zero]
  rw [integral_finsetSum _ fun b _ => hbdd _ (hnm b) (hnb b), ← Finset.sum_sub_distrib,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => hterm b


end MathlibExt.InformationTheory.PosteriorEntropyDrop
