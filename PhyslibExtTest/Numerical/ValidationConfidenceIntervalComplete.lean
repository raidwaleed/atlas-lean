/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Numerical.ValidationConfidenceIntervalComplete
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for asymptotic coverage of the validation confidence interval

* Positive nonzero test: non-Gaussian i.i.d. two-point measurements taking values `1` and `3`
  with equal probability (`μ = 2`, `Var = 1`), `model = 5`, `α = 1 / 10`, verifying asymptotic
  coverage `9 / 10`.
* Negative boundary test: dropping only `0 < variance (X 0) P` (constant measurements `X i = 1`,
  `model = 5`, `α = 1 / 2`) makes the coverage probability identically `1` for all `n ≥ 1`, so
  the limit is `1 ≠ 1 - α`.
-/

namespace PhyslibExtTest.Numerical.ValidationConfidenceIntervalComplete

open Filter MeasureTheory ProbabilityTheory PhyslibExt.ValidationConfidenceInterval
open scoped Topology ENNReal

/-! ### Positive nonzero test: non-Gaussian two-point i.i.d. measurements -/

private noncomputable def twoPointLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private lemma isProbabilityMeasure_twoPointLaw : IsProbabilityMeasure twoPointLaw := by
  refine ⟨?_⟩
  simp only [twoPointLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [ENNReal.add_halves]

private lemma integral_twoPointLaw {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂twoPointLaw = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f 3 := by
  have hi1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi3 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (3 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoPointLaw, integral_add_measure hi1 hi3, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
  simp

/-- Non-Gaussian i.i.d. measurements taking values `1` and `3` equally often (`μ = 2`, `Var = 1`),
`model = 5`, `α = 1 / 10`: the validation interval coverage probability tends to `9 / 10`. -/
example :
    haveI : IsProbabilityMeasure twoPointLaw := isProbabilityMeasure_twoPointLaw
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => twoPointLaw)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
    Tendsto (fun n : ℕ => P.real {ω | (5 : ℝ) - (∫ z, X 0 z ∂P) ∈
      validationInterval 5 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 10 : ℝ) / 2))})
      atTop (𝓝 (9 / 10 : ℝ)) := by
  have : IsProbabilityMeasure twoPointLaw := isProbabilityMeasure_twoPointLaw
  dsimp only
  set P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => twoPointLaw) with hP_def
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i with hX_def
  have hIndep : iIndepFun X P := iIndepFun_infinitePi (fun _ => measurable_id)
  have hmap : ∀ i : ℕ, P.map (X i) = twoPointLaw := fun i =>
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => twoPointLaw) (i := i)
  have hIdent : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i =>
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [hmap i, hmap 0] }
  have hIdent0 : IdentDistrib (X 0) id P twoPointLaw :=
    { aemeasurable_fst := (measurable_pi_apply 0).aemeasurable
      aemeasurable_snd := measurable_id.aemeasurable
      map_eq := by rw [hmap 0, Measure.map_id] }
  have hSq_id : MemLp (id : ℝ → ℝ) 2 twoPointLaw := by
    have hae : ∀ᵐ x ∂twoPointLaw, ‖(id : ℝ → ℝ) x‖ ≤ 3 := by
      rw [ae_iff, twoPointLaw]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        id_eq, Real.norm_eq_abs, not_le]
      have hmeas : MeasurableSet {a : ℝ | 3 < |a|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have h1 : Measure.dirac (1 : ℝ) {a : ℝ | 3 < |a|} = 0 := by
        rw [Measure.dirac_apply' _ hmeas]
        norm_num
      have h3 : Measure.dirac (3 : ℝ) {a : ℝ | 3 < |a|} = 0 := by
        rw [Measure.dirac_apply' _ hmeas]
        norm_num
      rw [h1, h3]
      simp
    exact (memLp_top_of_bound measurable_id.aestronglyMeasurable 3 hae).mono_exponent le_top
  have hSq : MemLp (X 0) 2 P := (hIdent0.memLp_iff (p := 2)).mpr hSq_id
  have hVar : 0 < variance (X 0) P := by
    rw [hIdent0.variance_eq, variance_eq_sub hSq_id]
    have hm1 : ∫ x : ℝ, x ∂twoPointLaw = 2 := by
      rw [integral_twoPointLaw (f := fun x : ℝ => x) measurable_id]; norm_num
    have hm2 : ∫ x : ℝ, x ^ 2 ∂twoPointLaw = 5 := by
      rw [integral_twoPointLaw (f := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)]; norm_num
    change 0 < (∫ x : ℝ, x ^ 2 ∂twoPointLaw) - (∫ x : ℝ, x ∂twoPointLaw) ^ 2
    rw [hm1, hm2]
    norm_num
  have h := validationInterval_coverage_tendsto (model := 5) X hIndep hIdent hSq hVar
    (α := 1 / 10) (by norm_num)
  rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h
  exact h

/-! ### Negative boundary test: zero variance violates asymptotic coverage `1 - α` -/

/-- Dropping only `0 < variance (X 0) P` (constant observations `X i _ = 1`, `model = 5`,
`α = 1 / 2`) yields coverage probability `1` for every `n ≥ 1`, so the limit is `1 ≠ 1 - α`. -/
example :
    let P : Measure Unit := Measure.dirac ()
    let X : ℕ → Unit → ℝ := fun _ _ => 1
    iIndepFun X P ∧
    (∀ i, IdentDistrib (X i) (X 0) P P) ∧
    MemLp (X 0) 2 P ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
    ¬ Tendsto (fun n : ℕ => P.real {ω | (5 : ℝ) - (∫ z, X 0 z ∂P) ∈
      validationInterval 5 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 2 : ℝ) / 2))})
      atTop (𝓝 (1 - (1 / 2 : ℝ))) := by
  dsimp only
  set P : Measure Unit := Measure.dirac () with hP_def
  set X : ℕ → Unit → ℝ := fun _ _ => 1 with hX_def
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩; simpa [hX_def] using h
      have hterm : ∀ i ∈ S, P (X i ⁻¹' sets i) = 1 := fun i hi => by
        have : X i ⁻¹' sets i = Set.univ := by ext ⟨⟩; simpa [hX_def] using h i hi
        rw [this, measure_univ]
      rw [hinter, measure_univ, Finset.prod_eq_one hterm]
    · push Not at h
      obtain ⟨j, hjS, hj⟩ := h
      have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ⟨⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hall; exact hj (hall j hjS)
      have hj0 : P (X j ⁻¹' sets j) = 0 := by
        have : X j ⁻¹' sets j = ∅ := by ext ⟨⟩; simp [hX_def, hj]
        rw [this, measure_empty]
      rw [hinter, measure_empty, Finset.prod_eq_zero hjS hj0]
  · intro i
    exact IdentDistrib.refl measurable_const.aemeasurable
  · exact memLp_const (1 : ℝ)
  · intro htend
    have hev : ∀ n : ℕ, 1 ≤ n →
        P.real {ω | (5 : ℝ) - (∫ z, X 0 z ∂P) ∈
          validationInterval 5 (fun i : Fin n => X i ω)
            (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 2 : ℝ) / 2))} = 1 := by
      intro n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn).ne'
      have hmean : MathlibExt.Probability.FiniteProbability.sampleMean
          (fun _ : Fin n => (1 : ℝ)) = 1 := by
        rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]
        simp [hn_ne]
      have hvar : MathlibExt.Probability.FiniteProbability.sampleVarUnbiased
          (fun _ : Fin n => (1 : ℝ)) = 0 := by
        rw [MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div, hmean]
        simp
      have hint : ∫ _ : Unit, (1 : ℝ) ∂P = 1 := by simp [hP_def]
      have hset : {ω | (5 : ℝ) - (∫ z, X 0 z ∂P) ∈
          validationInterval 5 (fun i : Fin n => X i ω)
            (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 2 : ℝ) / 2))} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, mem_validationInterval_iff,
          validationErrorEstimate, hX_def, hint, hmean, hvar, Real.sqrt_zero, mul_zero,
          zero_div, sub_self, abs_zero, le_refl]
      rw [hset, probReal_univ]
    have htend1 : Tendsto (fun n : ℕ => P.real {ω | (5 : ℝ) - (∫ z, X 0 z ∂P) ∈
        validationInterval 5 (fun i : Fin n => X i ω)
          (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 2 : ℝ) / 2))})
        atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr'
        (Eventually.mono (eventually_ge_atTop 1) fun n hn => (hev n hn).symm)
    have huniq := tendsto_nhds_unique htend htend1
    norm_num at huniq

end PhyslibExtTest.Numerical.ValidationConfidenceIntervalComplete
