/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Analysis.ValidationConfidenceIntervalMetricComplete
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory
open PhyslibExt.ValidationConfidenceInterval
open MathlibExt.Probability.FiniteProbability (sampleMean sampleMean_eq_sum_div)
open Chemistry.StatisticalTreatment (sampleStdDev tInterval)
open scoped Topology ENNReal

namespace DomainsTest.Analysis.ValidationConfidenceIntervalMetricComplete

/-! ## Positive nonzero test: Gaussian i.i.d. model (`μ = 2`, `v = 4`, `model = 5`, `α = 1 / 10`) -/

private noncomputable def gaussSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 2 4)

private instance : IsProbabilityMeasure gaussSeqMeasure := by
  unfold gaussSeqMeasure
  infer_instance

private lemma hasLaw_eval_gaussSeq (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 2 4) gaussSeqMeasure := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 2 4) i).map_eq

/-- Positive test on an i.i.d. `N(2, 4)` sequence with `model = 5` and `α = 1 / 10` (90% interval):
verifies the algebraic identity on a concrete nonzero sample `![1, 3]`, exact finite-sample
closed/open coverage `9 / 10` and zero boundary probability at `n = 5`, and asymptotic coverage
`→ 9 / 10`. -/
example :
    let P := gaussSeqMeasure
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
    let μ := ∫ z, X 0 z ∂P
    let t5 := cdfQuantile (studentTMeasure (5 - 1)) (1 - (1 / 10 : ℝ) / 2)
    validationErrorEstimate 5 (![1, 3] : Fin 2 → ℝ) = 3 ∧
    P.real {ω | 5 - μ ∈ validationInterval 5 (fun i : Fin 5 => X i ω) t5} = 9 / 10 ∧
    P {ω |
      let x := fun i : Fin 5 => X i ω
      let e := validationErrorEstimate 5 x
      let w := t5 * sampleStdDev x / Real.sqrt (5 : ℝ)
      5 - μ = e - w ∨ 5 - μ = e + w} = 0 ∧
    P.real {ω |
      let x := fun i : Fin 5 => X i ω
      let e := validationErrorEstimate 5 x
      let w := t5 * sampleStdDev x / Real.sqrt (5 : ℝ)
      5 - μ ∈ Set.Ioo (e - w) (e + w)} = 9 / 10 ∧
    Tendsto (fun n : ℕ => P.real {ω | 5 - μ ∈
      validationInterval 5 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 10 : ℝ) / 2))})
      atTop (𝓝 (9 / 10)) := by
  intro P X μ t5
  have hLaw0 : HasLaw (X 0) (gaussianReal 2 4) P := hasLaw_eval_gaussSeq 0
  have hIndep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 2 4) (X := fun _ => id)
      (fun _ => measurable_id)
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hasLaw_eval_gaussSeq i).map_eq.trans hLaw0.map_eq.symm⟩
  have hSq : MemLp (X 0) 2 P :=
    hLaw0.memLp (memLp_id_gaussianReal 2)
  have hVar : 0 < variance (X 0) P := by
    rw [hLaw0.variance_eq, variance_id_gaussianReal]
    norm_num
  have hμ : μ = 2 := by
    change ∫ z, X 0 z ∂P = 2
    rw [hLaw0.integral_eq, integral_id_gaussianReal]
  have hα : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hAlg, hNorm, hLim⟩ :=
    validationInterval_metric_spec 5 X hIndep hIdent hSq hVar hα
  have hLaw0' : HasLaw (X 0) (gaussianReal μ 4) P := by rwa [hμ]
  obtain ⟨hClosed, hBdry, hOpen⟩ := hNorm 4 (by norm_num) hLaw0' 5 (by norm_num)
  have hEst : validationErrorEstimate 5 (![1, 3] : Fin 2 → ℝ) = 3 := by
    have h1 := (hAlg 2 (by norm_num) (![1, 3] : Fin 2 → ℝ)).1
    rw [h1, sampleMean_eq_sum_div, Fin.sum_univ_two]
    norm_num
  have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  rw [h910] at hClosed hOpen hLim
  exact ⟨hEst, hClosed, hBdry, hOpen, hLim⟩

/-! ## Negative boundary test: dropping `0 < variance (X 0) P` breaks asymptotic coverage -/

/-- Dropping ONLY `0 < variance (X 0) P` (keeping i.i.d., `MemLp 2`, and `α = 1 / 2 ∈ (0, 1)`):
for the constant sequence `X i _ = 1` on `Unit` with `P = Measure.dirac ()`, `μ = 1`, `model = 5`,
the validation interval is `{4}` for every `n`, so coverage is identically `1` and does NOT tend
to `1 - α = 1 / 2`. -/
example :
    let P : Measure Unit := Measure.dirac ()
    let X : ℕ → Unit → ℝ := fun _ _ => 1
    let α : ℝ := 1 / 2
    iIndepFun X P ∧
    (∀ i, IdentDistrib (X i) (X 0) P P) ∧
    MemLp (X 0) 2 P ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    variance (X 0) P = 0 ∧
    ¬ Tendsto (fun n : ℕ => P.real {ω | 5 - (∫ z, X 0 z ∂P) ∈
      validationInterval 5 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  intro P X α
  have hIndep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases h : ∀ i ∈ s, (1 : ℝ) ∈ sets i
    · have h1 : (⋂ i ∈ s, X i ⁻¹' sets i) = Set.univ := by
        ext ω; simp [X]; exact h
      rw [h1, measure_univ]
      symm
      exact Finset.prod_eq_one fun i hi => by
        have h2 : X i ⁻¹' sets i = Set.univ := by ext ω; simp [X, h i hi]
        rw [h2, measure_univ]
    · push Not at h
      obtain ⟨j, hj, hj_not⟩ := h
      have h1 : (⋂ i ∈ s, X i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hall
        exact hj_not (hall j hj)
      rw [h1, measure_empty]
      symm
      refine Finset.prod_eq_zero hj ?_
      have h2 : X j ⁻¹' sets j = ∅ := by ext ω; simp [X, hj_not]
      rw [h2, measure_empty]
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) P P := fun _ => IdentDistrib.refl aemeasurable_const
  have hSq : MemLp (X 0) 2 P := memLp_const (1 : ℝ)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [α]
  have hVar0 : variance (X 0) P = 0 := by
    rw [variance_eq_integral aemeasurable_const]
    simp [P]
  refine ⟨hIndep, hIdent, hSq, hα, hVar0, fun hLim => ?_⟩
  have hμ : ∫ z, X 0 z ∂P = 1 := by
    simp [P, X]
  have hcov : ∀ n : ℕ, 2 ≤ n → P.real {ω | 5 - (∫ z, X 0 z ∂P) ∈
      validationInterval 5 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))} = 1 := by
    intro n hn
    have hset : {ω | 5 - (∫ z, X 0 z ∂P) ∈
        validationInterval 5 (fun i : Fin n => X i ω)
          (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hμ, mem_validationInterval_iff,
        validationErrorEstimate]
      have hmean : sampleMean (fun i : Fin n => X i ω) = 1 :=
        Chemistry.StatisticalTreatment.sampleMean_const n (by omega) 1 _ (fun _ => rfl)
      have hvar : MathlibExt.Probability.FiniteProbability.sampleVarUnbiased
          (fun i : Fin n => X i ω) = 0 :=
        Chemistry.StatisticalTreatment.sampleVarUnbiased_const n (by omega) 1 _ (fun _ => rfl)
      rw [hmean, hvar, Real.sqrt_zero, mul_zero, zero_div]
      norm_num
    rw [hset]
    simp [P]
  have hconst : Tendsto (fun n : ℕ => P.real {ω | 5 - (∫ z, X 0 z ∂P) ∈
      validationInterval 5 (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (hcov n hn).symm
  have heq : (1 : ℝ) = 1 - α := tendsto_nhds_unique hconst hLim
  norm_num [α] at heq

end DomainsTest.Analysis.ValidationConfidenceIntervalMetricComplete
