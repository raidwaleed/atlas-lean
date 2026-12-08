/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.WicksellKibbleBetaValueComplete
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.NormNum

/-! # Tests for Wicksell–Kibble beta-value distribution law -/

namespace DomainsTest.Biology.WicksellKibbleBetaValueComplete

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.WicksellKibble (jointPDF ratioPDFReal)
open WantedExt.Biology.WicksellKibbleBetaValueWanted
open scoped ENNReal

/-- Positive test: for any probability space carrying a Wicksell–Kibble pair `(M, U)` with
`α = 1`, `rateM = 2`, `rateU = 1`, `ρ = 1/2`, the theorem yields Pearson correlation `1/2`,
rate ratio `2 = E[U] / E[M]`, gamma marginals, and beta-value ratio density
`ratioPDFReal 1 2 (1/2)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M U : Ω → ℝ)
    (hMU : HasLaw (fun ω => (M ω, U ω)) (volume.withDensity (jointPDF 1 2 1 (1 / 2))) P) :
    covariance M U P / Real.sqrt (variance M P * variance U P) = 1 / 2 ∧
    (2 : ℝ) = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P) ∧
    HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal 1 2 (1 / 2) b)) P := by
  have h := betaValue_hasLaw P M U 1 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMU
  rcases h with ⟨_, _, _, hcorr, hratio, hmean⟩
  refine ⟨hcorr, ?_, ?_⟩
  · simpa [show (2 : ℝ) / 1 = 2 by norm_num] using hmean
  · simpa [show (2 : ℝ) / 1 = 2 by norm_num] using hratio

/-- Negative boundary test: dropping `hMU` and taking independent `Gamma(1, 1)` variables
`P = gammaMeasure 1 1 × gammaMeasure 1 1` satisfies all parameter hypotheses for `ρ = 1/2`
and has the same gamma marginals, yet has Pearson correlation `0 ≠ 1/2`. -/
example :
    let P : Measure (ℝ × ℝ) := (gammaMeasure 1 1).prod (gammaMeasure 1 1)
    let M : ℝ × ℝ → ℝ := Prod.fst
    let U : ℝ × ℝ → ℝ := Prod.snd
    covariance M U P / Real.sqrt (variance M P * variance U P) ≠ 1 / 2 := by
  intro P M U
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hM : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by rw [Measure.map_fst_prod]; simpa using memLp_id_gammaMeasure zero_lt_one zero_lt_one)
  have hU : MemLp U 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rw [Measure.map_snd_prod]; simpa using memLp_id_gammaMeasure zero_lt_one zero_lt_one)
  have hmul : (∫ x, (M * U) x ∂P) = (∫ a, a ∂gammaMeasure 1 1) * (∫ b, b ∂gammaMeasure 1 1) :=
    integral_prod_mul (f := id) (g := id)
  have hfst : (∫ x, M x ∂P) = ∫ a, a ∂gammaMeasure 1 1 := by
    simpa [M] using integral_prod_mul (μ := gammaMeasure 1 1) (ν := gammaMeasure 1 1)
      (f := id) (g := fun _ => (1 : ℝ))
  have hsnd : (∫ x, U x ∂P) = ∫ b, b ∂gammaMeasure 1 1 := by
    simpa [U] using integral_prod_mul (μ := gammaMeasure 1 1) (ν := gammaMeasure 1 1)
      (f := fun _ => (1 : ℝ)) (g := id)
  have hcov : covariance M U P = 0 := by
    rw [covariance_eq_sub hM hU, hmul, hfst, hsnd, sub_self]
  rw [hcov, zero_div]
  norm_num

end DomainsTest.Biology.WicksellKibbleBetaValueComplete
