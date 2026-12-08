/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MisclassifiedExposureComplete
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.MisclassifiedExposureComplete` -/

open MeasureTheory ProbabilityTheory
open scoped Classical
open MathlibExt.Probability.Causality
open MathlibExt.Biology.Diagnostics.BinaryObservation
open WantedExt.Biology.MisclassifiedExposureWanted

namespace DomainsTest.Biology.MisclassifiedExposureComplete

private noncomputable def testMeasure : Measure (Bool × Bool) :=
  ENNReal.ofReal (4 / 10) • Measure.dirac (true, true) +
  ENNReal.ofReal (1 / 10) • Measure.dirac (true, false) +
  ENNReal.ofReal (2 / 10) • Measure.dirac (false, true) +
  ENNReal.ofReal (3 / 10) • Measure.dirac (false, false)

private lemma isProbabilityMeasure_testMeasure : IsProbabilityMeasure testMeasure := by
  refine ⟨?_⟩
  simp only [testMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma testMeasure_real_apply (s : Set (Bool × Bool)) :
    testMeasure.real s =
      (if (true, true) ∈ s then 4 / 10 else 0) +
      (if (true, false) ∈ s then 1 / 10 else 0) +
      (if (false, true) ∈ s then 2 / 10 else 0) +
      (if (false, false) ∈ s then 3 / 10 else 0) := by
  have := isProbabilityMeasure_testMeasure
  rw [measureReal_def]
  simp only [testMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  have h1 : ENNReal.ofReal (4 / 10) * s.indicator 1 (true, true) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : (true, true) ∈ s <;> simp [h])
  have h2 : ENNReal.ofReal (1 / 10) * s.indicator 1 (true, false) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : (true, false) ∈ s <;> simp [h])
  have h3 : ENNReal.ofReal (2 / 10) * s.indicator 1 (false, true) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : (false, true) ∈ s <;> simp [h])
  have h4 : ENNReal.ofReal (3 / 10) * s.indicator 1 (false, false) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : (false, false) ∈ s <;> simp [h])
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩) h4,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3,
    ENNReal.toReal_add h1 h2]
  have hr : ∀ (c : ℝ) (p : Bool × Bool), 0 ≤ c →
      (ENNReal.ofReal c * s.indicator 1 p).toReal = if p ∈ s then c else 0 := by
    intro c p hc
    by_cases hp : p ∈ s
    · simp [hp, ENNReal.toReal_ofReal hc]
    · simp [hp]
  rw [hr (4 / 10) (true, true) (by norm_num), hr (1 / 10) (true, false) (by norm_num),
    hr (2 / 10) (false, true) (by norm_num), hr (3 / 10) (false, false) (by norm_num)]

private lemma setIntegral_testMeasure (s : Set (Bool × Bool)) (f : Bool × Bool → ℝ) :
    ∫ ω in s, f ω ∂testMeasure =
      (if (true, true) ∈ s then 4 / 10 * f (true, true) else 0) +
      (if (true, false) ∈ s then 1 / 10 * f (true, false) else 0) +
      (if (false, true) ∈ s then 2 / 10 * f (false, true) else 0) +
      (if (false, false) ∈ s then 3 / 10 * f (false, false) else 0) := by
  have := isProbabilityMeasure_testMeasure
  rw [← integral_indicator MeasurableSet.of_discrete]
  have hint : ∀ (c : ℝ) (p : Bool × Bool), Integrable (s.indicator f)
      (ENNReal.ofReal c • Measure.dirac p) := fun c p => by
    have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac p) :=
      ⟨by simp⟩
    exact .of_finite
  simp only [testMeasure]
  rw [integral_add_measure ((hint _ _).add_measure (hint _ _) |>.add_measure (hint _ _))
      (hint _ _),
    integral_add_measure ((hint _ _).add_measure (hint _ _)) (hint _ _),
    integral_add_measure (hint _ _) (hint _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 10),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 10),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 10),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  by_cases c1 : (true, true) ∈ s <;> by_cases c2 : (true, false) ∈ s <;>
    by_cases c3 : (false, true) ∈ s <;> by_cases c4 : (false, false) ∈ s <;>
    simp [c1, c2, c3, c4]

/-- Nonzero positive test for `meanDifference_ratio_eq_ppv_add_npv_sub_one`: on `Bool × Bool`
with `π = 1 / 2`, `se = 4 / 5`, `sp = 3 / 5` (`p = 2 / 3`, `n = 3 / 4`, `p + n - 1 = 5 / 12`)
and nondifferential outcome `Y ω = if ω.1 then 10 else 0`, we have `β = 10 ≠ 0` and
`βStar / β = 5 / 12 = p + n - 1`. -/
example :
    let E : Bool × Bool → Bool := Prod.fst
    let EStar : Bool × Bool → Bool := Prod.snd
    let Y : Bool × Bool → ℝ := fun ω => if ω.1 then 10 else 0
    let m := fun e : Bool => ∫ ω, Y ω ∂testMeasure[|E ⁻¹' {e}]
    let mStar := fun j : Bool => ∫ ω, Y ω ∂testMeasure[|EStar ⁻¹' {j}]
    let β := m true - m false
    let βStar := mStar true - mStar false
    let π := testMeasure.real (E ⁻¹' {true})
    let se := propensity testMeasure (EStar ⁻¹' {true}) E true
    let sp := propensity testMeasure (EStar ⁻¹' {false}) E false
    let p := ppv (π, se, sp)
    let n := ppv (1 - π, sp, se)
    βStar / β = p + n - 1 ∧ p + n - 1 = 5 / 12 := by
  have := isProbabilityMeasure_testMeasure
  intro E EStar Y m mStar β βStar π se sp p n
  have hEpos : ∀ e : Bool, 0 < testMeasure.real (E ⁻¹' {e}) := by
    intro e; cases e <;> norm_num [testMeasure_real_apply, E]
  have hEStarpos : ∀ j : Bool, 0 < testMeasure.real (EStar ⁻¹' {j}) := by
    intro j; cases j <;> norm_num [testMeasure_real_apply, EStar]
  have hnd : CondIndepDiscrete testMeasure (EStar ⁻¹' {true}) Y E := by
    intro B _ w
    cases w
    · by_cases h0 : (0 : ℝ) ∈ B
      · norm_num [testMeasure_real_apply, E, EStar, Y, h0]
      · norm_num [testMeasure_real_apply, E, EStar, Y, h0]
    · by_cases h10 : (10 : ℝ) ∈ B
      · norm_num [testMeasure_real_apply, E, EStar, Y, h10]
      · norm_num [testMeasure_real_apply, E, EStar, Y, h10]
  have hβ : β ≠ 0 := by
    have hm1 : m true = 10 := by
      simp only [m, integral_cond_eq_inv_mul, testMeasure_real_apply, setIntegral_testMeasure,
        E, Y]
      norm_num
    have hm0 : m false = 0 := by
      simp only [m, integral_cond_eq_inv_mul, testMeasure_real_apply, setIntegral_testMeasure,
        E, Y]
      norm_num
    simp only [β, hm1, hm0]
    norm_num
  have hratio := meanDifference_ratio_eq_ppv_add_npv_sub_one testMeasure E EStar Y
    .of_discrete .of_discrete .of_discrete .of_finite
    hEpos hEStarpos hnd hβ
  refine ⟨hratio, ?_⟩
  simp only [p, n, π, se, sp, ppv, propensity, testMeasure_real_apply, E, EStar]
  norm_num

/-- Genuine negative boundary test (dropping `CondIndepDiscrete`, i.e., differential
misclassification): on the exact same `testMeasure`, `E`, `EStar` (`p + n - 1 = 5 / 12`),
all other hypotheses hold for `Y ω = if ω.2 then 10 else 0` (`β = 4 ≠ 0`), yet
`βStar = 10` gives `βStar / β = 5 / 2 ≠ 5 / 12 = p + n - 1`. -/
example :
    let E : Bool × Bool → Bool := Prod.fst
    let EStar : Bool × Bool → Bool := Prod.snd
    let Y : Bool × Bool → ℝ := fun ω => if ω.2 then 10 else 0
    let m := fun e : Bool => ∫ ω, Y ω ∂testMeasure[|E ⁻¹' {e}]
    let mStar := fun j : Bool => ∫ ω, Y ω ∂testMeasure[|EStar ⁻¹' {j}]
    let β := m true - m false
    let βStar := mStar true - mStar false
    let π := testMeasure.real (E ⁻¹' {true})
    let se := propensity testMeasure (EStar ⁻¹' {true}) E true
    let sp := propensity testMeasure (EStar ⁻¹' {false}) E false
    let p := ppv (π, se, sp)
    let n := ppv (1 - π, sp, se)
    β ≠ 0 ∧ βStar / β ≠ p + n - 1 := by
  have := isProbabilityMeasure_testMeasure
  intro E EStar Y m mStar β βStar π se sp p n
  have hβval : β = 4 := by
    simp only [β, m, integral_cond_eq_inv_mul, testMeasure_real_apply, setIntegral_testMeasure,
      E, Y]
    norm_num
  have hβStarval : βStar = 10 := by
    simp only [βStar, mStar, integral_cond_eq_inv_mul, testMeasure_real_apply,
      setIntegral_testMeasure, EStar, Y]
    norm_num
  have hpn : p + n - 1 = 5 / 12 := by
    simp only [p, n, π, se, sp, ppv, propensity, testMeasure_real_apply, E, EStar]
    norm_num
  rw [hβval, hβStarval, hpn]
  norm_num

end DomainsTest.Biology.MisclassifiedExposureComplete
