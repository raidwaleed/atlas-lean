/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.RareVariantInference.AnnotationWeightedRareVariantTests
import Domains.Biology.StatisticalGenetics.RareVariantInference.BurdenSKAT
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Tests for annotation-weighted burden, SKAT and ACAT-V statistics

* Over four sequenced variants with annotation values `(1, 3, 3, 2)`, the causal probabilities are
  `1/4`, `1`, `1` and `1/2`: tied values share the largest rank.
* A qualitative annotation gives `1` in the functional group and `0` outside it.
* With the uniform weights `Beta(1, 1)` and causal probabilities `1`, two variants with scores `1`
  and `2` have burden statistic `9` and SKAT statistic `5`.
* The default SKAT weight `betaWeight` is the square of the `Beta(1, 25)` density on `(0, 1)`.
* A rare variant and a common variant, both of frequency `1/2`, with burden p-value `1/4` for the
  rare one and p-value `1/2` for the common one, have ACAT-V statistic `1/4`.
-/

open Finset ProbabilityTheory
open Domains.Biology.StatisticalGenetics.AnnotationWeightedRareVariantTests

/-- The annotation values `(1, 3, 3, 2)` of four sequenced variants. -/
private noncomputable def A₀ : Fin 4 → ℝ := ![1, 3, 3, 2]

/-- The variants whose value is at most that of variant `x` form the set `s`. -/
private lemma filter_A₀ (x : Fin 4) (s : Finset (Fin 4)) (h : ∀ y, A₀ y ≤ A₀ x ↔ y ∈ s) :
    (univ.filter fun y => A₀ y ≤ A₀ x) = s := by
  ext y
  simp [h]

/-- The variant with the smallest value has causal probability `1/4`. -/
example : quantitativeCausalProbability A₀ (by simp) 0 = 1 / 4 := by
  rw [quantitativeCausalProbability, filter_A₀ 0 {0} (by intro y; fin_cases y <;> norm_num [A₀])]
  norm_num

/-- The two tied variants with the largest value both have causal probability `1`. -/
example : quantitativeCausalProbability A₀ (by simp) 1 = 1 ∧
    quantitativeCausalProbability A₀ (by simp) 2 = 1 := by
  constructor
  · rw [quantitativeCausalProbability, filter_A₀ 1 univ (by intro y; fin_cases y <;> norm_num [A₀])]
    norm_num
  · rw [quantitativeCausalProbability, filter_A₀ 2 univ (by intro y; fin_cases y <;> norm_num [A₀])]
    norm_num

/-- The variant with the second value has causal probability `1/2`. -/
example : quantitativeCausalProbability A₀ (by simp) 3 = 1 / 2 := by
  rw [quantitativeCausalProbability,
    filter_A₀ 3 {0, 3} (by intro y; fin_cases y <;> norm_num [A₀])]
  norm_num

/-- A qualitative annotation gives `1` in the functional group and `0` outside it. -/
example : qualitativeCausalProbability ({0} : Set (Fin 2)) 0 = 1 ∧
    qualitativeCausalProbability ({0} : Set (Fin 2)) 1 = 0 := by
  simp [qualitativeCausalProbability]

/-- The `Beta(1, 1)` density is `1` on `(0, 1)`. -/
private lemma betaPDFReal_one_one {x : ℝ} (hx : 0 < x ∧ x < 1) : betaPDFReal 1 1 x = 1 := by
  have hb : beta 1 1 = 1 := by
    rw [beta, Real.Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
    norm_num
  simp only [betaPDFReal, hx.1, hx.2, and_self, ↓reduceIte, hb, sub_self, Real.rpow_zero]
  norm_num

/-- The genotypes `1` and `2` of one subject at two variants. -/
private def G₀ : Fin 1 → Fin 2 → ℝ := fun _ j => ![1, 2] j

private lemma marginalScore_G₀ (j : Fin 2) :
    marginalScore G₀ (fun _ => 1) (fun _ => 0) j = ![1, 2] j := by
  simp [marginalScore, G₀]

/-- With uniform weights and causal probabilities `1`, the scores `1` and `2` give burden
statistic `(1 + 2)² = 9`. -/
example : burdenStatistic 1 1 (by norm_num) (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => 1) G₀ (fun _ => 1) (fun _ => 0) = 9 := by
  simp only [burdenStatistic, marginalScore_G₀, betaPDFReal_one_one (x := 1 / 2) (by norm_num),
    Fin.sum_univ_two]
  norm_num

/-- With uniform weights and causal probabilities `1`, the scores `1` and `2` give SKAT statistic
`1² + 2² = 5`. -/
example : skatStatistic 1 1 (by norm_num) (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => 1) G₀ (fun _ => 1) (fun _ => 0) = 5 := by
  simp only [skatStatistic, marginalScore_G₀, betaPDFReal_one_one (x := 1 / 2) (by norm_num),
    Fin.sum_univ_two]
  norm_num

/-- The `Beta(1, 25)` density is `25 (1 - x)²⁴` on `(0, 1)`. -/
private lemma betaPDFReal_one_twentyFive {x : ℝ} (hx : 0 < x ∧ x < 1) :
    betaPDFReal 1 25 x = 25 * (1 - x) ^ 24 := by
  have hpos : 0 < Real.Gamma 25 := Real.Gamma_pos_of_pos (by norm_num)
  have hG : Real.Gamma 26 = 25 * Real.Gamma 25 := by
    rw [show (26 : ℝ) = 25 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hb : beta 1 25 = 1 / 25 := by
    rw [beta, Real.Gamma_one, show (1 : ℝ) + 25 = 26 by norm_num, hG]
    field_simp
  simp only [betaPDFReal, hx.1, hx.2, and_self, ↓reduceIte, hb, sub_self, Real.rpow_zero]
  rw [show (25 : ℝ) - 1 = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The default SKAT weight is the square of the `Beta(1, 25)` density on `(0, 1)`. -/
example {maf : ℝ} (h : 0 < maf ∧ maf < 1) :
    MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.betaWeight maf =
      betaPDFReal 1 25 maf ^ 2 := by
  rw [betaPDFReal_one_twentyFive h, MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.betaWeight]

/-- A rare variant (count `1`) and a common variant (count `20`), both of frequency `1/2`, with
uniform weights, causal probabilities `1`, burden p-value `1/4` for the rare variant and p-value
`1/2` for the common one, have ACAT-V statistic `(1/4) tan(π/4) + (1/4) tan 0 = 1/4`. -/
example : acatVStatistic 1 1 (by norm_num) (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => 1)
    ![1, 20] (⟨0, by decide⟩) (fun _ => 1 / 2) (fun _ _ => by norm_num) (1 / 4) (by norm_num) =
      1 / 4 := by
  have hrare : univ.filter (fun j : Fin 2 => (![1, 20] : Fin 2 → ℕ) j ≤ 10) = {0} := by decide
  have hcommon : univ.filter (fun j : Fin 2 => 10 < (![1, 20] : Fin 2 → ℕ) j) = {1} := by
    decide
  simp only [acatVStatistic, hrare, hcommon, sum_singleton, card_singleton,
    betaPDFReal_one_one (x := 1 / 2) (by norm_num)]
  rw [show (1 / 2 - 1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring, Real.tan_pi_div_four,
    show (1 / 2 - 1 / 2 : ℝ) * Real.pi = 0 by ring, Real.tan_zero]
  norm_num
