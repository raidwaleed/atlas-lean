/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.TumorMutationalBurdenComplete
import Mathlib.Tactic.NormNum

/-! # Tests for binomial sampling error of tumor mutational burden -/

namespace DomainsTest.Biology.TumorMutationalBurdenComplete

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open WantedExt.Biology.TumorMutationalBurdenWanted

/-- Clinical 1 Mb panel (`m = 1`, `n = 10^6`) at true TMB `τ = 10` mutations/Mb:
the TMB estimator is unbiased with mean `10`, variance `10 * (1 - 10 / 10^6)`, and both
variance and CV relative errors are at most `10 / 10^6`. -/
example :
    let p : I := ⟨10 / 10 ^ 6, by norm_num, by norm_num⟩
    let P : Measure ℝ := Bin(ℝ, 10 ^ 6, p)
    let tmb := fun x : ℝ => x / 1
    let v := Var[tmb; P]
    let cv := Real.sqrt v / 10
    (∫ x, tmb x ∂P) = 10 ∧
    v = 10 * (1 - 10 / 10 ^ 6) / 1 ∧
    |v / (10 / 1) - 1| ≤ 10 / 10 ^ 6 ∧
    |cv / (1 / Real.sqrt (10 * 1)) - 1| ≤ 10 / 10 ^ 6 := by
  intro p P tmb v cv
  have h := binomial_sampling_error P id (10 ^ 6) 10 1 p
    (by norm_num) (by norm_num) (by norm_num) rfl HasLaw.id
  rcases h with ⟨_, hmean, hvar, _, _, herr⟩
  have hε := herr (10 / 10 ^ 6) (by norm_num) le_rfl
  exact ⟨hmean, hvar, hε.1, hε.2⟩

/-- Negative boundary test: dropping `hn : (n : ℝ) = 10^6 * m` allows a mismatched panel of
`n = 2 * 10^6` bases with `m = 1`, where all other hypotheses hold yet the estimator has mean
`20 ≠ 10 = τ`. -/
example :
    ∃ (n : ℕ) (τ m : ℝ) (p : I),
      0 < τ ∧ 0 < m ∧ (p : ℝ) = τ / 10 ^ 6 ∧
      HasLaw (id : ℝ → ℝ) Bin(ℝ, n, p) Bin(ℝ, n, p) ∧
      (∫ x, x / m ∂Bin(ℝ, n, p)) ≠ τ := by
  refine ⟨2 * 10 ^ 6, 10, 1, ⟨10 / 10 ^ 6, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, rfl, HasLaw.id, ?_⟩
  have hmean :
      (∫ a : ℝ, a ∂Bin(ℝ, 2 * 10 ^ 6, ⟨10 / 10 ^ 6, by norm_num, by norm_num⟩)) =
        (10 / 10 ^ 6 : ℝ) * (2 * 10 ^ 6 : ℕ) :=
    integral_of_hasLaw_binomial (X := id) HasLaw.id
  rw [integral_div, hmean]
  norm_num

end DomainsTest.Biology.TumorMutationalBurdenComplete
