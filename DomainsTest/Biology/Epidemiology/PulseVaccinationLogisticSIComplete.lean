/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PulseVaccinationLogisticSIComplete
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Set Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
open WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSIComplete

private def testParams : Params := ⟨2, 1, 1, 0⟩

private lemma testParams_hA : 0 < testParams.A := by norm_num [testParams]
private lemma testParams_hβ : 0 < testParams.β₀ := by norm_num [testParams]
private lemma testParams_hσg : 0 < testParams.σ + testParams.g := by norm_num [testParams]
private lemma testParams_crit : testParams.criticalLevel = 1 := by
  norm_num [Params.criticalLevel, testParams]
private lemma testParams_hc : testParams.criticalLevel < testParams.A := by
  rw [testParams_crit]; norm_num [testParams]

private lemma p₂_lt_three_fourths : testParams.p₂ 1 < 3 / 4 := by
  rw [Params.p₂, testParams_crit]
  have he : exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hinv : (1 : ℝ) / 4 < exp (-1) := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (exp_pos 1)).mpr he
  norm_num [testParams]
  linarith

private lemma three_fourths_lt_p₁ : (3 : ℝ) / 4 < testParams.p₁ 1 := by
  rw [Params.p₁]
  have he : (2 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (4 : ℝ) < exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith
  have hinv : exp (-2) < 1 / 4 := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ (exp_pos 2) (by norm_num)).mpr he2
  norm_num [testParams]
  linarith

private lemma half_lt_p₂ : (1 : ℝ) / 2 < testParams.p₂ 1 := by
  rw [Params.p₂, testParams_crit]
  have he : (2 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv : exp (-1) < 1 / 2 := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ (exp_pos 1) (by norm_num)).mpr he
  norm_num [testParams]
  linarith

/-- Positive test for `tendsto_diseaseFree_of_p₂_lt` with nonzero `S(0) = x₁* > 0`. -/
example :
    Tendsto (fun t => testParams.diseaseFree 1 (3 / 4) t - testParams.diseaseFree 1 (3 / 4) t)
      atTop (𝓝 0) ∧ Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := by
  have hsol := testParams.isSolution_diseaseFree testParams_hA zero_lt_one (by norm_num)
    (by norm_num : (3 : ℝ) / 4 < 1)
  have hSpos : ∀ t, 0 < testParams.diseaseFree 1 (3 / 4) t := fun t =>
    (testParams.diseaseFree_pos_iff testParams_hA zero_lt_one (by norm_num)
      (by norm_num : (3 : ℝ) / 4 < 1) t).mpr three_fourths_lt_p₁
  exact tendsto_diseaseFree_of_p₂_lt testParams testParams_hA testParams_hβ testParams_hσg
    testParams_hc zero_lt_one p₂_lt_three_fourths three_fourths_lt_p₁ hsol
    (fun t _ => (hSpos t).le) (fun _ _ => le_rfl) (hSpos 0)

/-- Positive test for `permanent_of_lt_p₂` with `0 < 1 / 2 < p₂(1)`. -/
example :
    ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ S I : ℝ → ℝ, testParams.IsSolution 1 (1 / 2) S I →
      (∀ t, 0 ≤ t → 0 ≤ S t) → (∀ t, 0 ≤ t → 0 ≤ I t) → 0 < S 0 → 0 < I 0 →
        ∀ᶠ t in atTop, c₁ ≤ S t ∧ S t ≤ C₁ ∧ c₂ ≤ I t ∧ I t ≤ C₂ :=
  permanent_of_lt_p₂ testParams testParams_hA testParams_hβ testParams_hσg testParams_hc
    zero_lt_one (by norm_num) half_lt_p₂

/-- Positive test for `tendsto_endemic_of_p_eq_zero` at the nonzero endemic equilibrium `(1, 1)`. -/
example :
    Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 testParams.criticalLevel) ∧
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop
        (𝓝 ((testParams.A - testParams.criticalLevel) / testParams.β₀)) := by
  have hsol : testParams.IsSolution 1 0 (fun _ => 1) (fun _ => 1) := {
    hasDerivAt_S := fun _ t _ => by
      convert hasDerivAt_const t (1 : ℝ) using 1; norm_num [testParams]
    hasDerivAt_I := fun _ t _ => by
      convert hasDerivAt_const t (1 : ℝ) using 1; norm_num [testParams]
    right_S := fun _ => continuousWithinAt_const
    right_I := fun _ => continuousWithinAt_const
    pulse_S := fun _ => ⟨1, tendsto_const_nhds, by norm_num⟩
    pulse_I := fun _ => tendsto_const_nhds
  }
  exact tendsto_endemic_of_p_eq_zero testParams testParams_hA testParams_hβ testParams_hσg
    testParams_hc zero_lt_one hsol (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    zero_lt_one zero_lt_one

/-- Negative boundary test: dropping `0 < I 0` in `tendsto_endemic_of_p_eq_zero` allows the
disease-free equilibrium `(2, 0)`, which satisfies every other hypothesis yet fails to converge to
`S_c = 1`. -/
example :
    testParams.IsSolution 1 0 (fun _ => 2) (fun _ => 0) ∧
      (∀ t, 0 ≤ t → (0 : ℝ) ≤ 2) ∧ (∀ t, 0 ≤ t → (0 : ℝ) ≤ 0) ∧ (0 : ℝ) < 2 ∧
      ¬ Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 testParams.criticalLevel) := by
  refine ⟨?_, fun _ _ => by norm_num, fun _ _ => le_rfl, by norm_num, ?_⟩
  · exact {
      hasDerivAt_S := fun _ t _ => by
        convert hasDerivAt_const t (2 : ℝ) using 1; norm_num [testParams]
      hasDerivAt_I := fun _ t _ => by
        convert hasDerivAt_const t (0 : ℝ) using 1; norm_num [testParams]
      right_S := fun _ => continuousWithinAt_const
      right_I := fun _ => continuousWithinAt_const
      pulse_S := fun _ => ⟨2, tendsto_const_nhds, by norm_num⟩
      pulse_I := fun _ => tendsto_const_nhds
    }
  · intro hlim
    have heq : (2 : ℝ) = testParams.criticalLevel :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    rw [testParams_crit] at heq
    norm_num at heq

end DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSIComplete
