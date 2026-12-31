/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.SampleVarianceLowerTail

/-!
# Tests for the lower tail of the sample standard deviation

For a fair coin with faces $0$ and $1$, of standard deviation $1/2$, and $n \ge 2$ draws:

* the unbiased sample standard deviation plus $\sqrt{2L/(n - 1)}$ falls below $1/2$ with
  probability at most $e^{-L}$;
* for $0 < \delta \le 1$, with the draws as the coordinates of the product law, $1/2$ is at most
  $\sqrt{n \hat V_n/(n - 1)} + \sqrt{2 \log(2/\delta)/(n - 1)}$ with probability at least
  $1 - \delta/2$.

The first example assumes $n \ge 2$ and $L \ge 0$, the second $n \ge 2$ and $0 < \delta \le 1$;
every other hypothesis is proved.
-/

namespace MathlibExtTest.Probability.SampleVarianceLowerTailTests

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability.FiniteProbability
open scoped ENNReal

-- The law of a fair coin with faces `0` and `1`.
private noncomputable def coin : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

-- The fair coin is a probability law.
private instance : IsProbabilityMeasure coin :=
  ⟨by
    simp only [coin, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The fair coin gives `[0, 1]` mass one.
private theorem coin_Icc : coin (Set.Icc 0 1) = 1 := by
  simp only [coin, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num),
    Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- The variance of the fair coin is one quarter.
private theorem coin_variance : ∫ y, (y - ∫ z, z ∂coin) ^ 2 ∂coin = 1 / 4 := by
  have hmean : ∫ z, z ∂coin = 1 / 2 := by
    rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
    norm_num
  rw [hmean, coin, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
    (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  norm_num

/-- For $n \ge 2$ fair coins, the unbiased sample standard deviation plus $\sqrt{2L/(n - 1)}$ is
below $1/2$ with probability at most $e^{-L}$. -/
example {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    (Measure.pi fun _ : Fin n ↦ coin).real
        {x | √(sampleVarUnbiased x) + √(2 * L / (n - 1)) < 1 / 2} ≤ exp (-L) := by
  have h := measureReal_sqrt_variance_gt_le coin coin_Icc hn hL
  rwa [coin_variance, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h

/-- For $n \ge 2$ fair coins and $0 < \delta \le 1$, with probability at least $1 - \delta/2$ the
standard deviation $1/2$ is at most $\sqrt{n \hat V_n/(n - 1)} + \sqrt{2 \log(2/\delta)/(n - 1)}$.
-/
example {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ (Measure.pi fun _ : Fin n ↦ coin).real
      {x | 1 / 2 ≤ √(n * sampleVar x / (n - 1)) + √(2 * log (2 / δ) / (n - 1))} := by
  have hid : ∀ i : Fin n, IdentDistrib (fun x : Fin n → ℝ ↦ x i) id
      (Measure.pi fun _ : Fin n ↦ coin) coin := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id]
      exact (measurePreserving_eval (fun _ : Fin n ↦ coin) i).map_eq⟩
  have hae : ∀ᵐ y ∂coin, y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff measurableSet_Icc]
    exact coin_Icc
  have hvar : variance id coin = (1 / 2) ^ 2 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simpa using coin_variance.trans (by norm_num)
  have h := one_sub_half_le_measureReal_sqrt_variance_le hn
    (iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id.aemeasurable) hid
    hae hδ0 hδ1
  rwa [hvar, sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h

end MathlibExtTest.Probability.SampleVarianceLowerTailTests
