/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Concentration.OneSidedBernsteinMean

/-!
# Tests for the one-sided Bernstein bound for the sample mean

For $n \ge 1$ fair coins with faces $0$ and $1$, of mean $1/2$ and variance $1/4$, drawn as the
coordinates of the product law, and $u \ge 0$, the mean of the coins falls below $1/2$ by more
than $\sqrt{u/(2n)} + u/(3n)$ with probability at most $e^{-u}$.

The example assumes $n \ge 1$ and $u \ge 0$; every other hypothesis is proved.
-/

namespace MathlibExtTest.Probability.OneSidedBernsteinMeanTests

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability.FiniteProbability
open scoped ENNReal

-- The law of a fair coin with faces `0` and `1`.
private noncomputable def coin : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

-- The fair coin is a probability law.
private instance : IsProbabilityMeasure coin :=
  ⟨by
    simp only [coin, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The integral of a function against the fair coin is the average of its two values.
private theorem integral_coin (f : ℝ → ℝ) : ∫ y, f y ∂coin = (f 0 + f 1) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
    (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- The mean of the fair coin is one half.
private theorem coin_mean : ∫ y, y ∂coin = 1 / 2 := by
  rw [integral_coin]
  norm_num

-- The variance of the fair coin is one quarter.
private theorem coin_variance : variance id coin = 1 / 4 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id]
  rw [coin_mean, integral_coin]
  norm_num

-- The fair coin is carried by `[0, 1]`.
private theorem coin_ae_mem : ∀ᵐ y ∂coin, y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff measurableSet_Icc]
  simp only [coin, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num),
    Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- For $n \ge 1$ fair coins and $u \ge 0$, the mean of the coins is below
$1/2 - \sqrt{u/(2n)} - u/(3n)$ with probability at most $e^{-u}$. -/
example {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n ↦ coin).real
        {x | √(2 * (1 / 4) * u / n) + u / (3 * n) < 1 / 2 - sampleMean x} ≤ exp (-u) := by
  have hid : ∀ i : Fin n, IdentDistrib (fun x : Fin n → ℝ ↦ x i) id
      (Measure.pi fun _ : Fin n ↦ coin) coin := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id]
      exact (measurePreserving_eval (fun _ : Fin n ↦ coin) i).map_eq⟩
  have h := measureReal_integral_sub_sampleMean_gt_le hn
    (iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id.aemeasurable) hid
    coin_ae_mem hu
  simp only [coin_variance, id] at h
  rw [coin_mean] at h
  exact h

end MathlibExtTest.Probability.OneSidedBernsteinMeanTests
