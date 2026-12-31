/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BernoulliMinimax

@[expose] public section

/-!
# Tests for the minimax lower bounds for a Bernoulli mean

The squared-loss bound for an arbitrary randomised estimator, and the absolute-loss bound for the
deterministic sample mean of four flips, where `1 / (12 √4) = 1 / 24`.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.BernoulliMinimax

namespace MathlibExtTest.Probability.Statistics.BernoulliMinimax

/-- Every randomised estimator from `n` flips has worst-case squared risk at least `1 / (72 n)`. -/
example (n : ℕ) (κ : Kernel (Fin n → Bool) ℝ) [IsMarkovKernel κ] :
    ENNReal.ofReal (1 / (72 * n)) ≤ ⨆ p : unitInterval, ∫⁻ y, ENNReal.ofReal ((y - p) ^ 2)
      ∂(κ ∘ₘ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) :=
  (bernoulli_mean_minimax_lower_bound n κ).1

/-- The sample mean of four flips, as a deterministic estimator. -/
noncomputable def sampleMean4 : (Fin 4 → Bool) → ℝ :=
  fun x ↦ (∑ i, if x i then (1 : ℝ) else 0) / 4

/-- The sample mean of four flips has worst-case absolute risk at least `1 / 24`. -/
example : ENNReal.ofReal (1 / 24) ≤ ⨆ p : unitInterval, ∫⁻ y, ENNReal.ofReal |y - p|
    ∂(Kernel.deterministic sampleMean4 (measurable_of_countable _) ∘ₘ
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false p) := by
  have h := (bernoulli_mean_minimax_lower_bound 4
    (Kernel.deterministic sampleMean4 (measurable_of_countable _))).2
  have hs : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine le_trans (le_of_eq ?_) h
  rw [hs]
  norm_num

end MathlibExtTest.Probability.Statistics.BernoulliMinimax
