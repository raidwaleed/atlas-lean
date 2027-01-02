/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.KnownGramAggregationOracle
import Mathlib.Tactic.NormNum

/-!
# Tests for linear aggregation with a known Gram matrix as an aggregation problem

* With $d = 1$, the predictor $X = 1$ and the response $Y = 0$, the Gram matrix is the
  $1 \times 1$ identity and the conditional second moment of $Y$ is $0$, so the excess risk over
  the oracle of the projection estimate from $n$ observations is at most $0$.

The example assumes $n \ge 1$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.KnownGramAggregationOracleTests

open MeasureTheory Matrix CSLibExt.MachineLearning.GeneralizationBounds
open MathlibExt.Probability.Statistics.LinearModel (popGram)
open scoped ENNReal

/-- With $d = 1$, $X = 1$ and $Y = 0$, the excess risk over the oracle of linear aggregation of the
projection estimate from $n \ge 1$ observations is at most $0$. -/
example {n : ℕ} [NeZero n] :
    excessRiskOverOracle (Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ)))
      (fun k (x : Fin 1 → ℝ) ↦ x k) (linearWeights 1)
      (fun S : Fin n → (Fin 1 → ℝ) × ℝ ↦ fun x ↦
        knownGramEstimate
          (popGram Prod.fst (Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ)))) S ⬝ᵥ
          x) ≤ 0 := by
  have hX : ∀ k, MemLp (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 k) 2
      (Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ))) := fun k ↦ memLp_dirac (by simp)
  have hgram : popGram Prod.fst (Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ))) = 1 := by
    ext k l
    rw [Subsingleton.elim k 0, Subsingleton.elim l 0, popGram, of_apply, integral_dirac]
    simp
  have hG : IsUnit (popGram Prod.fst (Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ)))).det := by
    simp [hgram]
  have hY : ∀ g : (Fin 1 → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1
        ∂(Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ))) ≤
      ENNReal.ofReal (0 ^ 2) * ∫⁻ p, g p.1
        ∂(Measure.dirac (((fun _ ↦ 1) : Fin 1 → ℝ), (0 : ℝ))) :=
    fun g _ ↦ by simp [lintegral_dirac]
  have h := excessRiskOverOracle_knownGramEstimate_le (n := n) hX hG hY
  simpa using h

end CSLibExtTest.MachineLearning.GeneralizationBounds.KnownGramAggregationOracleTests
