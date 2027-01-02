/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.KnownGramAggregation
import Mathlib.Tactic.NormNum

/-!
# Tests for linear aggregation with a known Gram matrix

* With $d = 1$, the predictor $X = 1$ and a response $Y = \pm 1$ of a fair sign, the Gram matrix is
  the $1 \times 1$ identity, the conditional second moment of $Y$ is $1$, and the expected excess
  risk of the projection estimate over $n$ observations is at most $1/n$.
* The projection estimate with the identity as Gram matrix on the sample $(1, 3), (1, 1)$ is the
  mean response $2$.

The first example assumes $n \ge 1$ and observations, independent under a probability measure and
each with the law of $(1, \pm 1)$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.KnownGramAggregationTests

open MeasureTheory ProbabilityTheory Matrix CSLibExt.MachineLearning.GeneralizationBounds
open MathlibExt.Probability.Statistics.LinearModel (popGram)
open scoped ENNReal

-- The law of `(1, ±1)` with a fair sign.
private noncomputable def signs : Measure ((Fin 1 → ℝ) × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((fun _ ↦ 1), 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac ((fun _ ↦ 1), -1)

-- The law of `(1, ±1)` is a probability measure.
private instance : IsProbabilityMeasure signs :=
  ⟨by simp [signs, ENNReal.inv_two_add_inv_two]⟩

-- The integral of a function under the law of `(1, ±1)`.
private theorem integral_signs (f : (Fin 1 → ℝ) × ℝ → ℝ) :
    ∫ p, f p ∂signs = 1 / 2 * f ((fun _ ↦ 1), 1) + 1 / 2 * f ((fun _ ↦ 1), -1) := by
  have hi : ∀ a, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [signs, integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

-- The Gram matrix of the law of `(1, ±1)` is the identity.
private theorem popGram_signs : popGram Prod.fst signs = 1 := by
  ext k l
  rw [Subsingleton.elim k 0, Subsingleton.elim l 0, popGram, of_apply, integral_signs]
  norm_num

/-- With $d = 1$, $X = 1$ and $Y = \pm 1$ of a fair sign, the expected excess risk of the projection
estimate over $n \ge 1$ observations is at most $1/n$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    [NeZero n] {Z : Fin n → Ω → (Fin 1 → ℝ) × ℝ} (hZm : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hlaw : ∀ i, P.map (Z i) = signs) :
    ∫ ω, risk squaredLoss signs
        (fun x ↦ knownGramEstimate (popGram Prod.fst signs) (fun i ↦ Z i ω) ⬝ᵥ x) ∂P -
      ⨅ w : Fin 1 → ℝ, risk squaredLoss signs (fun x ↦ w ⬝ᵥ x) ≤ 1 ^ 2 * 1 / n := by
  have hX : ∀ k, MemLp (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 k) 2 signs := fun k ↦
    ((memLp_dirac (by simp)).smul_measure (by simp)).add_measure
      ((memLp_dirac (by simp)).smul_measure (by simp))
  have hG : IsUnit (popGram Prod.fst signs).det := by simp [popGram_signs]
  have hY : ∀ g : (Fin 1 → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂signs ≤
        ENNReal.ofReal (1 ^ 2) * ∫⁻ p, g p.1 ∂signs := fun g _ ↦ by
    simp [signs, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  have h := integral_risk_knownGramEstimate_sub_iInf_le hZm hind hlaw hX hG hY
  simpa using h

/-- With the identity as Gram matrix, the projection estimate on the sample $(1, 3), (1, 1)$ is the
mean response $2$. -/
example : knownGramEstimate (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ![((fun _ ↦ 1), 3), ((fun _ ↦ 1), 1)] = fun _ ↦ 2 := by
  funext k
  simp [knownGramEstimate, Fin.sum_univ_two]
  norm_num

end CSLibExtTest.MachineLearning.GeneralizationBounds.KnownGramAggregationTests
