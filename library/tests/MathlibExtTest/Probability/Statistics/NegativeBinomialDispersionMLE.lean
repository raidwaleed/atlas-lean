/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.NegativeBinomialDispersionMLE
import Mathlib.Tactic.NormNum

/-!
# Tests for maximum-likelihood estimation of the negative binomial dispersion parameter

* The sample `(0, 1, 5)` has mean `2` and variance `7`, so it is overdispersed, with moment
  estimate `4 / 5` of the shape.
* The sample `(1, 2, 3)` has mean `2` and divisor-`n` variance `2 / 3`, so it is underdispersed
  and its estimate of the dispersion parameter is the boundary `0`, that is, an infinite shape;
  so is the sample `(0, 2)`, whose divisor-`n` variance equals its mean `1`.
* One observation `1` has log-likelihood `log (1 / 4)` at `α = 1`, the geometric law with mean `1`.
* The shape estimate inverts the dispersion estimate; the Wald interval for `α` contains the
  estimate, and the interval for `k` reaches `∞` when the lower `α`-endpoint is negative.
* The delta-method variance at `α̂ = 1 / 2` and `σ = 1` is `16`.
-/

open Finset ProbabilityTheory MathlibExt.Probability.Statistics.NegativeBinomialDispersionMLE

private lemma two_le_card_three : 2 ≤ (univ : Finset (Fin 3)).card := by simp

/-- The sample `(0, 1, 5)` has mean `2`. -/
example : sampleMean univ ![0, 1, 5] univ_nonempty = 2 := by
  norm_num [sampleMean, Fin.sum_univ_three]

private lemma variance_015 : sampleVariance univ ![0, 1, 5] two_le_card_three = 7 := by
  norm_num [sampleVariance, sampleMean, Fin.sum_univ_three]

/-- The sample `(0, 1, 5)` has variance `7`. -/
example : sampleVariance univ ![0, 1, 5] two_le_card_three = 7 := variance_015

/-- Its moment estimate of the shape is `2 ^ 2 / (7 - 2) = 4 / 5`. -/
example : momentEstimator univ ![0, 1, 5] two_le_card_three
    (by rw [variance_015]; norm_num [sampleMean, Fin.sum_univ_three]) = 4 / 5 := by
  norm_num [momentEstimator, variance_015, sampleMean, Fin.sum_univ_three]

/-- The sample `(1, 2, 3)` is underdispersed (divisor-`n` variance `2 / 3` below mean `2`), so its
estimate of the dispersion parameter is the boundary `0`. -/
example : IsDispersionMLE univ ![1, 2, 3] ⟨0, mem_univ _, by simp⟩ 0 := by
  left
  norm_num [sampleMean, Fin.sum_univ_three]

/-- The sample `(0, 2)` has divisor-`n` variance equal to its mean `1`, so its estimate of the
dispersion parameter is the boundary `0`. -/
example : IsDispersionMLE univ ![0, 2] ⟨1, mem_univ _, by simp⟩ 0 := by
  left
  norm_num [sampleMean, Fin.sum_univ_two]

/-- The boundary estimate `α̂ = 0` gives the infinite shape. -/
example : shapeEstimate 0 le_rfl = ⊤ := by
  simp [shapeEstimate]

/-- The estimate `α̂ = 1 / 2` gives the shape `2`. -/
example : shapeEstimate (1 / 2) (by norm_num) = 2 := by
  rw [shapeEstimate, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- One observation `1` has log-likelihood `log (1 / 4)` at `α = 1`, the geometric law with
mean `1`. -/
example : dispersionLogLik {0} (fun _ : Fin 1 => 1) ⟨0, mem_singleton_self _, by simp⟩ 1 =
    Real.log (1 / 4) := by
  norm_num [dispersionLogLik,
    MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE.nbLikelihood, sampleMean,
    negBinomialReal]

/-- The Wald interval for `α` contains the estimate when `z ≥ 0`. -/
example (αhat σ q z : ℝ) (hα : 0 ≤ αhat) (hq : 0 < q ∧ q < 1 / 2)
    (hz : cdf (gaussianReal 0 1) z = 1 - q) (hσ : 0 ≤ σ) (hz0 : 0 ≤ z) :
    αhat ∈ dispersionWaldInterval αhat σ q z hα hq hz hσ := by
  rw [dispersionWaldInterval,
    MathlibExt.Probability.Statistics.ProcessInference.mem_waldInterval_iff]
  simpa using mul_nonneg hz0 hσ

/-- The interval for `k` reaches `∞` when the lower endpoint for `α` is negative. -/
example (αhat σ q z : ℝ) (hα : 0 ≤ αhat) (hq : 0 < q ∧ q < 1 / 2)
    (hz : cdf (gaussianReal 0 1) z = 1 - q) (hσ : 0 ≤ σ) (h : αhat - z * σ < 0) :
    ⊤ ∈ shapeWaldInterval αhat σ q z hα hq hz hσ := by
  refine ⟨le_top, ?_⟩
  rw [ENNReal.ofReal_of_nonpos h.le]
  simp

/-- The delta-method variance at `α̂ = 1 / 2` and `σ = 1` is `16`. -/
example : shapeDeltaVariance (1 / 2) 1 (by norm_num) = 16 := by
  norm_num [shapeDeltaVariance]
