/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShiftedGaussianTotalVariationComplete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance
open WantedExt.Probability.ShiftedGaussianTotalVariationWanted

namespace MathlibExtTest.Probability.ShiftedGaussianTotalVariationComplete

/-- Positive nonzero test: for `σ = 1` and `h = 2`, the TV distance between `N(0, 1)` and
`N(2, 1)` equals `2Φ(1) - 1 > 0`, `tvDist = 4Φ(1) - 2`, and the supremum is attained at
`[1, ∞)`. -/
example :
    totalVariationDist (gaussianReal 0 1) (gaussianReal 2 1) =
      2 * cdf (gaussianReal 0 1) 1 - 1 ∧
    tvDist (gaussianReal 0 1) (gaussianReal 2 1) =
      4 * cdf (gaussianReal 0 1) 1 - 2 ∧
    |((gaussianReal 0 1) (Set.Ici 1)).toReal -
      ((gaussianReal 2 1) (Set.Ici 1)).toReal| =
      totalVariationDist (gaussianReal 0 1) (gaussianReal 2 1) ∧
    0 < totalVariationDist (gaussianReal 0 1) (gaussianReal 2 1) := by
  have h := totalVariationDist_gaussianReal_shift 1 2 (by norm_num)
  have h1 : ((1 : ℝ) ^ 2).toNNReal = 1 := by norm_num
  have h2 : |(2 : ℝ)| / (2 * 1) = 1 := by norm_num
  have h3 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, h3] at h
  have hpos : 0 < totalVariationDist (gaussianReal 0 1) (gaussianReal 2 1) := by
    refine lt_of_le_of_ne totalVariationDist_nonneg fun h0 => ?_
    have heq : gaussianReal 0 1 = gaussianReal 2 1 :=
      (totalVariationDist_eq_zero_iff).mp h0.symm
    have hmean := congr_arg (fun μ => ∫ x, x ∂μ) heq
    simp [integral_id_gaussianReal] at hmean
  exact ⟨h.1, h.2.1, h.2.2 (by norm_num), hpos⟩

/-- Positive negative-shift test: for `σ = 2` and `h = -4`, `|-4| / (2 * 2) = 1`. -/
example :
    totalVariationDist (gaussianReal 0 (4 : NNReal)) (gaussianReal (-4) (4 : NNReal)) =
      2 * cdf (gaussianReal 0 1) 1 - 1 := by
  have h := (totalVariationDist_gaussianReal_shift 2 (-4) (by norm_num)).1
  have h1 : ((2 : ℝ) ^ 2).toNNReal = (4 : NNReal) := by
    ext; norm_num
  have h2 : |(-4 : ℝ)| / (2 * 2) = 1 := by norm_num
  rwa [h1, h2] at h

/-- Genuine negative boundary test: dropping ONLY `0 < σ` (setting `σ = 0`, `h = 1`) makes the
formula fail: `N(0, 0) = δ_0` and `N(1, 0) = δ_1` have `TV = 1`, whereas
`2Φ(|1| / (2 * 0)) - 1 = 2Φ(0) - 1 = 0 ≠ 1`. -/
example :
    totalVariationDist (gaussianReal 0 ((0 : ℝ) ^ 2).toNNReal)
      (gaussianReal 1 ((0 : ℝ) ^ 2).toNNReal) ≠
      2 * cdf (gaussianReal 0 1) (|(1 : ℝ)| / (2 * 0)) - 1 := by
  have h0 : ((0 : ℝ) ^ 2).toNNReal = 0 := by norm_num
  have hdiv : |(1 : ℝ)| / (2 * 0) = 0 := by norm_num
  simp only [h0, hdiv, gaussianReal_zero_var, totalVariationDist_dirac]
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  simp only [hne, ↓reduceIte]
  have hcdf0 : 2 * cdf (gaussianReal 0 1) 0 - 1 = 0 := by
    have h := (totalVariationDist_gaussianReal_shift 1 0 (by norm_num)).1
    have h1 : ((1 : ℝ) ^ 2).toNNReal = 1 := by norm_num
    have h2 : |(0 : ℝ)| / (2 * 1) = 0 := by norm_num
    simp only [h1, h2, totalVariationDist_self] at h
    linarith
  rw [hcdf0]
  norm_num

end MathlibExtTest.Probability.ShiftedGaussianTotalVariationComplete
