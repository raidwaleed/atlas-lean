/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Moments.FourthCumulant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the fourth-order cumulant and the standardized excess kurtosis

* The Gaussian law `N(2, 3)` has fourth-order cumulant `0`.
* For the standard Gaussian law `N(0, 1)`, which has mean `0` and variance `1`, the two results
  together give the fourth moment `E[Y⁴] = 3` of the identity `Y`.
* The variance hypothesis cannot be dropped from
  `fourthCumulant_eq_and_standardizedExcessKurtosis_eq`: `N(0, 2)` has mean `0` and variance `2`,
  fourth-order cumulant `0` and fourth moment `12`, so `κ₄ ≠ E[Y⁴] - 3` there.
* The symmetric `±1` law, with mean `0` and variance `1`, has `κ₄ = γ₂ = -2 < 0`: it is
  sub-Gaussian.
* A constant real random variable under the Dirac mass at `0` on `ℝ` has variance `0`; its
  fourth-order cumulant is `0`, and its standardized excess kurtosis is `0` by Lean's division by
  zero.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.Moments.FourthCumulant

/-- The Gaussian law `N(2, 3)` is mesokurtic. -/
example : fourthCumulant id (gaussianReal 2 3) = 0 :=
  fourthCumulant_id_gaussianReal 2 3

/-- Under `N(0, 1)`, which has mean `0` and variance `1`, the fourth moment is `3`. -/
example : moment id 4 (gaussianReal 0 1) = 3 := by
  have h := (fourthCumulant_eq_and_standardizedExcessKurtosis_eq (Y := id)
    (P := gaussianReal 0 1) integral_id_gaussianReal (by simp [variance_id_gaussianReal])).1
  rw [fourthCumulant_id_gaussianReal] at h
  linarith

/-- Without `Var(Y) = 1` the identity fails: `N(0, 2)` has mean `0`, variance `2` and fourth-order
cumulant `0`, but fourth moment `3 · 2² = 12`, so `κ₄ ≠ E[Y⁴] - 3`. -/
example : ∫ x, x ∂(gaussianReal 0 2) = 0 ∧ variance id (gaussianReal 0 2) = 2 ∧
    fourthCumulant id (gaussianReal 0 2) ≠ moment id 4 (gaussianReal 0 2) - 3 := by
  have h4 : moment id 4 (gaussianReal 0 2) = 12 := by
    rw [moment, show ((id : ℝ → ℝ) ^ 4) = fun x : ℝ => x ^ 4 from rfl,
      StatMech.SLE.integral_pow_four_gaussianReal]
    norm_num
  refine ⟨integral_id_gaussianReal, by simp [variance_id_gaussianReal], ?_⟩
  rw [fourthCumulant_id_gaussianReal, h4]
  norm_num

/-- The symmetric `±1` law. -/
noncomputable def signLaw : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))

private lemma integral_signLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂signLaw = (f 1 + f (-1)) / 2 := by
  rw [signLaw, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

/-- The symmetric `±1` law has mean `0` and variance `1`, and `κ₄ = γ₂ = 1 - 3 = -2 < 0`. -/
example : fourthCumulant id signLaw = -2 ∧ standardizedExcessKurtosis id signLaw = -2 ∧
    fourthCumulant id signLaw < 0 := by
  have hmean : signLaw[id] = 0 := by rw [integral_signLaw]; norm_num
  have hvar : variance id signLaw = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable, integral_signLaw, hmean]; norm_num
  have h4 : moment id 4 signLaw = 1 := by
    rw [moment, show ((id : ℝ → ℝ) ^ 4) = fun x : ℝ => x ^ 4 from rfl, integral_signLaw]
    norm_num
  obtain ⟨h1, h2⟩ := fourthCumulant_eq_and_standardizedExcessKurtosis_eq hmean hvar
  rw [h4] at h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- A constant under the Dirac mass at `0` on `ℝ` has variance `0`, fourth-order cumulant `0`, and
standardized excess kurtosis `0` by Lean's convention `x / 0 = 0`. -/
example (c : ℝ) : variance (fun _ : ℝ => c) (Measure.dirac 0) = 0 ∧
    fourthCumulant (fun _ : ℝ => c) (Measure.dirac 0) = 0 ∧
    standardizedExcessKurtosis (fun _ : ℝ => c) (Measure.dirac 0) = 0 := by
  have hv : variance (fun _ : ℝ => c) (Measure.dirac 0) = 0 := by
    simp [variance_eq_integral measurable_const.aemeasurable]
  refine ⟨hv, ?_, ?_⟩
  · simp [fourthCumulant, centralMoment, hv]
  · simp [standardizedExcessKurtosis, hv]

end MathlibExtTest.Probability.Moments.FourthCumulant
