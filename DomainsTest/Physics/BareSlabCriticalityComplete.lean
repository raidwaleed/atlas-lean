/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.BareSlabCriticalityComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace WantedExt.Physics.Test

open Set Real

/-- Nonzero positive test: for `a = π`, `D = 2`, `sa = 1`, and critical `kinf = 3`,
`φ(x) = 4 * cos x` is a valid flux and any flux has the form `A * cos x` with `A > 0`. -/
example :
    let IsFlux : (ℝ → ℝ) → Prop := fun φ =>
      ContinuousOn φ (Icc (-π / 2) (π / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-π / 2) (π / 2)) ∧
        (∀ x ∈ Ioo (-π / 2) (π / 2),
          (2 : ℝ) * deriv (deriv φ) x - 1 * φ x + 3 * 1 * φ x = 0) ∧
        φ (-π / 2) = 0 ∧ φ (π / 2) = 0 ∧ (∀ x ∈ Icc (-π / 2) (π / 2), 0 ≤ φ x) ∧
        ∃ x ∈ Icc (-π / 2) (π / 2), φ x ≠ 0
    IsFlux (fun x => 4 * cos (π * x / π)) ∧
    (∀ φ, IsFlux φ → ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-π / 2) (π / 2), φ x = A * cos x) := by
  have h := bareSlab_criticality (a := π) (D := 2) (sa := 1) (kinf := 3)
    pi_pos (by norm_num) (by norm_num) (by norm_num)
  have hcrit : (3 : ℝ) = 1 + 2 / 1 * (π / π) ^ 2 := by
    rw [div_self pi_ne_zero]; norm_num
  refine ⟨h.2.2 hcrit 4 (by norm_num), fun φ hφ => ?_⟩
  obtain ⟨A, hA, hform⟩ := h.2.1 φ hφ
  refine ⟨A, hA, fun x hx => ?_⟩
  rw [hform x hx, mul_div_cancel_left₀ x pi_ne_zero]

/-- Negative boundary test 1 (subcritical): with `a = π`, `D = 2`, `sa = 1`, and `kinf = 1`
(violating only `kinf = 1 + D / sa * (π / a) ^ 2 = 3`), no flux exists. -/
example :
    ¬ ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Icc (-π / 2) (π / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-π / 2) (π / 2)) ∧
        (∀ x ∈ Ioo (-π / 2) (π / 2),
          (2 : ℝ) * deriv (deriv φ) x - 1 * φ x + 1 * 1 * φ x = 0) ∧
        φ (-π / 2) = 0 ∧ φ (π / 2) = 0 ∧ (∀ x ∈ Icc (-π / 2) (π / 2), 0 ≤ φ x) ∧
        ∃ x ∈ Icc (-π / 2) (π / 2), φ x ≠ 0 := by
  have h := bareSlab_criticality (a := π) (D := 2) (sa := 1) (kinf := 1)
    pi_pos (by norm_num) (by norm_num) (by norm_num)
  intro hex
  have hcrit := h.1.mp hex
  rw [div_self pi_ne_zero] at hcrit
  norm_num at hcrit

/-- Negative boundary test 2 (dropping nonnegativity): for `a = π`, `D = 2`, `sa = 1`, and
supercritical `kinf = 19 ≠ 3`, the third harmonic `φ(x) = cos (3 * x)` satisfies every flux
condition except `0 ≤ φ`, showing that nonnegativity is essential to force `kinf = 3`. -/
example :
    let φ : ℝ → ℝ := fun x => cos (3 * x)
    ContinuousOn φ (Icc (-π / 2) (π / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-π / 2) (π / 2)) ∧
      (∀ x ∈ Ioo (-π / 2) (π / 2),
        (2 : ℝ) * deriv (deriv φ) x - 1 * φ x + 19 * 1 * φ x = 0) ∧
      φ (-π / 2) = 0 ∧ φ (π / 2) = 0 ∧ (∃ x ∈ Icc (-π / 2) (π / 2), φ x ≠ 0) ∧
      (π / 3 ∈ Icc (-π / 2) (π / 2) ∧ φ (π / 3) < 0) ∧
      (19 : ℝ) ≠ 1 + 2 / 1 * (π / π) ^ 2 := by
  intro φ
  have hderiv1 : deriv φ = fun x => -3 * sin (3 * x) := by
    ext x
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    have h2 : HasDerivAt φ (-sin (3 * x) * 3) x :=
      (Real.hasDerivAt_cos (3 * x)).comp x h1
    rw [h2.deriv]; ring
  have hode : ∀ x ∈ Ioo (-π / 2) (π / 2),
      (2 : ℝ) * deriv (deriv φ) x - 1 * φ x + 19 * 1 * φ x = 0 := by
    intro x _
    rw [hderiv1]
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => sin (3 * t)) (cos (3 * x) * 3) x :=
      (Real.hasDerivAt_sin (3 * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -3 * sin (3 * t)) (-3 * (cos (3 * x) * 3)) x :=
      h2.const_mul (-3)
    rw [h3.deriv]
    simp only [φ]
    ring
  refine ⟨(continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn,
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn,
    hode, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [φ]
    have : 3 * (-π / 2) = -(π / 2 + π) := by ring
    rw [this, cos_neg, cos_add_pi, cos_pi_div_two, neg_zero]
  · simp only [φ]
    have : 3 * (π / 2) = π / 2 + π := by ring
    rw [this, cos_add_pi, cos_pi_div_two, neg_zero]
  · refine ⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    simp [φ]
  · refine ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    simp only [φ]
    have : 3 * (π / 3) = π := by ring
    rw [this, cos_pi]
    norm_num
  · rw [div_self pi_ne_zero]; norm_num

end WantedExt.Physics.Test
