/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.BrewsterAngleComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.BrewsterAngleComplete

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
open WantedExt.Physics

/-- Positive nonzero test at Brewster's angle: for `n₁ = 1`, `n₂ = √3`, `θ₁ = π / 3`, and
`θ₂ = π / 6`, Snell's law holds, `r_s ≠ 0`, `r_p = 0`, `tan θ₁ = √3 / 1`, and
`θ₁ + θ₂ = π / 2`. -/
theorem test_brewster_angle_sqrt_three :
    let n₁ : ℝ := 1
    let n₂ : ℝ := Real.sqrt 3
    let θ₁ : ℝ := Real.pi / 3
    let θ₂ : ℝ := Real.pi / 6
    let r_s : ℝ := (n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) /
      (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂)
    let r_p : ℝ := (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) /
      (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂)
    r_s ≠ 0 ∧ r_p = 0 ∧ Real.tan θ₁ = n₂ / n₁ ∧ θ₁ + θ₂ = Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (1 : ℝ) ≠ Real.sqrt 3 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num at hsq
  have hsnell : snell 1 (Real.sqrt 3) (Real.pi / 3) (Real.pi / 6) := by
    unfold snell
    rw [Real.sin_pi_div_three, Real.sin_pi_div_six]
    ring
  have htrans : (1 : ℝ) * Real.sin (Real.pi / 3) < Real.sqrt 3 := by
    rw [Real.sin_pi_div_three]
    linarith
  have hmain := brewsterAngle_fresnelReflection (by norm_num) hsqrt3 hne
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsnell htrans
  have hsum : Real.pi / 3 + Real.pi / 6 = Real.pi / 2 := by ring
  have htan : Real.tan (Real.pi / 3) = Real.sqrt 3 / 1 := hmain.2.2.1.mpr hsum
  have hrp : (Real.sqrt 3 * Real.cos (Real.pi / 3) - 1 * Real.cos (Real.pi / 6)) /
      (Real.sqrt 3 * Real.cos (Real.pi / 3) + 1 * Real.cos (Real.pi / 6)) = 0 :=
    hmain.2.1.mpr htan
  exact ⟨hmain.1, hrp, htan, hsum⟩

/-- Positive nonzero test at normal incidence (`n₁ = 1`, `n₂ = 3 / 2`, `θ₁ = θ₂ = 0`): both
reflectances equal `fresnelR 1 (3 / 2) ^ 2 = 1 / 25`. -/
theorem test_normal_incidence_reflectance :
    let n₁ : ℝ := 1
    let n₂ : ℝ := 3 / 2
    let r_s : ℝ := (n₁ * Real.cos 0 - n₂ * Real.cos 0) /
      (n₁ * Real.cos 0 + n₂ * Real.cos 0)
    let r_p : ℝ := (n₂ * Real.cos 0 - n₁ * Real.cos 0) /
      (n₂ * Real.cos 0 + n₁ * Real.cos 0)
    r_s ^ 2 = 1 / 25 ∧ r_p ^ 2 = 1 / 25 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsnell : snell 1 (3 / 2) 0 0 := by simp [snell]
  have htrans : (1 : ℝ) * Real.sin 0 < 3 / 2 := by norm_num
  have hmain := brewsterAngle_fresnelReflection (by norm_num) (by norm_num) (by norm_num)
    ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ hsnell htrans
  have h0 := hmain.2.2.2 rfl
  have hf : fresnelR 1 (3 / 2) ^ 2 = 1 / 25 := by
    unfold fresnelR
    norm_num
  exact ⟨h0.1.trans hf, h0.2.trans hf⟩

/-- Genuine negative boundary test: dropping `n₁ ≠ n₂` (`n₁ = n₂ = 3 / 2`, `θ₁ = θ₂ = π / 4`)
preserves positivity, angle bounds, Snell's law, and no total internal reflection, yet the
perpendicular Fresnel coefficient `r_s` vanishes (violating `r_s ≠ 0`). -/
theorem test_equal_indices_fails_rs_nonzero :
    let n : ℝ := 3 / 2
    let θ : ℝ := Real.pi / 4
    0 < n ∧ θ ∈ Set.Ico 0 (Real.pi / 2) ∧ snell n n θ θ ∧ n * Real.sin θ < n ∧
      (n * Real.cos θ - n * Real.cos θ) / (n * Real.cos θ + n * Real.cos θ) = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by norm_num, ⟨by linarith, by linarith⟩, rfl, ?_, by ring⟩
  rw [Real.sin_pi_div_four]
  have hsq2 : Real.sqrt 2 < 2 := by
    have h2 : (Real.sqrt 2) ^ 2 < 2 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

end DomainsTest.Physics.BrewsterAngleComplete
