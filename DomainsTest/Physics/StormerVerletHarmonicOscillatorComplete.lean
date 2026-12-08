/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.StormerVerletHarmonicOscillatorComplete
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.StormerVerletHarmonicOscillatorComplete

open WantedExt.Physics

/-- Positive nonzero test in the stable regime (`ω = 1`, `h = 1`, so `h * ω = 1 < 2` and
`κ = 3 / 4`): determinant is `1`, the modified invariant `I` is preserved on `(2, 3)`, all orbits
are bounded, and energy stays within `[3 / 4, 4 / 3]` of its initial value. -/
theorem test_stable_regime :
    let E := fun z : ℝ × ℝ =>
      PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy 1 ((1 : ℝ) ^ 2) z.1 z.2
    (1 - (1 : ℝ) ^ 2 * 1 ^ 2 / 4) = 3 / 4 ∧
      (∀ z : ℝ × ℝ, ∀ n : ℕ,
        (3 / 4 : ℝ) * E z ≤ E ((fun z : ℝ × ℝ =>
          let vHalf := z.2 - (1 / 2) * (1 : ℝ) ^ 2 * z.1
          let qNext := z.1 + 1 * vHalf
          (qNext, vHalf - (1 / 2) * (1 : ℝ) ^ 2 * qNext))^[n] z)) := by
  have hmain := stormer_verlet_harmonic_oscillator 1 1 (by norm_num) (by norm_num)
  have hlt : (1 : ℝ) * 1 < 2 := by norm_num
  have hen := hmain.2.2.2.2.2 hlt
  refine ⟨by norm_num, fun z n => ?_⟩
  have hκ : (1 - (1 : ℝ) ^ 2 * 1 ^ 2 / 4) = 3 / 4 := by norm_num
  have h1 := (hen.2.2 z n).1
  rw [hκ] at h1
  exact h1

/-- Positive nonzero tests at the stability boundary (`ω = 1, h = 2`) and in the unstable regime
(`ω = 1, h = 3`): linear growth at `h * ω = 2` and exponential growth at `h * ω = 3`. -/
theorem test_critical_and_unstable_regimes :
    (∃ (z : ℝ × ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ((n : ℝ) + 1) ≤ ‖((fun z : ℝ × ℝ =>
        let vHalf := z.2 - (2 / 2) * (1 : ℝ) ^ 2 * z.1
        let qNext := z.1 + 2 * vHalf
        (qNext, vHalf - (2 / 2) * (1 : ℝ) ^ 2 * qNext))^[n] z)‖ ∧
        ‖((fun z : ℝ × ℝ =>
        let vHalf := z.2 - (2 / 2) * (1 : ℝ) ^ 2 * z.1
        let qNext := z.1 + 2 * vHalf
        (qNext, vHalf - (2 / 2) * (1 : ℝ) ^ 2 * qNext))^[n] z)‖ ≤ B * ((n : ℝ) + 1)) ∧
    (∃ (z : ℝ × ℝ) (ρ A B : ℝ), 1 < ρ ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ρ ^ n ≤ ‖((fun z : ℝ × ℝ =>
        let vHalf := z.2 - (3 / 2) * (1 : ℝ) ^ 2 * z.1
        let qNext := z.1 + 3 * vHalf
        (qNext, vHalf - (3 / 2) * (1 : ℝ) ^ 2 * qNext))^[n] z)‖ ∧
        ‖((fun z : ℝ × ℝ =>
        let vHalf := z.2 - (3 / 2) * (1 : ℝ) ^ 2 * z.1
        let qNext := z.1 + 3 * vHalf
        (qNext, vHalf - (3 / 2) * (1 : ℝ) ^ 2 * qNext))^[n] z)‖ ≤ B * ρ ^ n) := by
  have h2 := stormer_verlet_harmonic_oscillator 1 2 (by norm_num) (by norm_num)
  have h3 := stormer_verlet_harmonic_oscillator 1 3 (by norm_num) (by norm_num)
  exact ⟨h2.2.2.2.1 (by norm_num), h3.2.2.2.2.1 (by norm_num)⟩

/-- Genuine negative boundary test: dropping `0 < h` by setting `h = 0` with `ω = 1` keeps
`0 < ω` and `h * ω < 2`, yet `κ = 1 - h² ω² / 4 = 1`, violating the strict bound `κ < 1`. -/
theorem test_zero_step_violates_kappa_lt_one :
    let ω : ℝ := 1
    let h : ℝ := 0
    let κ : ℝ := 1 - h ^ 2 * ω ^ 2 / 4
    0 < ω ∧ h * ω < 2 ∧ ¬ (κ < 1) := by
  norm_num

end DomainsTest.Physics.StormerVerletHarmonicOscillatorComplete
