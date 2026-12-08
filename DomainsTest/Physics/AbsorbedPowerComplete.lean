/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.AbsorbedPowerComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.AbsorbedPowerComplete`

Positive test on an exact rational-radical oscillator (`m = 1`, `ω₀ = 2`, `γ = 3`, `F₀ = 2`,
where `√(γ² + 4ω₀²) = 5`, `ωMinus = 1`, `ωPlus = 4`, `P ω₀ = 2/3`), plus a genuine negative
boundary test showing unique resonance maximality fails when `F₀ ≠ 0` is dropped (`F₀ = 0`).
-/

namespace DomainsTest.Physics.AbsorbedPowerComplete

open WantedExt.Physics

/-- Positive test (`m = 1, ω₀ = 2, γ = 3, F₀ = 2`): resonance peak `P 2 = 2/3`, exact
half-power frequencies `ωMinus = 1` and `ωPlus = 4`, width `4 - 1 = 3`, and `1/Q = 3/2`. -/
example :
    let P : ℝ → ℝ := fun ω =>
      (2 : ℝ) ^ 2 / (2 * 1) * (3 * ω ^ 2) / ((2 ^ 2 - ω ^ 2) ^ 2 + 3 ^ 2 * ω ^ 2)
    P 2 = 2 / 3 ∧ P 1 = 1 / 3 ∧ P 4 = 1 / 3 ∧
      (Real.sqrt ((3 : ℝ) ^ 2 + 4 * 2 ^ 2) - 3) / 2 = 1 ∧
      (Real.sqrt ((3 : ℝ) ^ 2 + 4 * 2 ^ 2) + 3) / 2 = 4 := by
  intro P
  have h := dampedOscillator_absorbedPower 1 2 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsq : Real.sqrt ((3 : ℝ) ^ 2 + 4 * 2 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 * 2 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hP2 : P 2 = 2 / 3 := by
    have h2 : P 2 = (2 : ℝ) ^ 2 / (2 * 1 * 3) := h.2.1
    rw [h2]; norm_num
  have hωM : (Real.sqrt ((3 : ℝ) ^ 2 + 4 * 2 ^ 2) - 3) / 2 = 1 := by
    rw [hsq]; norm_num
  have hωP : (Real.sqrt ((3 : ℝ) ^ 2 + 4 * 2 ^ 2) + 3) / 2 = 4 := by
    rw [hsq]; norm_num
  have hP1 : P 1 = 1 / 3 := by
    have hhalf := (h.2.2.2.2.2.1 1 (by norm_num)).mpr (Or.inl hωM.symm)
    linarith [hP2]
  have hP4 : P 4 = 1 / 3 := by
    have hhalf := (h.2.2.2.2.2.1 4 (by norm_num)).mpr (Or.inr hωP.symm)
    linarith [hP2]
  exact ⟨hP2, hP1, hP4, hωM, hωP⟩

/-- Genuine negative boundary test: dropping `F₀ ≠ 0` (`F₀ = 0`, `m = 1, ω₀ = 2, γ = 3`)
satisfies `0 < m`, `0 < ω₀`, `0 < γ`, yet `P 1 = P 2 = 0` with `1 ≠ 2`, refuting the
uniqueness of the maximum `∀ ω > 0, P ω = P ω₀ ↔ ω = ω₀`. -/
example :
    let P : ℝ → ℝ := fun ω =>
      (0 : ℝ) ^ 2 / (2 * 1) * (3 * ω ^ 2) / ((2 ^ 2 - ω ^ 2) ^ 2 + 3 ^ 2 * ω ^ 2)
    ¬ (∀ ω : ℝ, 0 < ω → (P ω = P 2 ↔ ω = 2)) := by
  intro P h
  have h1 := (h 1 (by norm_num)).mp (by dsimp [P]; norm_num)
  norm_num at h1

end DomainsTest.Physics.AbsorbedPowerComplete
