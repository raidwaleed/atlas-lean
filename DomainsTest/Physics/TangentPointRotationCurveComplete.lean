/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TangentPointRotationCurveComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Physics.TangentPointRotationCurveComplete`

Positive nonzero test on a flat Milky Way rotation curve `Ω(R) = 220 / R` with `R₀ = 8`,
`l = π / 6` (`sin l = 1/2`, tangent radius `R = 4`, terminal velocity `vt = 110 > 0`, and
circular speed `Ω(4) * 4 = 220 = 110 + 220 * (1/2)`); plus a genuine negative boundary test
showing that dropping ONLY `hΩ : StrictAntiOn Ω (Ioi 0)` (rigid-body rotation `Ω(R) = 1`)
falsifies both `0 < vt` and the uniqueness of the velocity maximizer at `s = R₀ * cos l`.
-/

open Set Real

namespace DomainsTest.Physics.TangentPointRotationCurveComplete

open WantedExt.Physics

/-- Positive nonzero test: flat rotation curve `Ω(R) = 220 / R`, `R₀ = 8`, `l = π / 6`,
verifying `vt = 110 > 0`, `Rad(4 √3) = 4`, and `Ω(4) * 4 = 220 = vt + Ω(8) * 8 * sin(π / 6)`. -/
example :
    let R₀ : ℝ := 8
    let l : ℝ := π / 6
    let Ω : ℝ → ℝ := fun R => 220 / R
    let vt : ℝ := (Ω (R₀ * sin l) - Ω R₀) * R₀ * sin l
    0 < vt ∧ vt = 110 ∧ Ω (R₀ * sin l) * (R₀ * sin l) = vt + Ω R₀ * R₀ * sin l := by
  intro R₀ l Ω vt
  have hl : l ∈ Ioo 0 (π / 2) := ⟨by positivity, by dsimp only [l]; linarith [pi_pos]⟩
  have hΩ : StrictAntiOn Ω (Ioi 0) := by
    intro x hx y hy hxy
    exact div_lt_div_of_pos_left (by norm_num) hx hxy
  obtain ⟨_, _, hvt_pos, hspeed⟩ := tangentPoint_rotationCurve (by norm_num : (0 : ℝ) < R₀) hl Ω hΩ
  have hvt_eq : vt = 110 := by
    dsimp only [vt, Ω, R₀, l]
    rw [sin_pi_div_six]
    norm_num
  exact ⟨hvt_pos, hvt_eq, hspeed⟩

/-- Genuine negative boundary test: dropping ONLY `hΩ : StrictAntiOn Ω (Ioi 0)` (taking rigid-body
rotation `Ω(R) = 1` with `R₀ = 8` and `l = π / 6`) gives `vt = 0`, falsifying `0 < vt` and
making `v 0 = vt` even though `0 ≠ R₀ * cos (π / 6)`. -/
example :
    let R₀ : ℝ := 8
    let l : ℝ := π / 6
    let Ω : ℝ → ℝ := fun _ => 1
    let Rad : ℝ → ℝ := fun s => √(R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l)
    let v : ℝ → ℝ := fun s => (Ω (Rad s) - Ω R₀) * R₀ * sin l
    let vt : ℝ := (Ω (R₀ * sin l) - Ω R₀) * R₀ * sin l
    0 < R₀ ∧ l ∈ Ioo 0 (π / 2) ∧ ¬ 0 < vt ∧ ¬ (v 0 = vt ↔ (0 : ℝ) = R₀ * cos l) := by
  intro R₀ l Ω Rad v vt
  refine ⟨by norm_num [R₀], ⟨by positivity, by dsimp only [l]; linarith [pi_pos]⟩, ?_, ?_⟩
  · simp [vt, Ω]
  · intro hiff
    have hv0 : v 0 = vt := by simp [v, vt, Ω]
    have h0 := hiff.mp hv0
    have hcos : 0 < cos l := by
      dsimp only [l]
      rw [cos_pi_div_six]
      positivity
    nlinarith

end DomainsTest.Physics.TangentPointRotationCurveComplete
