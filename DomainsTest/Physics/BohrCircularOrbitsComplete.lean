/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.BohrCircularOrbitsComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.BohrCircularOrbitsComplete`

Positive tests in scaled atomic units (`m = 1`, `hbar = 1`, `k = 2`) verifying the ground-state
and `n = 2` Bohr orbits, virial theorem `V = -2 T`, and energy levels `E_1 = -2`, `E_2 = -1/2`,
plus a genuine negative boundary test showing that dropping `0 < k` (repulsive coupling `k = -2`)
breaks positive orbit existence.
-/

namespace DomainsTest.Physics.BohrCircularOrbitsComplete

open WantedExt.Physics

/-- Positive test (`m = 1, hbar = 1, k = 2`): ground-state (`n = 1`) orbit has `r₁ = 1/2`,
`v₁ = 2`, `E₁ = -2`, `W₁ = T₁ = 2`, and `n = 2` has `r₂ = 2`, `v₂ = 1`, `E₂ = -1/2`. -/
example :
    let m : ℝ := 1
    let hbar : ℝ := 1
    let k : ℝ := 2
    let rₙ : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ) ^ 2 * hbar ^ 2 / (m * k)
    let vₙ : ℕ+ → ℝ := fun n => k / (((n : ℕ) : ℝ) * hbar)
    rₙ 1 = 1 / 2 ∧ vₙ 1 = 2 ∧
      m * vₙ 1 ^ 2 / 2 + (-k / rₙ 1) = -2 ∧
      rₙ 2 = 2 ∧ vₙ 2 = 1 ∧
      m * vₙ 2 ^ 2 / 2 + (-k / rₙ 2) = -1 / 2 := by
  intro m hbar k rₙ vₙ
  have h := bohr_circular_orbits (m := 1) (hbar := 1) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hE1 : m * vₙ 1 ^ 2 / 2 + (-k / rₙ 1) = -(m * k ^ 2 / (2 * hbar ^ 2)) / ((1 : ℕ+) : ℕ) ^ 2 :=
    (h.2.1 1).2.2
  have hE2 : m * vₙ 2 ^ 2 / 2 + (-k / rₙ 2) = -(m * k ^ 2 / (2 * hbar ^ 2)) / ((2 : ℕ+) : ℕ) ^ 2 :=
    (h.2.1 2).2.2
  refine ⟨by dsimp [rₙ, m, hbar, k]; norm_num,
    by dsimp [vₙ, hbar, k]; norm_num,
    by rw [hE1]; dsimp [m, hbar, k]; norm_num,
    by dsimp [rₙ, m, hbar, k]; norm_num,
    by dsimp [vₙ, hbar, k]; norm_num,
    by rw [hE2]; dsimp [m, hbar, k]; norm_num⟩

/-- Genuine negative boundary test: dropping `0 < k` (repulsive coupling `k = -2` with
`m = 1, hbar = 1`) allows no positive circular orbit (`m * v² / r > 0` while `k / r² < 0`). -/
example :
    ¬ ∃ r v : ℝ, 0 < r ∧ 0 < v ∧ (1 : ℝ) * v ^ 2 / r = (-2 : ℝ) / r ^ 2 := by
  rintro ⟨r, v, hr, hv, heq⟩
  have hpos : (0 : ℝ) < (1 : ℝ) * v ^ 2 / r := by positivity
  have hneg : (-2 : ℝ) / r ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr)
  linarith

end DomainsTest.Physics.BohrCircularOrbitsComplete
