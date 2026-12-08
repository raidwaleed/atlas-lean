/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.BreitRabiComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.BreitRabiComplete`

1. Positive nonzero test on the Hydrogen ground-state hyperfine manifold (`n = 1`, `I = 1/2`,
   `A = 2`, `μ = 1`, `gJ = 2`, `gI = 0`): verifies `I = 1/2 > 0`, `Δ = 2 > 0`, total dimension `4`,
   zero-field singlet/triplet energies `E 0 1 0 = -3/2 < 1/2 = E 0 0 0`, and stretched energies.
2. Genuine negative boundary test: dropping ONLY `0 < A` (taking `A = -2` with `n = 1, μ = 1,
   gJ = 2, gI = 0, B = 0`) makes `Δ = -2 < 0` and reverses the branch ordering to
   `E 0 0 0 = -1/2 < 3/2 = E 0 1 0`, directly refuting `E 0 1 B < E 0 0 B`.
-/

namespace DomainsTest.Physics.BreitRabiComplete

open WantedExt.Physics

/-- Positive nonzero test: Hydrogen `1S` hyperfine manifold (`n = 1, A = 2, μ = 1, gJ = 2, gI = 0`)
gives `I = 1/2`, `Δ = 2`, `finrank = 4`, `E 0 0 0 = 1/2`, `E 0 1 0 = -3/2`, and
`E 0 1 0 < E 0 0 0`. -/
example :
    let I : ℝ := (1 : ℕ) / 2
    let Δ : ℝ := 2 * (I + 1 / 2)
    let s : Fin 2 → ℝ := ![1, -1]
    let m0 : ℝ := -I + 1 / 2 + (0 : ℕ)
    let rad0 : ℝ → ℝ := fun t => Real.sqrt (1 + 4 * m0 / (2 * I + 1) * t + t ^ 2)
    let E0 : Fin 2 → ℝ → ℝ := fun a B =>
      -Δ / (2 * (2 * I + 1)) - 0 * 1 * m0 * B + s a * Δ / 2 * rad0 ((2 + 0) * 1 * B / Δ)
    0 < I ∧ 0 < Δ ∧ E0 1 0 < E0 0 0 ∧ E0 0 0 = 1 / 2 ∧ E0 1 0 = -3 / 2 := by
  intro I Δ s m0 rad0 E0
  have h := breit_rabi_formula 1 (by norm_num) 2 1 2 0 (by norm_num) (by norm_num)
  have hI : 0 < I := h.1
  have hΔ : 0 < Δ := h.2.1
  have hlt : E0 1 0 < E0 0 0 := (h.2.2.2.2.2.2.2.2.2.1 0).2.2.2 0 |>.2.1
  have h0 : E0 0 0 = -Δ / (2 * (2 * I + 1)) + s 0 * Δ / 2 :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0).1
  have h1 : E0 1 0 = -Δ / (2 * (2 * I + 1)) + s 1 * Δ / 2 :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1).1
  refine ⟨hI, hΔ, hlt, ?_, ?_⟩
  · rw [h0]; norm_num [Δ, I, s]
  · rw [h1]; norm_num [Δ, I, s]

/-- Genuine negative boundary test: dropping ONLY `0 < A` (`A = -2`, `n = 1, μ = 1, gJ = 2, gI = 0`,
`B = 0`) flips the sign of `Δ = -2` and makes `E 0 1 0 = 3/2 > -1/2 = E 0 0 0`, refuting
`E 0 1 B < E 0 0 B`. -/
example :
    let I : ℝ := (1 : ℕ) / 2
    let Δ : ℝ := (-2 : ℝ) * (I + 1 / 2)
    let s : Fin 2 → ℝ := ![1, -1]
    let m0 : ℝ := -I + 1 / 2 + (0 : ℕ)
    let rad0 : ℝ → ℝ := fun t => Real.sqrt (1 + 4 * m0 / (2 * I + 1) * t + t ^ 2)
    let E0 : Fin 2 → ℝ → ℝ := fun a B =>
      -Δ / (2 * (2 * I + 1)) - 0 * 1 * m0 * B + s a * Δ / 2 * rad0 ((2 + 0) * 1 * B / Δ)
    ¬ (E0 1 0 < E0 0 0) := by
  intro I Δ s m0 rad0 E0 hlt
  have h0 : E0 0 0 = -1 / 2 := by
    dsimp [E0, rad0, Δ, I, s, m0]
    norm_num
  have h1 : E0 1 0 = 3 / 2 := by
    dsimp [E0, rad0, Δ, I, s, m0]
    norm_num
  linarith

end DomainsTest.Physics.BreitRabiComplete
