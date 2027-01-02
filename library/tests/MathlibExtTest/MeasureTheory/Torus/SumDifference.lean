/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Torus.SumDifference

/-! # Half-turns, kernel size, and the empty angle product -/

open MeasureTheory Real SumDifference
open scoped ENNReal

example (V : Type*) [Fintype V] :
    let x : V → AddCircle (2 * π) := fun _ => ↑π
    (x + x, x - x) = 0 := by
  obtain ⟨_, _, _, hk, _⟩ := angles_pushforward V
  exact (hk (fun _ => ↑π, fun _ => ↑π)).mpr ⟨rfl, fun _ => Or.inr rfl⟩

example :
    let T := Fin 3 → AddCircle (2 * π)
    Nat.card {z : T × T // (z.1 + z.2, z.1 - z.2) = 0} = 8 := by
  obtain ⟨_, _, _, _, hcard, _⟩ := angles_pushforward (Fin 3)
  simpa using hcard

-- For the empty product, even the transformed double integral evaluates at the sole pair.
example (F : (Empty → AddCircle (2 * π)) × (Empty → AddCircle (2 * π)) → ℝ≥0∞)
    (hF : Measurable F) :
    let μ := Measure.pi fun _ : Empty => @AddCircle.haarAddCircle (2 * π) ⟨two_pi_pos⟩
    (∫⁻ y, ∫⁻ x, F (x + y, x - y) ∂μ ∂μ) = F (0, 0) := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := angles_pushforward Empty
  exact (h F hF).1.trans ((h F hF).2 inferInstance)

example (F : (Empty → AddCircle (2 * π)) × (Empty → AddCircle (2 * π)) → ℂ) :
    let μ := Measure.pi fun _ : Empty => @AddCircle.haarAddCircle (2 * π) ⟨two_pi_pos⟩
    Integrable F (μ.prod μ) → (∫ y, ∫ x, F (x + y, x - y) ∂μ ∂μ) = F (0, 0) := by
  intro μ hF
  obtain ⟨_, _, _, _, _, _, _, h⟩ := angles_pushforward Empty
  exact (h F hF).1.trans ((h F hF).2 inferInstance)
