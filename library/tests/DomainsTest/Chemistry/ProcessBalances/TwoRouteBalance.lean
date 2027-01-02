/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ProcessBalances.TwoRouteBalance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two-route mass and energy account
-/

open Domains.Chemistry.ProcessBalances.TwoRouteBalance Engineering.Process.Streams

/-- A stopped route has no composition even with unequal positive molar masses.
The running route has equal mass fractions, not necessarily equal molar flows. -/
example (h : Fin 2 → ℝ) :
    ∃ (s : Fin 2 → StreamFlow (Fin 2)) (ρ : ℝ),
      (s 0).massComposition ![1, 3] = none ∧
      (s 1).massComposition ![1, 3] = some (fun _ => 1 / 2) ∧
      ∀ j, IsPort ![1, 3] h (s j) ρ ((h 0 + h 1) / 2) := by
  have hM : ∀ i, 0 < (![1, 3] : Fin 2 → ℝ) i := by norm_num [Fin.forall_fin_two]
  obtain ⟨s, _, ρ, hs, _⟩ := (resource_intensity_endpoints _ h 0 2 ⟨1, zero_le_one, le_rfl⟩
    hM le_rfl zero_le_two (by norm_num)).1
  exact ⟨s, ρ, ((hs 0).1.2.2.1 rfl).2, (hs 1).1.2.2.2 zero_lt_two, fun j => (hs j).2⟩

/-- At equal feed rates the split of the energy charge does not change intensity. -/
example (c : Set.Icc (0 : ℝ) 1) : intensity c 1 1 = 3 / 2 := by
  obtain ⟨_, _, _, hb, hi, _⟩ := resource_intensity_endpoints (fun _ => 1) 0 1 1 c
    (fun _ => zero_lt_one) zero_le_one zero_le_one (by norm_num)
  rw [hi, hb]
  ring

/-- When heat has zero price, the endpoints have intensities one and two. -/
example : let c : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    intensity c 2 0 = 1 ∧ intensity c 0 2 = 2 := by
  intro c
  obtain ⟨_, _, _, _, _, ha, hb⟩ := resource_intensity_endpoints (fun _ => 1) 0 2 0 c
    (fun _ => zero_lt_one) zero_le_two le_rfl (by norm_num)
  rw [ha, hb]
  simp [c]
