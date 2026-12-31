/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.RevealedPreference.ForgesMinelli
import Mathlib.Tactic.FunProp

/-!
# One nonlinear budget

For the single observation of one unit of one good with budget function $z^2-1$, there is
a locally nonsatiated utility for which this bundle maximizes utility on the budget.
-/

open MathlibExt.Economics.RevealedPreference NNReal Filter Topology

example : ∃ u : (Unit → ℝ≥0) → ℝ,
    (∀ y : Unit → ℝ≥0, (y () : ℝ) ^ 2 - 1 ≤ 0 → u y ≤ u (fun _ => 1)) ∧
    ∀ y, ∃ᶠ z in 𝓝 y, u y < u z := by
  let x := fun _ : Unit => fun _ : Unit => (1 : ℝ≥0)
  let g := fun _ : Unit => fun y : Unit → ℝ≥0 => (y () : ℝ) ^ 2 - 1
  have hm : ∀ t, StrictMono (g t) := by
    intro t a b h
    obtain ⟨_, i, hi⟩ := Pi.lt_def.mp h
    cases i
    change (a () : ℝ) ^ 2 - 1 < (b () : ℝ) ^ 2 - 1
    rw [sub_lt_sub_iff_right]
    exact pow_lt_pow_left₀ (show (a () : ℝ) < b () from hi) (a ()).coe_nonneg (by decide)
  have hz : ∀ t, g t (x t) = 0 := by simp [g, x]
  have h := forges_minelli x g (fun _ => by unfold g; fun_prop) hm hz
  obtain ⟨u, hu, ns⟩ := h.1.mpr (by intro t s _; cases t; cases s; exact (hz ()).ge)
  exact ⟨u, hu (), ns⟩
