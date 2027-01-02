/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Paths.TimeChangeBound

open Set

/-- The identity change bounds the uniform distance between two càdlàg paths by a finite value. -/
example {E : Type*} [MetricSpace E] {T : ℝ} (hT : 0 < T) (x y : Icc (0 : ℝ) T → E)
    (hx : IsCadlag x) (hy : IsCadlag y) : (⨆ t, edist (x t) (y t)) < ⊤ := by
  simpa using (MathlibExt.cadlag_timeChange_cost_finite hT x y hx hy (OrderIso.refl _)).2.2

/-- At horizon zero, any time change costs exactly the distance at the only time point. -/
example {E : Type*} [MetricSpace E] (x y : Icc (0 : ℝ) 0 → E)
    (φ : Icc (0 : ℝ) 0 ≃o Icc (0 : ℝ) 0) :
    let o : Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
    max (⨆ t, edist (φ t) t) (⨆ t, edist (x t) (y (φ t))) = edist (x o) (y o) := by
  intro o
  let : Unique (Icc (0 : ℝ) 0) := ⟨⟨o⟩, fun t => Subtype.ext (le_antisymm t.2.2 t.2.1)⟩
  rw [iSup_unique, iSup_unique, Subsingleton.elim (φ default) default, edist_self]
  exact max_eq_right bot_le
