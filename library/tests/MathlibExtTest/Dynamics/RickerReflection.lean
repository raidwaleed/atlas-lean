/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.RickerReflection
import Mathlib.Tactic.NormNum

/-! # Fixed points and the sharp reflection threshold -/

open RickerReflection Set

-- Zero is also fixed, but it is outside the uniqueness claim.
example (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : 0 < x) :
    let f := fun t : ℝ => t * Real.exp (r * (1 - t))
    f 0 = 0 ∧ (f x = x ↔ x = 1) :=
  ⟨by simp, (positive_fixedPoint r hr).2.2.2.2 x hx⟩

-- The two inequalities remain strict at the threshold.
example : (1 / 2 : ℝ) * Real.exp (2 * (1 - 1 / 2)) < 2 - 1 / 2 ∧
    2 - 3 / 2 < (3 / 2 : ℝ) * Real.exp (2 * (1 - 3 / 2)) := by
  obtain ⟨hl, hu⟩ := (reflection_envelope_iff 2 (by norm_num)).2.2.1.mpr le_rfl
  exact ⟨hl (1 / 2) (by norm_num), hu (3 / 2) (by norm_num)⟩

-- Above the threshold the joint bound fails, but the comparison at 2 still holds.
example : let f := fun t : ℝ => t * Real.exp (3 * (1 - t))
    ¬((∀ x ∈ Ioo 0 1, f x < 2 - x) ∧ (∀ x > 1, 2 - x < f x)) ∧ 0 < f 2 := by
  obtain ⟨-, -, h, h₂⟩ := reflection_envelope_iff 3 (by norm_num)
  exact ⟨h.not.mpr (by norm_num), (h₂ 2 le_rfl).2⟩
