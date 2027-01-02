/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HardySimplex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open HardySimplex
open scoped goldenRatio

-- The equality point is feasible and realizes the claimed maximum.
example :
    let a := (φ ^ 2)⁻¹
    let b := (φ ^ 3)⁻¹
    a * a * b / ((a + b) * (a + b)) = (φ ^ 5)⁻¹ := by
  intro a b
  obtain ⟨h₅, h₂, h₃, h⟩ := sharp_probability_bound
  have ha : 0 < a := inv_pos.mpr (pow_pos Real.goldenRatio_pos _)
  have hb : 0 < b := inv_pos.mpr (pow_pos Real.goldenRatio_pos _)
  have hs : a + a + b = 1 := by unfold a b; rw [h₂, h₃]; ring
  exact ((h a a b ha.le ha.le hb.le hs (add_pos ha hb) (add_pos ha hb)).2.mpr
    ⟨rfl, rfl, rfl⟩).trans h₅

-- The edge Z = 0 is allowed away from the two excluded vertices.
example : (0 : ℝ) < (5 * √5 - 11) / 2 := by
  have h := sharp_probability_bound.2.2.2 (1/2) (1/2) 0 (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hb : 0 < (φ ^ 3)⁻¹ := inv_pos.mpr (pow_pos Real.goldenRatio_pos _)
  simpa using h.1.lt_of_ne (fun he ↦ hb.ne ((h.2.mp he).2.2))
