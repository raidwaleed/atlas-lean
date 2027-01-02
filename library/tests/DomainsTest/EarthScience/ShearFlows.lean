/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.ShearFlows
import Mathlib.Tactic.NormNum

/-! # Tests for the planar shearing sheet -/

open Set ShearFlows

-- With equal densities and unit stopping time and frequency the two radial offsets cancel.
example : coupled (Ioo 0 1) 1 1 1 1 1 (fun _ => -(2 / 5))
    (fun z => -(3 / 2) * 1 * z.1 + -(2 / 5)) (fun _ => 2 / 5)
    (fun z => -(3 / 2) * 1 * z.1 + -(3 / 5)) := by
  apply (coupled_iff_balance _ isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one)
    1 1 1 1 1 _ _ _ _ zero_lt_one zero_lt_one zero_lt_one zero_lt_one).mpr
  have h := (opposite_drifts 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one).1 (-(2 / 5)) (-(2 / 5)) (2 / 5) (-(3 / 5))
  norm_num at h
  exact h

-- The translation uses the original interval and both signs of the shear correction.
example (u v p : FieldR) (h : sheet (Ioo 0 1) 1 2 u v p) :
    let T := fun z : Pt => (z.1 + 2, z.2.1 + 3 - 4 * z.2.2, z.2.2)
    sheet (Ioo 0 1) 1 2 (u ∘ T) (fun z => v (T z) + 4) (p ∘ T) := by
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    shear_translation _ 1 2 2 3 u v p isOpen_Ioo ordConnected_Ioo zero_lt_one h
