/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnitRootRealPart
import Mathlib.Analysis.Complex.Basic

open MathlibExt
open scoped ComplexConjugate

-- At the origin the gap is exactly one half, for every boundary point.
example (w : ℂ) (hw : ‖w‖ = 1) :
    1 / 2 - ((0 : ℂ) / (0 - w)).re = 1 / 2 := by
  rw [(unit_root_re_defect 0 w (by simp) hw).1]
  simp [hw]

-- Both real roots are allowed.
example (z : ℂ) (hz : ‖z‖ < 1) :
    (z / (z - 1)).re < 1 / 2 ∧ (z / (z + 1)).re < 1 / 2 := by
  refine ⟨(unit_root_re_defect z 1 hz (by simp)).2.2, ?_⟩
  simpa using (unit_root_re_defect z (-1) hz (by simp)).2.2

-- Every unit root is fixed by reciprocal conjugation, not just the real ones.
example (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ = 1) :
    1 / conj w = w ∧ (z / (z - w)).re < 1 / 2 := by
  rw [one_div, ← Complex.inv_eq_conj hw, inv_inv]
  exact ⟨rfl, (unit_root_re_defect z w hz hw).2.2⟩
