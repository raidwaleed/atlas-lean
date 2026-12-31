/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
import MathlibExt.Analysis.Complex.DiscPlaneWave
import Mathlib.Tactic.Ring

/-!
# The real part of a unit-circle root's contribution inside the disk
-/

namespace MathlibExt

/-- For `z` in the open unit disk and `w` on the unit circle, the real part of `z / (z - w)`
is strictly less than `1 / 2`. The gap is exactly half the Poisson kernel at `w` and is
positive even at `z = 0`. -/
public theorem unit_root_re_defect (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ = 1) :
    1 / 2 - (z / (z - w)).re = (1 - ‖z‖ ^ 2) / (2 * ‖z - w‖ ^ 2) ∧
      0 < (1 - ‖z‖ ^ 2) / (2 * ‖z - w‖ ^ 2) ∧ (z / (z - w)).re < 1 / 2 := by
  have hne : z - w ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (hz.trans_eq hw.symm).ne)
  have hfrac : (w + z) / (w - z) = 1 - (z / (z - w) + z / (z - w)) := by
    rw [← add_div, one_sub_div hne, show z - w - (z + z) = -(w + z) by ring,
      ← neg_sub w z, neg_div_neg_eq]
  have hpos : 0 < poissonKernel 0 z w :=
    Complex.UnitDisc.poissonKernel_pos (.mk z hz) ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hgap : 1 / 2 - (z / (z - w)).re = poissonKernel 0 z w / 2 := by
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def,
      sub_zero, sub_zero, hfrac, Complex.sub_re, Complex.one_re, Complex.add_re]
    ring
  have hval : (1 - ‖z‖ ^ 2) / (2 * ‖z - w‖ ^ 2) = poissonKernel 0 z w / 2 := by
    rw [poissonKernel_def, sub_zero, sub_zero, hw, one_pow, norm_sub_rev w z, div_div, mul_comm 2]
  rw [hval]
  exact ⟨hgap, half_pos hpos, sub_pos.mp ((half_pos hpos).trans_eq hgap.symm)⟩

end MathlibExt
