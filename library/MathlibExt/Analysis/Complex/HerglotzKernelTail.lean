/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tail bounds for the Herglotz kernel

`MathlibExt.herglotzKernel_tail_bounds` bounds the kernel and the reciprocal squared
distance to its pole uniformly on a closed disk.
-/

public section

namespace MathlibExt

/-- **Tail bounds for the Herglotz kernel.** For real `R` and `s` and complex `z` with
`2 * R + 1 ≤ |s|` and `‖z‖ ≤ R`, the point `z` differs from `s`, the kernel
`1 / (s - z) - s / (1 + s ^ 2)` has norm at most `2 * (1 + R) / (1 + s ^ 2)`, and
`1 / ‖s - z‖ ^ 2 ≤ 4 / (1 + s ^ 2)`. No separate assumption `0 ≤ R` is needed since
`‖z‖ ≤ R` implies it. -/
theorem herglotzKernel_tail_bounds (R s : ℝ) (z : ℂ) (hs : 2 * R + 1 ≤ |s|) (hz : ‖z‖ ≤ R) :
    z ≠ (s : ℂ) ∧ ‖1 / ((s : ℂ) - z) - s / ((1 : ℂ) + s ^ 2)‖ ≤ 2 * (1 + R) / (1 + s ^ 2) ∧
      1 / ‖(s : ℂ) - z‖ ^ 2 ≤ 4 / (1 + s ^ 2) := by
  have hR := (norm_nonneg z).trans hz
  have hs₁ : 1 ≤ |s| := by linarith only [hs, hR]
  have hdist : |s| + 1 ≤ 2 * ‖(s : ℂ) - z‖ := by
    have h := norm_sub_norm_le (s : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith only [h, hz, hs]
  have hd : 0 < ‖(s : ℂ) - z‖ := by linarith only [hdist, hs₁]
  have hne := norm_pos_iff.mp hd
  have hp : 0 < 1 + s ^ 2 := by positivity
  refine ⟨(sub_ne_zero.mp hne).symm, ?_, ?_⟩
  · have hc : (1 : ℂ) + s ^ 2 = ↑(1 + s ^ 2 : ℝ) := by push_cast; rfl
    have hne' : (1 : ℂ) + s ^ 2 ≠ 0 := hc ▸ Complex.ofReal_ne_zero.mpr hp.ne'
    rw [div_sub_div _ _ hne hne', show (1 : ℂ) * (1 + s ^ 2) - (s - z) * s = 1 + s * z by ring,
      norm_div, norm_mul, hc, Complex.norm_of_nonneg hp.le, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hp.le
    apply (div_le_iff₀ hd).mpr
    calc
      ‖1 + (s : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * z‖ := norm_add_le _ _
      _ = 1 + |s| * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |s| * (1 + R) := by
        rw [mul_add, mul_one]
        exact add_le_add hs₁ (mul_le_mul_of_nonneg_left hz (abs_nonneg s))
      _ ≤ 2 * ‖(s : ℂ) - z‖ * (1 + R) :=
        mul_le_mul_of_nonneg_right (by linarith only [hdist]) (by positivity)
      _ = 2 * (1 + R) * ‖(s : ℂ) - z‖ := by ring
  · rw [div_le_div_iff₀ (pow_pos hd 2) hp, one_mul]
    calc
      1 + s ^ 2 ≤ (|s| + 1) ^ 2 := by rw [add_sq, sq_abs]; linarith only [hs₁]
      _ ≤ (2 * ‖(s : ℂ) - z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
      _ = 4 * ‖(s : ℂ) - z‖ ^ 2 := by ring

end MathlibExt
