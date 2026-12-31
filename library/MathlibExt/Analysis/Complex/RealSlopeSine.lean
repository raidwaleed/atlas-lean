/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Complex solutions of a sine equation with real slope

`MathlibExt.complex_sine_eq_real_mul_cosine` describes the full solution set without dividing
by the cosine of the unknown argument.
-/

open Complex

namespace MathlibExt

/-- **Complex solutions of `sin z = b * cos z`.** For any real `b` and complex `z`, the equation
holds exactly when `z` differs from the real arctangent of `b` in `(-π/2, π/2)` by an integer
multiple of `π`. Every solution has zero imaginary part and nonzero cosine. -/
public theorem complex_sine_eq_real_mul_cosine (b : ℝ) (z : ℂ) :
    (sin z = b * cos z ↔ ∃ k : ℤ, z = (Real.arctan b : ℂ) + Real.pi * k) ∧
      (sin z = b * cos z → z.im = 0 ∧ cos z ≠ 0) := by
  have hc : cos (Real.arctan b) ≠ 0 := by
    rw [← ofReal_cos, ofReal_ne_zero]
    exact (Real.cos_arctan_pos b).ne'
  have hs := (tan_mul_cos hc).symm
  rw [← ofReal_tan, Real.tan_arctan] at hs
  have h : sin z = b * cos z ↔ ∃ k : ℤ, z = (Real.arctan b : ℂ) + Real.pi * k := by
    calc
      _ ↔ sin (z - Real.arctan b) = 0 := by
        rw [sin_sub, hs, ← mul_assoc, mul_comm (cos z), ← sub_mul, mul_eq_zero_iff_right hc,
          sub_eq_zero]
      _ ↔ _ := by
        rw [sin_eq_zero_iff]
        exact exists_congr fun k ↦ by rw [sub_eq_iff_eq_add', mul_comm]
  refine ⟨h, fun hz ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := h.mp hz
    simp
  · intro hzero
    have := sin_sq_add_cos_sq z
    simp [hz, hzero] at this

end MathlibExt
