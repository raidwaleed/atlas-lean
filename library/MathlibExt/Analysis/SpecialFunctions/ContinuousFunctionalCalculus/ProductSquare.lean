/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive-square order bound for independent products

The positive square of `x * b * y` is bounded by the right sandwich through
`star b * b`, scaled by `‖x‖ ^ 2`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped CStarAlgebra

namespace CStarAlgebra

/-- The positive square of `x * b * y` is bounded by `‖x‖ ^ 2` times the positive square of
`b * y`, expressed as a sandwich through `star b * b`. -/
theorem product_square_le_norm_sq_smul
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (x b y : A) :
    star (x * b * y) * (x * b * y) ≤ ‖x‖ ^ 2 • (star y * (star b * b) * y) := by
  have h := star_left_conjugate_le_norm_smul (b * y) (star x * x)
    (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg x))
  rw [CStarRing.norm_star_mul_self, ← pow_two] at h
  simpa only [star_mul, mul_assoc] using h

/-- The positive square of a product is dominated by a scaled right square sandwich. -/
theorem product_square_le_scaled_right_square
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (x b y : A) :
    star (x * b * y) * (x * b * y) ≤
      (‖star x * x‖ + 1) • (star y * (star b * b) * y) := by
  have hScale : ‖x‖ ^ 2 • (star (b * y) * (b * y)) ≤
      (‖star x * x‖ + 1) • (star (b * y) * (b * y)) :=
    smul_le_smul_of_nonneg_right (by
      rw [CStarRing.norm_star_mul_self, ← pow_two]
      exact le_add_of_nonneg_right zero_le_one) (star_mul_self_nonneg (b * y))
  exact (product_square_le_norm_sq_smul x b y).trans (by
    simpa only [star_mul, mul_assoc] using hScale)

end CStarAlgebra
