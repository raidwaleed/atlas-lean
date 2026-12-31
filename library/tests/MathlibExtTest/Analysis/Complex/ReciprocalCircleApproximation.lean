/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ReciprocalCircleApproximation

/-!
# Tests for approximating the reciprocal on the unit circle

* The polynomial $2z^3 - z + 1$ has a point $z$ with $|z| = 1$ and $|2z^3 - z + 1 - z^{-1}| \ge 1$.
* For the zero polynomial no point $z$ with $|z| = 1$ has $|0 - z^{-1}| > 1$, so the non-strict
  bound cannot be made strict.
* For the zero polynomial every point $z$ with $|z| = 2$ has $|0 - z^{-1}| < 1$, so the unit
  radius cannot be replaced by the radius two.
-/

open Metric Complex Polynomial

-- For the polynomial `2 z³ - z + 1` some point of the unit circle has error at least one.
example : ∃ z ∈ sphere (0 : ℂ) 1, 1 ≤ ‖(C 2 * X ^ 3 - X + 1 : ℂ[X]).eval z - z⁻¹‖ :=
  exists_one_le_norm_polynomial_sub_inv_on_circle _

-- The bound is sharp: for the zero polynomial the error equals one at every point of the
-- unit circle, so `1 ≤` cannot be strengthened to `1 <`.
example : ¬ ∃ z ∈ sphere (0 : ℂ) 1, 1 < ‖(0 : ℂ[X]).eval z - z⁻¹‖ := by
  rintro ⟨z, hz, h⟩
  rw [mem_sphere_zero_iff_norm] at hz
  simp [hz] at h

-- The radius matters: on the circle of radius two the zero polynomial has error one half
-- at every point.
example : ∀ z ∈ sphere (0 : ℂ) 2, ‖(0 : ℂ[X]).eval z - z⁻¹‖ < 1 := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  simp [hz]
  norm_num
