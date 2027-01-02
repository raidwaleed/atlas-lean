/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.UpperHalfSpace

/-!
# Tests for the upper half-space metric
-/

open MathlibExt.Hyperbolic

namespace MathlibExt.Hyperbolic.UpperHalfSpace.Test

-- For any `n`, at a point `p = (u, h)` (so `h > 0`), the metric is the Euclidean inner product of
-- `v, w ∈ ℝⁿ` divided by `h²`.
example (n : ℕ) (p : UpperHalfSpace n) (v w : EuclideanSpace ℝ (Fin n)) :
    p.metric v w = inner ℝ v w / p.height ^ 2 :=
  rfl

-- For any `n`, at the point `(u, 2)`, for any `u ∈ ℝⁿ⁻¹`, the metric is a quarter of the
-- Euclidean inner product.
example (n : ℕ) (u : EuclideanSpace ℝ (Fin (n - 1))) (v w : EuclideanSpace ℝ (Fin n)) :
    (⟨u, 2, two_pos⟩ : UpperHalfSpace n).metric v w = inner ℝ v w / 4 := by
  simp only [metric]
  norm_num

-- For any `n`, two points `(u, h)` and `(u', h)` at the same height give the same metric.
example (n : ℕ) (u u' : EuclideanSpace ℝ (Fin (n - 1))) (h : ℝ) (hh : 0 < h)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (⟨u, h, hh⟩ : UpperHalfSpace n).metric v w = (⟨u', h, hh⟩ : UpperHalfSpace n).metric v w :=
  rfl

-- For any `n` and any point, the metric is symmetric in `v` and `w`.
example (n : ℕ) (p : UpperHalfSpace n) (v w : EuclideanSpace ℝ (Fin n)) :
    p.metric v w = p.metric w v := by
  simp only [metric, real_inner_comm]

-- For any `n` and any point, the metric is positive on every nonzero `v ∈ ℝⁿ`; this uses
-- `h > 0`.
example (n : ℕ) (p : UpperHalfSpace n) (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    0 < p.metric v v :=
  div_pos (real_inner_self_pos.mpr hv) (pow_pos p.height_pos 2)

-- For any `n` and any point `(u, h)`, a Euclidean unit vector `v ∈ ℝⁿ` has `g(v, v) = 1 / h²`.
example (n : ℕ) (p : UpperHalfSpace n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    p.metric v v = 1 / p.height ^ 2 := by
  rw [metric, real_inner_self_eq_norm_sq, hv, one_pow]

-- The condition on the height cannot simply be dropped: at height `0`, Lean's division by zero
-- would make the formula `⟪v, v⟫ / 0²` equal to `0` for every `v ∈ ℝⁿ`, so for `n ≥ 1` it would
-- not be positive definite.
example (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : inner ℝ v v / (0 : ℝ) ^ 2 = 0 := by
  simp

end MathlibExt.Hyperbolic.UpperHalfSpace.Test
