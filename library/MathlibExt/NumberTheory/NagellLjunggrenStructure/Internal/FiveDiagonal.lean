/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDiagonalEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem remove_scale {x D w : ℝ} {a b : ℂ} (hx : 200 ≤ x) (hD : 0 ≤ D)
    (he : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = D * w ^ 2)
    (h : ‖5 * (x : ℂ) * a‖ * ‖5 * (x : ℂ) * b‖ ≤ 50 * w) :
    D * ‖a‖ ^ 2 * ‖b‖ ^ 2 < 5 := by
  have hx0 : 0 < x := by linarith
  norm_num [norm_mul, abs_of_pos hx0] at h
  have hab : x ^ 2 * ‖a‖ * ‖b‖ ≤ 2 * w := by linarith
  have hbig : 4 * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) < x ^ 4 * 5 := by
    have hx1 : 1 ≤ x := by linarith
    have hx2 : x ≤ x ^ 2 := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 2 by decide)
    have hx3 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by decide)
    linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x ^ 3 by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x ^ 4 by positivity)
  calc
    _ = D * (x ^ 2 * ‖a‖ * ‖b‖) ^ 2 := by ring
    _ ≤ D * (2 * w) ^ 2 := by gcongr
    _ = 4 * (D * w ^ 2) := by ring
    _ < _ := by rw [← he]; exact hbig

-- For exponent five one monomial may already be small at both places.
-- Otherwise the determinant cancels the two leading phases. The bound is uniform in c.
public theorem five_diagonal {X W c : ℕ} {z u v : ℂ} (hx : 200 ≤ X) (hw : 11 ≤ W)
    (_hc : c = 1 ∨ c = 5) (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ 5)
    (ha : Angles X 5 z u v) : SmallMono c W z u v ∨ SmallDet c W z u v := by
  have hx' : 200 ≤ (X : ℝ) := by exact_mod_cast hx
  have he' : (X : ℝ) ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * (W : ℝ) ^ 5 := by
    exact_mod_cast he
  rcases five_diagonal_estimate hx ha with ⟨j, hj⟩ | ⟨i, j, k, h⟩
  · left
    refine ⟨j, 1, 2, Or.inl (by decide), ?_⟩
    apply remove_scale (w := W) hx' (by positivity)
    · rw [he']; norm_num; ring
    · rw [Complex.ofReal_natCast]
      have hw' : 11 ≤ (W : ℝ) := by exact_mod_cast hw
      exact hj.trans (by linarith)
  · right
    refine ⟨i, j, k, ?_⟩
    apply remove_scale (w := 1) hx' (by positivity)
    · simpa using he'
    · simpa using h

end MetaMathlibExt.NagellLjunggrenStructure.Internal
