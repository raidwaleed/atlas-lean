/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The last real inequality at a maximum point

The inequality that bounds the first derivatives of the second component of a solution by a
constant that does not depend on the parameter `r`.
-/

@[expose] public section

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

/- At a maximum of `∑ |P' j w|² + K r |w|² + (1 / r) ∑ |P j u|²`, the first derivatives of `w` are
bounded independently of `r`. -/
theorem sq_le_const_of_max {r B a b p q s t D D' L K : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hD' : 1 ≤ D') (hL : 1 ≤ L) (hK : K = 9 * D' ^ 2 + 3 * D' + 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha2 : a ≤ 2)
    (hb2 : b ≤ 2) (hpb : p * b ≤ L) (hqb : q * b ≤ L) (hpL : p ≤ L * r) (hp2 : p ^ 2 ≤ L * r)
    (hq2 : q ^ 2 ≤ L * r)
    (h : (2 * t ^ 2 - 6 * q * (D' * (r * q + r + s + t))) +
      K * r * (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
          2 * b * (3 * B * (p + q) + B * (a + b))) +
      1 / r * (2 * s ^ 2 - 6 * p * (D * (r * (p + q) + s + t + r))) ≤ 0) :
    q ^ 2 ≤ 9 * D' ^ 2 + 28 * K * B * L + 36 * D ^ 2 * L := by
  have hr0 : 0 < r := by linarith
  have hD0 : 0 < D := by linarith
  have hD0' : 0 < D' := by linarith
  have hB0 : 0 < B := by linarith
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / r := ⟨_, rfl⟩
  have hyr : y * r = 1 := by rw [hy]; field_simp
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hr0]
    exact hr
  rw [← hy] at h
  -- squares
  have f1 : 0 ≤ (t - 3 * D' * q) ^ 2 := sq_nonneg _
  have f2 : 0 ≤ y * s ^ 2 - 6 * D' * q * s + 9 * D' ^ 2 * (r * q ^ 2) := by
    have : y * s ^ 2 - 6 * D' * q * s + 9 * D' ^ 2 * (r * q ^ 2) =
        y * (s - 3 * D' * r * q) ^ 2 := by
      linear_combination (6 * D' * q * s - 9 * D' ^ 2 * r * q ^ 2) * hyr
    rw [this]
    positivity
  have f3 : 0 ≤ y * (s - 3 * D * p) ^ 2 := by positivity
  have f4 : 0 ≤ (t - 3 * D * y * p) ^ 2 := sq_nonneg _
  have g3 : y * p ^ 2 ≤ L := by
    have h1 := mul_le_mul_of_nonneg_left hp2 hy0.le
    have h2 : y * (L * r) = L := by linear_combination L * hyr
    linarith
  have g4 : y ^ 2 * p ^ 2 ≤ L := by
    have h1 : y * (y * p ^ 2) ≤ 1 * L := mul_le_mul hy1 g3 (by positivity) (by norm_num)
    linarith
  have g5 : p * (p + q) ≤ 2 * (L * r) := by
    have h1 : 0 ≤ (p - q) ^ 2 := sq_nonneg _
    linarith
  -- terms with the zeroth-order coefficients
  have k1 : b * (3 * B * (p + q) + B * (a + b)) ≤ 14 * (B * L) := by
    have h1 : B * (p * b) ≤ B * L := mul_le_mul_of_nonneg_left hpb hB0.le
    have h2 : B * (q * b) ≤ B * L := mul_le_mul_of_nonneg_left hqb hB0.le
    have h3 : b * (a + b) ≤ 2 * 4 := mul_le_mul hb2 (by linarith) (by positivity) (by norm_num)
    have h4 : B * (b * (a + b)) ≤ B * 8 := mul_le_mul_of_nonneg_left (by linarith) hB0.le
    have h5 : B ≤ B * L := by linarith [mul_nonneg hB0.le (sub_nonneg.2 hL)]
    linarith
  have k2 : 0 ≤ r * (1 + a ^ 2 + b ^ 2) * b ^ 2 := by positivity
  have k3 : K * r * (2 * q ^ 2) - 28 * (K * r * (B * L)) ≤
      K * r * (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
          2 * b * (3 * B * (p + q) + B * (a + b))) := by
    have h1 : 2 * q ^ 2 - 28 * (B * L) ≤ 2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
          2 * b * (3 * B * (p + q) + B * (a + b)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K * r)
    linarith
  -- the terms with factor `1 / r`
  have k4 : y * (2 * s ^ 2 - 6 * p * (D * (r * (p + q) + s + t + r))) =
      2 * (y * s ^ 2) - 6 * D * (p * (p + q)) - 6 * D * (y * p * s) - 6 * D * (y * p * t) -
        6 * D * p := by
    linear_combination (-(6 * D * p * (p + q)) - 6 * D * p) * hyr
  rw [k4] at h
  have k5 : 6 * D * (p * (p + q)) ≤ 12 * (D * L * r) := by
    linarith [mul_le_mul_of_nonneg_left g5 hD0.le]
  have k6 : 6 * D * p ≤ 6 * (D * L * r) := by linarith [mul_le_mul_of_nonneg_left hpL hD0.le]
  have k7 : 9 * D ^ 2 * (y * p ^ 2) ≤ 9 * D ^ 2 * L :=
    mul_le_mul_of_nonneg_left g3 (by positivity)
  have k8 : 9 * D ^ 2 * (y ^ 2 * p ^ 2) ≤ 9 * D ^ 2 * L :=
    mul_le_mul_of_nonneg_left g4 (by positivity)
  have k9 : 9 * D' ^ 2 * q ^ 2 ≤ 9 * D' ^ 2 * (r * q ^ 2) := by
    have : 0 ≤ 9 * D' ^ 2 * q ^ 2 := by positivity
    linarith [mul_nonneg this (sub_nonneg.2 hr)]
  have k10 : K * r * (2 * q ^ 2) = (18 * D' ^ 2 + 6 * D' + 2) * (r * q ^ 2) := by rw [hK]; ring
  have k11 : 0 ≤ r * (q - 3 * D') ^ 2 := by positivity
  have k12 : D * L * r ≤ D ^ 2 * L * r := by
    have : 0 ≤ D * L * r := by positivity
    linarith [mul_nonneg this (sub_nonneg.2 hD)]
  have k13 : D ^ 2 * L ≤ D ^ 2 * L * r := by
    have : 0 ≤ D ^ 2 * L := by positivity
    linarith [mul_nonneg this (sub_nonneg.2 hr)]
  have key : r * q ^ 2 ≤ r * (9 * D' ^ 2 + 28 * K * B * L + 36 * D ^ 2 * L) := by linarith
  exact le_of_mul_le_mul_left key hr0

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
