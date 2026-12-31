/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Integrals.ExpNegMulAbsSub
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Average of the exponential covariance kernel on a square

After division by the area, the integral depends only on the product of the decay rate
and the side length.
-/

open Filter
open scoped Topology

namespace ExponentialCovariance

/-- The normalized exponential covariance factor `2 (u - 1 + exp (-u)) / u²` for `u > 0`.
The formula uses Lean's total division, not the continuous extension at zero. -/
@[expose] public noncomputable def φ (u : ℝ) : ℝ :=
  2 * (u - 1 + Real.exp (-u)) / u ^ 2

/-- For a positive rate `T` and length `L`, the average of `exp (-T * |x - y|)` over the
square `[0, L]²` is `φ (T * L)`. As `u` tends to infinity, `u * φ u` tends to `2`.

Source: the ATLAS page *Evaluation and asymptotics of the exponential covariance integral*.
The normalization uses `integral_integral_exp_neg_mul_abs_sub`. -/
public theorem average_and_limit :
    (∀ T L : ℝ, 0 < T → 0 < L →
      (∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, Real.exp (-T * |x - y|)) / L ^ 2 = φ (T * L)) ∧
    Tendsto (fun u ↦ u * φ u) atTop (𝓝 2) := by
  constructor
  · intro T L hT hL
    have hkernel (x y : ℝ) : -T * |x - y| = -(T * |y - x|) := by rw [neg_mul, abs_sub_comm]
    simp_rw [hkernel]
    rw [integral_integral_exp_neg_mul_abs_sub hT.ne' hL.le, φ]
    field_simp
    ring
  · have h := (Real.tendsto_exp_neg_atTop_nhds_zero.sub_const 1).div_atTop tendsto_id
    have h' : Tendsto (fun u : ℝ ↦ 2 + 2 * ((Real.exp (-u) - 1) / u)) atTop (𝓝 2) := by
      simpa using (h.const_mul 2).const_add 2
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    unfold φ
    field_simp
    ring

end ExponentialCovariance
