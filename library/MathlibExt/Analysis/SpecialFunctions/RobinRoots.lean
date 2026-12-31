/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.OperatorTheory.RobinRootFunctions

/-! # Roots of the Robin equations for the first eigenvalue of a ball -/

namespace MathlibExt

open Real Set Filter Topology

/-- On `(0, π)` the function `z ↦ z cot z` decreases strictly from `1` to `-∞`.
On `(0, ∞)` the function `z ↦ z coth z` increases strictly from `1` to `+∞`.
Both have right limit `1` at zero. For each real `c < 1` there is exactly one root of
`z cot z = c` in `(0, π)`, and for each real `c > 1` there is exactly one positive root
of `z coth z = c`. -/
public theorem cotangent_coth_unique_roots :
    let f := fun z : ℝ ↦ z * (cos z / sin z)
    let g := fun z : ℝ ↦ z * (cosh z / sinh z)
    StrictAntiOn f (Ioo 0 π) ∧ Tendsto f (𝓝[>] 0) (𝓝 1) ∧ Tendsto f (𝓝[<] π) atBot ∧
    StrictMonoOn g (Ioi 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 1) ∧ Tendsto g atTop atTop ∧
    (∀ c : ℝ, c < 1 → ∃! z ∈ Ioo 0 π, f z = c) ∧ (∀ c : ℝ, 1 < c → ∃! z ∈ Ioi 0, g z = c) := by
  intro f g
  have hsin {z : ℝ} (hz : z ∈ Ioo 0 π) : 0 < sin z := sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have hc : ContinuousOn f (Ioo 0 π) :=
    continuousOn_id.mul (continuous_cos.continuousOn.div continuous_sin.continuousOn
      fun _ hz ↦ (hsin hz).ne')
  have hm : StrictAntiOn f (Ioo 0 π) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc ?_
    intro z hz
    rw [interior_Ioo] at hz
    have hs := hsin hz
    have hd := ((hasDerivAt_id z).mul (hasDerivAt_cos z)).div (hasDerivAt_sin z) hs.ne'
    rw [show f = id * cos / sin from funext fun x ↦ (mul_div_assoc x (cos x) (sin x)).symm,
      hd.deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos hs 2)
    -- The numerator reduces to sin(2z) / 2 - z.
    have h := sin_lt (mul_pos zero_lt_two hz.1)
    rw [sin_two_mul] at h
    change (1 * cos z + z * -sin z) * sin z - z * cos z * cos z < 0
    nlinarith only [h, congrArg (z * ·) (sin_sq_add_cos_sq z)]
  have h₀ : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have hs := tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)
    have hcos : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
      simpa only [cos_zero] using continuous_cos.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
    simpa only [f, inv_div, inv_one, one_mul, div_mul_eq_mul_div, mul_div_assoc] using
      (hs.inv₀ one_ne_zero).mul hcos
  have hπ : Tendsto f (𝓝[<] π) atBot := by
    have hs : Tendsto sin (𝓝[<] π) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [sin_pi] using continuous_sin.continuousWithinAt.tendsto (x := π) (s := Iio π)
      · exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT pi_pos)).mono fun _ hz ↦ hsin hz
    have hx : Tendsto (fun z : ℝ ↦ z * cos z) (𝓝[<] π) (𝓝 (-π)) := by
      have h : ContinuousWithinAt (fun z : ℝ ↦ z * cos z) (Iio π) π :=
        (continuous_id.mul continuous_cos).continuousWithinAt
      simpa only [cos_pi, mul_neg_one] using h.tendsto
    simpa only [f, Pi.inv_apply, div_eq_mul_inv, mul_assoc] using
      hx.neg_mul_atTop (neg_lt_zero.mpr pi_pos) hs.inv_tendsto_nhdsGT_zero
  -- The hyperbolic Robin range and limits are already known in the form z / tanh z.
  obtain ⟨_, hg, _, hgr, _, hg₀, _, hgtop⟩ := Analysis.OperatorTheory.robin_root_functions
  have heq : g = fun z ↦ z / tanh z := by
    funext z
    rw [tanh_eq_sinh_div_cosh, div_div_eq_mul_div, mul_div_assoc]
  rw [heq]
  refine ⟨hm, h₀, hπ, hg, hg₀, hgtop, ?_, ?_⟩
  · intro c h
    have hr : Iio 1 ⊆ f '' Ioo 0 π := isPreconnected_Ioo.intermediate_value_Iio
      (le_principal_iff.mpr (Ioo_mem_nhdsLT pi_pos))
      (le_principal_iff.mpr (Ioo_mem_nhdsGT pi_pos)) hc hπ h₀
    obtain ⟨z, hz, he⟩ := hr h
    exact ⟨z, ⟨hz, he⟩, fun y hy ↦ hm.injOn hy.1 hz (hy.2.trans he.symm)⟩
  · intro c h
    obtain ⟨z, hz, he⟩ := hgr.symm.subset h
    exact ⟨z, ⟨hz, he⟩, fun y hy ↦ hg.injOn hy.1 hz (hy.2.trans he.symm)⟩

end MathlibExt
