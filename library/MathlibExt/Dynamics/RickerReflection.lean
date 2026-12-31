/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Ricker map and reflection about one

The map `x ↦ x * exp (r * (1 - x))` has a unique positive fixed point for `r > 0`.
The reflection `x ↦ 2 - x` bounds the map strictly on opposite sides of this point
exactly when `r ≤ 2`.
-/

open Filter Set Topology

namespace RickerReflection

/-- For `r > 0`, the Ricker map `f x = x * exp (r * (1 - x))` is continuous on the positive
ray and has `1` as its only positive fixed point. Its value is greater than `x` for
`0 < x < 1` and lies strictly between `0` and `x` for `x > 1`. -/
public theorem positive_fixedPoint (r : ℝ) (hr : 0 < r) :
    let f := fun x : ℝ => x * Real.exp (r * (1 - x))
    ContinuousOn f (Ioi 0) ∧ (∀ x ∈ Ioo 0 1, x < f x) ∧ f 1 = 1 ∧
      (∀ x > 1, 0 < f x ∧ f x < x) ∧ (∀ x > 0, f x = x ↔ x = 1) := by
  intro f
  have hlt (x : ℝ) (hx : x ∈ Ioo 0 1) : x < f x :=
    lt_mul_of_one_lt_right hx.1 (Real.one_lt_exp_iff.mpr (mul_pos hr (sub_pos.mpr hx.2)))
  have h₁ : f 1 = 1 := by simp [f]
  have hgt (x : ℝ) (hx : 1 < x) : 0 < f x ∧ f x < x := by
    have hx₀ := zero_lt_one.trans hx
    exact ⟨mul_pos hx₀ (Real.exp_pos _), mul_lt_of_lt_one_right hx₀
      (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hr (sub_neg.mpr hx)))⟩
  refine ⟨(show Continuous f by unfold f; fun_prop).continuousOn, hlt, h₁, hgt, ?_⟩
  intro x hx
  refine ⟨fun h => ?_, fun h => h ▸ h₁⟩
  rcases lt_trichotomy x 1 with h' | h' | h'
  · exact ((hlt x ⟨hx, h'⟩).ne' h).elim
  · exact h'
  · exact ((hgt x h').2.ne h).elim

private theorem bounds_iff (r : ℝ) :
    let f := fun x : ℝ => x * Real.exp (r * (1 - x))
    ((∀ x ∈ Ioo 0 1, f x < 2 - x) ∧ (∀ x > 1, 2 - x < f x)) ↔ r ≤ 2 := by
  intro f
  let g := fun x => f x + x
  have h₁ : g 1 = 2 := by norm_num [g, f]
  have hd (x : ℝ) : HasDerivAt g ((1 - r * x) * Real.exp (r * (1 - x)) + 1) x := by
    have hi := hasDerivAt_id' x
    convert! (hi.fun_mul ((hi.const_sub 1).const_mul r).exp).fun_add hi using 1
    ring
  constructor
  · rintro ⟨-, h⟩
    have hd₁ : HasDerivAt g (2 - r) 1 := by
      convert! hd 1 using 1
      simp
      ring
    apply sub_nonneg.mp
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd₁).2
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    rw [slope_def_field, h₁]
    exact div_nonneg (sub_nonneg.mpr (sub_lt_iff_lt_add.mp (h x hx)).le) (sub_nonneg.mpr hx.le)
  · intro hr
    have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    -- At the threshold the derivative can vanish at 1, but nowhere else.
    have hpos (x : ℝ) (hx : x ≠ 1) : 0 < deriv g x := by
      have h : r * x - 1 < Real.exp (-(r * (1 - x))) := by
        rcases hr.lt_or_eq with hlt | rfl
        · exact lt_of_lt_of_le (by linarith) (Real.one_sub_le_exp_neg _)
        · exact lt_of_eq_of_lt (by ring)
            (Real.one_sub_lt_exp_neg (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)))
      have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos (r * (1 - x)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      rw [(hd x).deriv]
      linarith only [hmul]
    have hl : StrictMonoOn g (Iic 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
      rw [interior_Iic]
      exact fun x hx => hpos x (mem_Iio.mp hx).ne
    have hu : StrictMonoOn g (Ici 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      rw [interior_Ici]
      exact fun x hx => hpos x (mem_Ioi.mp hx).ne'
    exact ⟨fun x hx => lt_sub_iff_add_lt.mpr ((hl hx.2.le le_rfl hx.2).trans_eq h₁),
      fun x hx => sub_lt_iff_lt_add.mpr (h₁.symm.trans_lt (hu le_rfl hx.le hx))⟩

/-- For the Ricker map `f x = x * exp (r * (1 - x))`, the reflection `h x = 2 - x` fixes `1`
and is an involution on the real line. The inequalities `f x < h x` on `(0, 1)` and
`h x < f x` on `(1, ∞)` hold together exactly when `r ≤ 2`. For `x ≥ 2`, `h x ≤ 0 < f x`
regardless of that threshold. The equivalence and the remaining conclusions hold for all
real `r`; `_hr` records the positive parameter range of the Ricker map. -/
public theorem reflection_envelope_iff (r : ℝ) (_hr : 0 < r) :
    let f := fun x : ℝ => x * Real.exp (r * (1 - x))
    let h := fun x : ℝ => 2 - x
    h 1 = 1 ∧ (∀ x, h (h x) = x) ∧
      (((∀ x ∈ Ioo 0 1, f x < h x) ∧ (∀ x > 1, h x < f x)) ↔ r ≤ 2) ∧
      (∀ x ≥ 2, h x ≤ 0 ∧ 0 < f x) :=
  ⟨by norm_num, sub_sub_cancel 2, bounds_iff r,
    fun x hx => ⟨sub_nonpos.mpr hx, mul_pos (by linarith) (Real.exp_pos _)⟩⟩

end RickerReflection
