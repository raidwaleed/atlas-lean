/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear first-order propagation has an explicit remainder

If `f` is twice differentiable and `|f''| ≤ M` everywhere,
then the first-order Taylor remainder satisfies
`|f (x₀ + h) - f x₀ - f' x₀ * h| ≤ (M / 2) * h ^ 2`.
The second derivative need not be continuous, so the bound for twice continuously
differentiable `f` is a special case.

## i. Overview

The Cauchy mean value theorem, applied on the interval between `x₀` and `x₀ + h` to
`g t = f t - f x₀ - f' x₀ * (t - x₀)` and `(t - x₀) ^ 2`, gives `c ≠ x₀` with
`h ^ 2 * (f' c - f' x₀) = (f (x₀ + h) - f x₀ - f' x₀ * h) * (2 * (c - x₀))`. The mean value
inequality for `f'` gives `|f' c - f' x₀| ≤ M * |c - x₀|`; dividing by `|c - x₀| > 0` gives the
bound. No separate nonnegativity hypothesis is needed, since `|f''| ≤ M` already forces `M ≥ 0`.

## ii. Key results

- `MathlibExt.Analysis.first_order_propagation_remainder_bound`: the
  first-order propagation remainder bound.

## iii. References

- `exists_ratio_hasDerivAt_eq_ratio_slope` and `Convex.norm_image_sub_le_of_norm_deriv_le`
  (Mathlib).
-/

@[expose] public section

namespace MathlibExt.Analysis

open Set

/-- Nonlinear first-order propagation has an explicit remainder under
smoothness: if `f` is twice differentiable and
`|f''| ≤ M` everywhere, then the first-order Taylor remainder satisfies
`|f (x₀ + h) - f x₀ - f' x₀ * h| ≤ (M / 2) * h ^ 2`. The second derivative need not be
continuous; the bound for twice continuously differentiable `f` is the special case. -/
theorem first_order_propagation_remainder_bound {f : ℝ → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hderiv2 : ∀ x, |deriv (deriv f) x| ≤ M) (x₀ h : ℝ) :
    |f (x₀ + h) - f x₀ - deriv f x₀ * h| ≤ (M / 2) * h ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hLip : ∀ y, |deriv f y - deriv f x₀| ≤ M * |y - x₀| := fun y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := univ) (x := x₀)
      (y := y) (fun x _ => hf' x) (fun x _ => by simpa [Real.norm_eq_abs] using hderiv2 x)
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  have hgd : ∀ t, HasDerivAt (fun t => f t - f x₀ - deriv f x₀ * (t - x₀))
      (deriv f t - deriv f x₀) t := fun t => by
    have := ((hf t).hasDerivAt.sub_const (f x₀)).sub
      (((hasDerivAt_id t).sub_const x₀).const_mul (deriv f x₀))
    convert this using 1
    · funext y; simp
    · simp
  have hqd : ∀ t, HasDerivAt (fun t => (t - x₀) ^ 2) (2 * (t - x₀)) t := fun t => by
    have := ((hasDerivAt_id t).sub_const x₀).pow 2
    convert this using 1
    · funext y; simp
    · simp
  have key : ∃ c, c ≠ x₀ ∧ h ^ 2 * (deriv f c - deriv f x₀) =
      (f (x₀ + h) - f x₀ - deriv f x₀ * h) * (2 * (c - x₀)) := by
    rcases hh.lt_or_gt with hneg | hpos
    · obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (fun t => f t - f x₀ - deriv f x₀ * (t - x₀)) (fun t => deriv f t - deriv f x₀)
        (a := x₀ + h) (b := x₀) (by linarith)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt) (fun t _ => hgd t)
        (fun t => (t - x₀) ^ 2) (fun t => 2 * (t - x₀))
        (fun t _ => (hqd t).continuousAt.continuousWithinAt) (fun t _ => hqd t)
      refine ⟨c, hc.2.ne, ?_⟩
      linear_combination -hce
    · obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (fun t => f t - f x₀ - deriv f x₀ * (t - x₀)) (fun t => deriv f t - deriv f x₀)
        (a := x₀) (b := x₀ + h) (by linarith)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt) (fun t _ => hgd t)
        (fun t => (t - x₀) ^ 2) (fun t => 2 * (t - x₀))
        (fun t _ => (hqd t).continuousAt.continuousWithinAt) (fun t _ => hqd t)
      refine ⟨c, hc.1.ne', ?_⟩
      linear_combination hce
  obtain ⟨c, hc, he⟩ := key
  have habs := congrArg abs he
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h), abs_two] at habs
  have hpos : 0 < |c - x₀| := abs_pos.2 (sub_ne_zero.2 hc)
  have hL := hLip c
  nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg h), hpos,
    abs_nonneg (f (x₀ + h) - f x₀ - deriv f x₀ * h)]

end MathlibExt.Analysis
