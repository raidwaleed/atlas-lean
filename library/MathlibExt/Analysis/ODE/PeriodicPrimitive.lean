/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic primitives and vanishing mean

For a natural number `n` and a smooth `2π`-periodic `h : ℝ → EuclideanSpace ℝ (Fin n)`, a
differentiable `2π`-periodic `u` with derivative `h t` at every real `t` exists if and only if the
mean `(2π)⁻¹ • ∫₀^{2π} h` of `h` over one period is zero.

## Main results

* `exists_periodic_hasDerivAt_iff`: for every natural number `n` and every smooth
  `2π`-periodic `h : ℝ → EuclideanSpace ℝ (Fin n)`, a differentiable `2π`-periodic primitive of
  `h` exists if and only if `(2π)⁻¹ • ∫₀^{2π} h = 0`.

If `u` is such a primitive, the integral of `h` over `[0, 2π]` is `u (2π) - u 0 = 0`. If the
integral vanishes, `u t = ∫₀ᵗ h` is a primitive of the continuous `h`, and
`u (t + 2π) - u t = ∫ₜ^{t+2π} h = ∫₀^{2π} h = 0` because `h` is `2π`-periodic.
-/

public section

open Function Real
open scoped ContDiff

namespace MathlibExt.Analysis.ODE

/-- **Periodic primitives and vanishing mean.** Let `n` be a natural number and let
`h : ℝ → EuclideanSpace ℝ (Fin n)` be smooth (`ContDiff ℝ ∞`) and `2π`-periodic. A
differentiable `2π`-periodic function `u : ℝ → EuclideanSpace ℝ (Fin n)` with derivative `h t`
at every real `t` exists if and only if `(2π)⁻¹ • ∫ t in 0..2π, h t = 0`. The hypothesis
`n ≥ 1` of the usual statement is not needed: for `n = 0` both sides hold. Only the continuity
of `h` is used. -/
theorem exists_periodic_hasDerivAt_iff {n : ℕ} {h : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ ∞ h) (hp : Periodic h (2 * π)) :
    (∃ u : ℝ → EuclideanSpace ℝ (Fin n), Differentiable ℝ u ∧ Periodic u (2 * π) ∧
      ∀ t, HasDerivAt u (h t) t) ↔ (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, h t = 0 := by
  have hc : Continuous h := hh.continuous
  have hd : ∀ t, HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (h t) t := fun t ↦
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [smul_eq_zero, or_iff_right (inv_ne_zero (by positivity))]
  constructor
  · rintro ⟨u, -, hu, hdu⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdu t)
      (hc.intervalIntegrable _ _)]
    have h2 := hu 0
    rw [zero_add] at h2
    rw [h2, sub_self]
  · intro h0
    refine ⟨fun t ↦ ∫ s in (0 : ℝ)..t, h s, fun t ↦ (hd t).differentiableAt, fun t ↦ ?_, hd⟩
    change ∫ s in (0 : ℝ)..t + 2 * π, h s = ∫ s in (0 : ℝ)..t, h s
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), hp.intervalIntegral_add_eq t 0, zero_add, h0, add_zero]

end MathlibExt.Analysis.ODE
