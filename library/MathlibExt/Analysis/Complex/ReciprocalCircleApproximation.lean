/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Approximating the reciprocal on the unit circle

For every complex polynomial $P$ there is a point $z$ with $|z| = 1$ at which
$|P(z) - z^{-1}| \ge 1$. The proof compares contour integrals over the counterclockwise unit
circle: a polynomial has integral zero, the reciprocal has integral $2\pi i$, and a function
continuous on the circle with modulus strictly less than one everywhere on it has integral of
modulus strictly less than $2\pi$.
-/

public section

open Metric Polynomial Real

namespace Complex

/-- **Every complex polynomial misses the reciprocal by at least one at some point of the unit
circle.**
For every complex polynomial $P$ there is a point $z$ with $|z| = 1$ such that
$|P(z) - z^{-1}| \ge 1$. Every point of the unit circle is nonzero, so `z⁻¹` there is the genuine
reciprocal $1/z$.

Source: Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex
Field*](https://www.jirka.org/ca/ca.pdf#page=209), v1.10, §9.1, Exercise 9.1.2, p. 209
(not read; unverified). -/
theorem exists_one_le_norm_polynomial_sub_inv_on_circle (P : ℂ[X]) :
    ∃ z ∈ sphere (0 : ℂ) 1, 1 ≤ ‖P.eval z - z⁻¹‖ := by
  by_contra! h
  have hinv : ContinuousOn (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) 1) :=
    continuousOn_id.inv₀ fun z hz => by
      rintro rfl
      simp at hz
  have hpc : ContinuousOn (fun z : ℂ => P.eval z) (sphere (0 : ℂ) 1) :=
    P.differentiable.continuous.continuousOn
  have hc : ContinuousOn (fun z : ℂ => P.eval z - z⁻¹) (sphere (0 : ℂ) 1) := hpc.sub hinv
  have hlt := circleIntegral.norm_integral_lt_of_norm_le_const_of_lt zero_lt_one
    hc (fun z hz => (h z hz).le) ⟨1, by simp, h 1 (by simp)⟩
  have hpoly : (∮ z in C(0, 1), P.eval z) = 0 :=
    P.differentiable.diffContOnCl.circleIntegral_eq_zero zero_le_one
  have hrec : (∮ z in C(0, 1), z⁻¹) = 2 * π * I := by
    simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1) (by simp)
  rw [circleIntegral.integral_sub (hpc.circleIntegrable zero_le_one)
    (hinv.circleIntegrable zero_le_one), hpoly, hrec, zero_sub, norm_neg] at hlt
  have hn : ‖2 * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos pi_pos]
  rw [hn] at hlt
  linarith

end Complex
