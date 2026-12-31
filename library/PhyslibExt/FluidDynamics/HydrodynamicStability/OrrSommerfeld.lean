/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normal modes of the Orr–Sommerfeld equation

Normal modes of the Orr–Sommerfeld equation for a viscous parallel shear flow between two rigid
walls, and the two-dimensional mode with the same amplitude at a Reynolds number that is at most
the original one.

## i. Overview

The Orr–Sommerfeld equation is motivated by the following ansatz. A parallel shear flow with
velocity `U y` in the `x` direction between the walls `y = a` and `y = b` is disturbed by a small
normal mode proportional to `exp (i * (α * x + β * z - α * c * t))`, and `φ` stands for the
amplitude of its wall-normal velocity in the linearised incompressible Navier–Stokes equations in
dimensionless form, with Reynolds number `Re`. This module takes the Orr–Sommerfeld equation as its
definition: it neither derives the equation from the Navier–Stokes equations nor constructs the
velocity and pressure of a full disturbance. `OrrSommerfeldMode a b α β Re U c φ` records, for
`a < b`, `α > 0`, `Re > 0` and a profile `U` that is twice continuously differentiable on `[a, b]`,
a solution `φ` on `[a, b]`, with derivatives taken within `[a, b]`, that is four times continuously
differentiable on `[a, b]`, is not identically zero there, and vanishes together with its first
derivative at both walls.

The spanwise wavenumber `β` enters the equation only through `α ^ 2 + β ^ 2`, and the Reynolds
number only through `α * Re`. Let `α > 0`, `Re > 0` and `κ = √(α ^ 2 + β ^ 2)`. A mode with
wavenumbers `(α, β)` at Reynolds number `Re` is then also a mode with wavenumbers `(κ, 0)` at
Reynolds number `α * Re / κ`, on the same interval and with the same profile, phase speed and
amplitude. This is the Orr–Sommerfeld form of the transformation of H. B. Squire (1933) (not read;
unverified). It holds for every real `β`, including `β = 0`. The new Reynolds number is at most
`Re`: it equals `Re` when `β = 0` and is strictly smaller when `β ≠ 0`.

## ii. Key results

- `FluidDynamics.HydrodynamicStability.OrrSommerfeldMode`: a normal mode of the Orr–Sommerfeld
  problem with no-slip walls.
- `FluidDynamics.HydrodynamicStability.OrrSommerfeldMode.squire`: a mode with any spanwise
  wavenumber gives a two-dimensional mode on the same interval with the same profile, phase speed
  and amplitude.
- `FluidDynamics.HydrodynamicStability.squire_reynolds_le`: for `α > 0` and `Re ≥ 0`, the reduced
  Reynolds number `α * Re / √(α ^ 2 + β ^ 2)` is at most `Re`.
- `FluidDynamics.HydrodynamicStability.squire_reynolds_eq_iff`: the two Reynolds numbers agree
  exactly when `β = 0`, for `α > 0` and `Re > 0`.

## iii. Table of contents

- A. The Orr–Sommerfeld problem
- B. The reduced Reynolds number
- C. Reduction to two-dimensional modes
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set

/-! ### A. The Orr–Sommerfeld problem -/

/-- A normal mode of the Orr–Sommerfeld problem on `[a, b]`, where `a < b`, for the velocity
profile `U`, with streamwise wavenumber `α > 0`, spanwise wavenumber `β`, Reynolds number `Re > 0`
and complex phase speed `c`. The amplitude `φ` is four times continuously differentiable on
`[a, b]`, satisfies there
`(U - c) * (φ'' - (α ^ 2 + β ^ 2) * φ) - U'' * φ =
  (φ'''' - 2 * (α ^ 2 + β ^ 2) * φ'' + (α ^ 2 + β ^ 2) ^ 2 * φ) / (i * α * Re)`
(derivatives within `[a, b]`), vanishes together with its first derivative at both walls, and is
not identically zero on `[a, b]`. The profile `U` is twice continuously differentiable on
`[a, b]`.

The motivating ansatz is a disturbance proportional to `exp (i * (α * x + β * z - α * c * t))` of
the parallel flow with velocity `U y` in the `x` direction, under the linearised incompressible
Navier–Stokes equations; `φ` is then interpreted as the amplitude of its wall-normal velocity. The
structure only records the boundary value problem for `φ`: it does not provide the other velocity
components or the pressure of such a disturbance. -/
structure OrrSommerfeldMode (a b α β Re : ℝ) (U : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop where
  /-- The walls are distinct, with `a` below `b`. -/
  lt : a < b
  /-- The streamwise wavenumber is positive. -/
  α_pos : 0 < α
  /-- The Reynolds number is positive. -/
  re_pos : 0 < Re
  /-- The velocity profile is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_U : ContDiffOn ℝ 2 U (Icc a b)
  /-- The amplitude is four times continuously differentiable on `[a, b]`. -/
  contDiffOn_φ : ContDiffOn ℝ 4 φ (Icc a b)
  /-- The Orr–Sommerfeld equation on `[a, b]`, with derivatives taken within `[a, b]`. -/
  equation : ∀ y ∈ Icc a b,
    ((U y : ℂ) - c) *
        (iteratedDerivWithin 2 φ (Icc a b) y - ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * φ y)
      - ((iteratedDerivWithin 2 U (Icc a b) y : ℝ) : ℂ) * φ y
    = (iteratedDerivWithin 4 φ (Icc a b) y
        - 2 * ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * iteratedDerivWithin 2 φ (Icc a b) y
        + ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) ^ 2 * φ y) / (Complex.I * (α : ℂ) * (Re : ℂ))
  /-- The amplitude vanishes at the lower wall. -/
  left : φ a = 0
  /-- The amplitude vanishes at the upper wall. -/
  right : φ b = 0
  /-- The derivative of the amplitude, taken within `[a, b]`, vanishes at the lower wall. -/
  deriv_left : derivWithin φ (Icc a b) a = 0
  /-- The derivative of the amplitude, taken within `[a, b]`, vanishes at the upper wall. -/
  deriv_right : derivWithin φ (Icc a b) b = 0
  /-- The amplitude is not identically zero on `[a, b]`. -/
  exists_ne_zero : ∃ y ∈ Icc a b, φ y ≠ 0

/-! ### B. The reduced Reynolds number -/

variable {α β Re : ℝ}

/-- For `α > 0`, the total wavenumber `√(α ^ 2 + β ^ 2)` is positive. -/
lemma sqrt_sq_add_sq_pos (hα : 0 < α) (β : ℝ) : 0 < √(α ^ 2 + β ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- For `α > 0` and `Re ≥ 0`, the reduced Reynolds number `α * Re / √(α ^ 2 + β ^ 2)` is at most
`Re`. -/
lemma squire_reynolds_le (hα : 0 < α) (β : ℝ) (hRe : 0 ≤ Re) :
    α * Re / √(α ^ 2 + β ^ 2) ≤ Re := by
  have hle : α ≤ √(α ^ 2 + β ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg β])
  rw [div_le_iff₀ (sqrt_sq_add_sq_pos hα β), mul_comm Re]
  exact mul_le_mul_of_nonneg_right hle hRe

/-- For `α > 0` and `Re > 0`, the reduced Reynolds number `α * Re / √(α ^ 2 + β ^ 2)` equals `Re`
exactly when `β = 0`. -/
lemma squire_reynolds_eq_iff (hα : 0 < α) (hRe : 0 < Re) :
    α * Re / √(α ^ 2 + β ^ 2) = Re ↔ β = 0 := by
  rw [div_eq_iff (sqrt_sq_add_sq_pos hα β).ne', mul_comm Re, mul_left_inj' hRe.ne', eq_comm,
    Real.sqrt_eq_iff_mul_self_eq_of_pos hα]
  constructor
  · intro h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · rintro rfl
    ring

/-! ### C. Reduction to two-dimensional modes -/

/-- If `φ` is an Orr–Sommerfeld mode on `[a, b]` for the profile `U` and phase speed `c`, with
wavenumbers `α` and `β` at Reynolds number `Re`, then the same `φ` is an Orr–Sommerfeld mode on the
same interval `[a, b]` for the same `U` and `c`, with streamwise wavenumber `√(α ^ 2 + β ^ 2)` and
spanwise wavenumber `0`, at Reynolds number `α * Re / √(α ^ 2 + β ^ 2)`. The case `β = 0` is
included. -/
theorem OrrSommerfeldMode.squire {a b : ℝ} {U : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ}
    (h : OrrSommerfeldMode a b α β Re U c φ) :
    OrrSommerfeldMode a b (√(α ^ 2 + β ^ 2)) 0 (α * Re / √(α ^ 2 + β ^ 2)) U c φ := by
  have hκ : 0 < √(α ^ 2 + β ^ 2) := sqrt_sq_add_sq_pos h.α_pos β
  have hsq : ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) ^ 2 + ((0 : ℝ) : ℂ) ^ 2 = (α : ℂ) ^ 2 + (β : ℂ) ^ 2 := by
    have : √(α ^ 2 + β ^ 2) ^ 2 + 0 ^ 2 = α ^ 2 + β ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    exact_mod_cast this
  have hmul : Complex.I * ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) * ((α * Re / √(α ^ 2 + β ^ 2) : ℝ) : ℂ)
      = Complex.I * (α : ℂ) * (Re : ℂ) := by
    have : √(α ^ 2 + β ^ 2) * (α * Re / √(α ^ 2 + β ^ 2)) = α * Re := mul_div_cancel₀ _ hκ.ne'
    rw [mul_assoc, mul_assoc]
    exact congrArg (Complex.I * ·) (by exact_mod_cast this)
  exact
    { lt := h.lt
      α_pos := hκ
      re_pos := div_pos (mul_pos h.α_pos h.re_pos) hκ
      contDiffOn_U := h.contDiffOn_U
      contDiffOn_φ := h.contDiffOn_φ
      equation := fun y hy => by
        rw [hsq, hmul]
        exact h.equation y hy
      left := h.left
      right := h.right
      deriv_left := h.deriv_left
      deriv_right := h.deriv_right
      exists_ne_zero := h.exists_ne_zero }

end FluidDynamics.HydrodynamicStability
