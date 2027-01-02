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

/-!
# Normal modes of the Taylor–Goldstein equation

Linear normal modes of an inviscid, incompressible, stratified parallel shear flow between two
rigid walls, with Rayleigh's equation as the unstratified case.

## i. Overview

Consider a parallel shear flow with velocity profile `U` between the walls `y = a` and `y = b`,
with `a < b`, in a Boussinesq fluid whose squared buoyancy frequency is `N2`. The motivating ansatz
seeks small two-dimensional disturbances whose stream function is the real part of
`φ y * exp (i * k * (x - c * t))`, with a real wavenumber `k ≠ 0` and a complex phase speed `c`
such that `U y - c` does not vanish on `[a, b]`. The linearised equations then reduce to the
Taylor–Goldstein equation
`(U - c) * (φ'' - k ^ 2 * φ) - U'' * φ + N2 * φ / (U - c) = 0` on `[a, b]` for the amplitude `φ`,
together with `φ a = 0` and `φ b = 0`; with `N2 = 0` it is Rayleigh's equation. For `k > 0` such a
disturbance would grow in time exactly when `0 < c.im`. This motivation is not formalised.

`TaylorGoldsteinMode a b k U N2 c φ` records, for `U` and `φ` twice continuously differentiable and
`N2` continuous on `[a, b]`, a solution of this boundary-value problem that is not identically
zero, with `c.im ≠ 0`. In that case `U y - c` never vanishes, so the equation involves
no division by zero. All derivatives are taken within `[a, b]`, so they are one-sided at the walls.
The predicate also allows `k = 0`. This is a formal case of the equation only: the reduction above
needs `k ≠ 0`, and at `k = 0` the ansatz does not depend on `c`.

## ii. Key results

- `FluidDynamics.HydrodynamicStability.TaylorGoldsteinMode`: a normal mode of the
  Taylor–Goldstein problem with a non-real phase speed.
- `FluidDynamics.HydrodynamicStability.RayleighMode`: the unstratified case, with `N2` identically
  zero.
- `FluidDynamics.HydrodynamicStability.TaylorGoldsteinMode.ofReal_sub_ne_zero`: for a normal mode,
  `U y - c` does not vanish at any real `y`.

## iii. Table of contents

- A. The Taylor–Goldstein problem
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set

/-! ### A. The Taylor–Goldstein problem -/

/-- A normal mode of the Taylor–Goldstein problem on `[a, b]`, where `a < b`, with real wavenumber
`k` (possibly zero), velocity profile `U`, squared buoyancy frequency `N2` and non-real phase speed
`c`. The profile `U` is twice continuously differentiable on `[a, b]` and `N2` is continuous on
`[a, b]`. The amplitude `φ` is twice continuously differentiable on `[a, b]`, satisfies
`(U - c) * (φ'' - k ^ 2 * φ) - U'' * φ + N2 * φ / (U - c) = 0` at every point of `[a, b]`
(derivatives within `[a, b]`), vanishes at both walls and is not identically zero on `[a, b]`. -/
structure TaylorGoldsteinMode (a b k : ℝ) (U N2 : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop where
  /-- The lower wall lies strictly below the upper wall: `a < b`. -/
  lt : a < b
  /-- The velocity profile is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_U : ContDiffOn ℝ 2 U (Icc a b)
  /-- The squared buoyancy frequency is continuous on `[a, b]`. -/
  continuousOn_N2 : ContinuousOn N2 (Icc a b)
  /-- The amplitude is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_φ : ContDiffOn ℝ 2 φ (Icc a b)
  /-- The phase speed is not real. -/
  im_ne_zero : c.im ≠ 0
  /-- The Taylor–Goldstein equation on `[a, b]`. -/
  equation : ∀ y ∈ Icc a b,
    ((U y : ℂ) - c) * (iteratedDerivWithin 2 φ (Icc a b) y - (k : ℂ) ^ 2 * φ y)
      - ((iteratedDerivWithin 2 U (Icc a b) y : ℝ) : ℂ) * φ y
      + (N2 y : ℂ) * φ y / ((U y : ℂ) - c) = 0
  /-- The amplitude vanishes at the lower wall. -/
  left : φ a = 0
  /-- The amplitude vanishes at the upper wall. -/
  right : φ b = 0
  /-- The amplitude is not identically zero on `[a, b]`. -/
  exists_ne_zero : ∃ y ∈ Icc a b, φ y ≠ 0

/-- A normal mode of Rayleigh's problem: a normal mode of the Taylor–Goldstein problem whose
squared buoyancy frequency `N2` is identically zero. All the other conditions of
`TaylorGoldsteinMode` are kept, the non-real phase speed included. -/
abbrev RayleighMode (a b k : ℝ) (U : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop :=
  TaylorGoldsteinMode a b k U (fun _ => 0) c φ

namespace TaylorGoldsteinMode

variable {a b k : ℝ} {U N2 : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ}

/-- For a normal mode of the Taylor–Goldstein problem on `[a, b]`, whose phase speed `c` is not
real, `U y - c` is nonzero for every real `y`, inside or outside `[a, b]`. -/
lemma ofReal_sub_ne_zero (h : TaylorGoldsteinMode a b k U N2 c φ) (y : ℝ) :
    (U y : ℂ) - c ≠ 0 := by
  intro h0
  apply h.im_ne_zero
  have := congrArg Complex.im h0
  simpa using this

end TaylorGoldsteinMode

end FluidDynamics.HydrodynamicStability
