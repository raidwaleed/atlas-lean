/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.OrrSommerfeld
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Non-decaying three-dimensional modes reduce to two-dimensional ones

Normal modes of the linearised incompressible Navier–Stokes equations about a parallel shear flow
between two no-slip walls, and the reduction of every unstable or neutral three-dimensional mode to
a two-dimensional mode with the same phase speed at a Reynolds number that is at most the original
one.

## i. Overview

The basic flow has velocity `U y` in the `x` direction between the walls `y = a` and `y = b`. A
normal mode of its linearised incompressible Navier–Stokes equations, in dimensionless form with
Reynolds number `Re`, has velocity components `u`, `v`, `w` in the `x`, `y`, `z` directions and
pressure `p`, each a function of `y` times `exp (i * (α * x + β * z - α * c * t))`.
`NavierStokesMode a b α β Re U c u v w p` records the resulting system of ordinary differential
equations on `[a, b]`, with derivatives taken within `[a, b]`, the no-slip conditions and the
requirement that the mode is not identically zero, for `a < b`, `α > 0`, `Re > 0`, a profile `U`
that is continuously differentiable on `[a, b]`, amplitudes `u`, `v`, `w` that are twice
continuously differentiable on `[a, b]` and a pressure amplitude `p` that is continuously
differentiable on `[a, b]`. That system is the definition used here; its derivation from the
partial differential equations is not formalised. As `α > 0`, the mode grows in time exactly when
`0 < c.im`, and it is then called unstable. It is called neutral when `c.im = 0` and non-decaying
when `0 ≤ c.im`.

Let `κ = √(α ^ 2 + β ^ 2)`. The fields `(α * u + β * w) / κ`, `v`, `0` and `κ * p / α` satisfy the
same system with wavenumbers `(κ, 0)` and Reynolds number `α * Re / κ`, with the same `U` and `c`.
They could all vanish although the original mode does not, namely when `v = 0` and
`α * u + β * w = 0`; the equations then force `p = 0`. This cannot happen if `0 ≤ c.im`: when
`v = 0`, the combination `η = β * u - α * w` satisfies
`η'' = (α ^ 2 + β ^ 2 + i * α * Re * (U - c)) * η` and vanishes at both walls. The real part of
`conj η * η''` is then nonnegative, so the derivative of `‖η‖ ^ 2` is monotone; it vanishes at the
walls, which forces `η = 0`; together with `α * u + β * w = 0` this gives `u = w = 0`, and then
`p = 0`.

Hence every non-decaying mode gives a two-dimensional mode with the same phase speed at a Reynolds
number that is at most the original one, and strictly smaller when `β ≠ 0`. For unstable modes this
is Squire's theorem, after H. B. Squire (1933) (not read; unverified). It follows that the set of
Reynolds numbers with an unstable mode and the set of those with an unstable two-dimensional mode
have the same infimum, and likewise for neutral modes and for non-decaying modes. None of these
sets is shown to be nonempty, no infimum is shown to be attained, and the infima for unstable and
for neutral modes are not compared with each other. If one set of such a pair is empty, so is the
other, and both infima are `0` by the convention for `sInf` on `ℝ`.

If `U` is twice continuously differentiable on `[a, b]` and `v` is not identically zero there, then
`v` is also a mode of the Orr–Sommerfeld problem of
`PhyslibExt.FluidDynamics.HydrodynamicStability.OrrSommerfeld`.

## ii. Key results

- `FluidDynamics.HydrodynamicStability.NavierStokesMode`: a normal mode of the linearised
  incompressible Navier–Stokes equations about a parallel shear flow with no-slip walls.
- `FluidDynamics.HydrodynamicStability.NavierStokesMode.exists_v_ne_zero`: a mode with
  `0 ≤ c.im` has a wall-normal velocity that is not identically zero.
- `FluidDynamics.HydrodynamicStability.NavierStokesMode.two_dimensional`: a mode whose wall-normal
  velocity is not identically zero gives a two-dimensional mode.
- `FluidDynamics.HydrodynamicStability.NavierStokesMode.squire_of_im_nonneg`: every mode with
  `0 ≤ c.im` gives a two-dimensional mode with the same phase speed at a Reynolds number that is at
  most the original one.
- `FluidDynamics.HydrodynamicStability.NavierStokesMode.squire`: every unstable mode gives an
  unstable two-dimensional mode at a Reynolds number that is at most the original one.
- `FluidDynamics.HydrodynamicStability.sInf_modeReynoldsTwoDim`: for a set `C` of phase speeds with
  nonnegative imaginary part, the set of Reynolds numbers with a two-dimensional mode whose phase
  speed is in `C` and the set of those with any mode whose phase speed is in `C` have the same
  infimum.
- `FluidDynamics.HydrodynamicStability.sInf_unstableReynoldsTwoDim`: the set of Reynolds numbers
  with an unstable two-dimensional mode and the set of those with any unstable mode have the same
  infimum.
- `FluidDynamics.HydrodynamicStability.sInf_neutralReynoldsTwoDim` and
  `FluidDynamics.HydrodynamicStability.sInf_nonDecayingReynoldsTwoDim`: the same for neutral modes
  and for non-decaying modes.
- `FluidDynamics.HydrodynamicStability.NavierStokesMode.orrSommerfeldMode`: if `U` is twice
  continuously differentiable on `[a, b]` and the wall-normal velocity is not identically zero
  there, then the wall-normal velocity is a mode of the Orr–Sommerfeld problem.

## iii. Table of contents

- A. The normal-mode equations
- B. Calculus on a closed interval
- C. The wall-normal velocity of a non-decaying mode
- D. Reduction to two-dimensional modes
- E. Infima of Reynolds numbers
- F. The Orr–Sommerfeld equation
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set
open scoped ComplexConjugate

/-! ### A. The normal-mode equations -/

/-- A normal mode, on `[a, b]` with `a < b`, of the linearised incompressible Navier–Stokes
equations about the parallel flow with velocity `U y` in the `x` direction, with streamwise
wavenumber `α > 0`, spanwise wavenumber `β`, Reynolds number `Re > 0` and complex phase speed `c`.
The functions `u`, `v`, `w` are the amplitudes of the velocity components in the `x`, `y`, `z`
directions and `p` is the amplitude of the pressure, each multiplying
`exp (i * (α * x + β * z - α * c * t))`. On `[a, b]`, with derivatives taken within `[a, b]`, they
satisfy
- `i * α * (U - c) * u + U' * v = -i * α * p + (u'' - (α ^ 2 + β ^ 2) * u) / Re`,
- `i * α * (U - c) * v = -p' + (v'' - (α ^ 2 + β ^ 2) * v) / Re`,
- `i * α * (U - c) * w = -i * β * p + (w'' - (α ^ 2 + β ^ 2) * w) / Re`,
- `i * α * u + v' + i * β * w = 0`.

The velocity vanishes at both walls, and `u`, `v`, `w`, `p` are not all identically zero on
`[a, b]`. On `[a, b]`, `u`, `v`, `w` are twice continuously differentiable and `U`, `p` are
continuously differentiable. The structure records this boundary value problem for the amplitudes;
its derivation from the partial differential equations is not part of it. -/
structure NavierStokesMode (a b α β Re : ℝ) (U : ℝ → ℝ) (c : ℂ) (u v w p : ℝ → ℂ) : Prop where
  /-- The walls are distinct, with `a` below `b`. -/
  lt : a < b
  /-- The streamwise wavenumber is positive. -/
  α_pos : 0 < α
  /-- The Reynolds number is positive. -/
  re_pos : 0 < Re
  /-- The velocity profile is continuously differentiable on `[a, b]`. -/
  contDiffOn_U : ContDiffOn ℝ 1 U (Icc a b)
  /-- The streamwise velocity amplitude is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_u : ContDiffOn ℝ 2 u (Icc a b)
  /-- The wall-normal velocity amplitude is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_v : ContDiffOn ℝ 2 v (Icc a b)
  /-- The spanwise velocity amplitude is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_w : ContDiffOn ℝ 2 w (Icc a b)
  /-- The pressure amplitude is continuously differentiable on `[a, b]`. -/
  contDiffOn_p : ContDiffOn ℝ 1 p (Icc a b)
  /-- The streamwise momentum equation on `[a, b]`. -/
  momentum_x : ∀ y ∈ Icc a b,
    Complex.I * (α : ℂ) * ((U y : ℂ) - c) * u y + ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v y
      = -(Complex.I * (α : ℂ) * p y)
        + (iteratedDerivWithin 2 u (Icc a b) y - ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * u y) / (Re : ℂ)
  /-- The wall-normal momentum equation on `[a, b]`. -/
  momentum_y : ∀ y ∈ Icc a b,
    Complex.I * (α : ℂ) * ((U y : ℂ) - c) * v y
      = -derivWithin p (Icc a b) y
        + (iteratedDerivWithin 2 v (Icc a b) y - ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * v y) / (Re : ℂ)
  /-- The spanwise momentum equation on `[a, b]`. -/
  momentum_z : ∀ y ∈ Icc a b,
    Complex.I * (α : ℂ) * ((U y : ℂ) - c) * w y
      = -(Complex.I * (β : ℂ) * p y)
        + (iteratedDerivWithin 2 w (Icc a b) y - ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * w y) / (Re : ℂ)
  /-- The continuity equation on `[a, b]`. -/
  continuity : ∀ y ∈ Icc a b,
    Complex.I * (α : ℂ) * u y + derivWithin v (Icc a b) y + Complex.I * (β : ℂ) * w y = 0
  /-- The streamwise velocity vanishes at the lower wall. -/
  u_left : u a = 0
  /-- The streamwise velocity vanishes at the upper wall. -/
  u_right : u b = 0
  /-- The wall-normal velocity vanishes at the lower wall. -/
  v_left : v a = 0
  /-- The wall-normal velocity vanishes at the upper wall. -/
  v_right : v b = 0
  /-- The spanwise velocity vanishes at the lower wall. -/
  w_left : w a = 0
  /-- The spanwise velocity vanishes at the upper wall. -/
  w_right : w b = 0
  /-- The mode is not identically zero on `[a, b]`. -/
  exists_ne_zero : ∃ y ∈ Icc a b, u y ≠ 0 ∨ v y ≠ 0 ∨ w y ≠ 0 ∨ p y ≠ 0

variable {a b α β Re : ℝ} {U : ℝ → ℝ} {c : ℂ} {u v w p : ℝ → ℂ}

/-! ### B. Calculus on a closed interval -/

/-- Let `a < b` and `y ∈ [a, b]`. If `f` is twice continuously differentiable on `[a, b]`, then its
first derivative within `[a, b]` has the second iterated derivative of `f` within `[a, b]` at `y`
as its derivative within `[a, b]` at `y`. -/
private lemma hasDerivWithinAt_derivWithin {f : ℝ → ℂ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {y : ℝ} (hy : y ∈ Icc a b) :
    HasDerivWithinAt (derivWithin f (Icc a b)) (iteratedDerivWithin 2 f (Icc a b) y)
      (Icc a b) y := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (h1.differentiableOn one_ne_zero y hy).hasDerivWithinAt

/-- Let `a < b` and `y ∈ [a, b]`. If `f` and `g` are twice continuously differentiable on `[a, b]`,
then the second derivative within `[a, b]` of `r * f + s * g` at `y` is the same linear combination
of the second derivatives of `f` and `g` within `[a, b]` at `y`. -/
private lemma iteratedDerivWithin_two_comb {f g : ℝ → ℂ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b)) (r s : ℂ) {y : ℝ}
    (hy : y ∈ Icc a b) :
    iteratedDerivWithin 2 (fun x => r * f x + s * g x) (Icc a b) y
      = r * iteratedDerivWithin 2 f (Icc a b) y + s * iteratedDerivWithin 2 g (Icc a b) y := by
  rw [iteratedDerivWithin_fun_add hy (uniqueDiffOn_Icc hab)
    ((contDiffOn_const.mul hf) y hy) ((contDiffOn_const.mul hg) y hy)]
  simp

/-- Let `a < b`. A function that is differentiable on `[a, b]`, and whose derivative within
`[a, b]` agrees there with a function that is `n` times continuously differentiable on `[a, b]`, is
`n + 1` times continuously differentiable on `[a, b]`. -/
private lemma contDiffOn_succ_of_eqOn_derivWithin {f g : ℝ → ℂ} {n : ℕ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Icc a b)) (hfg : EqOn (derivWithin f (Icc a b)) g (Icc a b))
    (hg : ContDiffOn ℝ n g (Icc a b)) : ContDiffOn ℝ (n + 1) f (Icc a b) :=
  (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).2 ⟨hf, by simp, hg.congr hfg⟩

/-- Let `a < b`. If `f` is twice continuously differentiable on `[a, b]`, vanishes at both ends, and
the real part of `conj f * f''` is nonnegative on `[a, b]`, with the second derivative taken within
`[a, b]`, then `f` vanishes on `[a, b]`. -/
private lemma eq_zero_of_nonneg_re_conj_mul {f : ℝ → ℂ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (h : ∀ y ∈ Icc a b, 0 ≤ (conj (f y) * iteratedDerivWithin 2 f (Icc a b) y).re) :
    ∀ y ∈ Icc a b, f y = 0 := by
  set f' := derivWithin f (Icc a b)
  set f'' := iteratedDerivWithin 2 f (Icc a b)
  have d0 : ∀ y ∈ Icc a b, HasDerivWithinAt f (f' y) (Icc a b) y := fun y hy =>
    (hf.differentiableOn two_ne_zero y hy).hasDerivWithinAt
  have d1 : ∀ y ∈ Icc a b, HasDerivWithinAt f' (f'' y) (Icc a b) y := fun y hy =>
    hasDerivWithinAt_derivWithin hab hf hy
  have reD : ∀ {g : ℝ → ℂ} {g' : ℂ} {y : ℝ}, HasDerivWithinAt g g' (Icc a b) y →
      HasDerivWithinAt (fun x => (g x).re) g'.re (Icc a b) y := fun hg =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hg
  have imD : ∀ {g : ℝ → ℂ} {g' : ℂ} {y : ℝ}, HasDerivWithinAt g g' (Icc a b) y →
      HasDerivWithinAt (fun x => (g x).im) g'.im (Icc a b) y := fun hg =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt _ hg
  have mono : ∀ {g g' : ℝ → ℝ}, (∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y) →
      (∀ y ∈ Icc a b, 0 ≤ g' y) → MonotoneOn g (Icc a b) := fun hg hg' =>
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun y hy => (hg y hy).continuousWithinAt)
      (fun y hy => (hg y (interior_subset hy)).mono interior_subset)
      (fun y hy => hg' y (interior_subset hy))
  -- `F` is half the derivative of `G = ‖f‖ ^ 2`; it is monotone and vanishes at `a`.
  let F : ℝ → ℝ := fun x => (f x).re * (f' x).re + (f x).im * (f' x).im
  have F_mono : MonotoneOn F (Icc a b) :=
    mono (fun y hy => ((reD (d0 y hy)).mul (reD (d1 y hy))).add
      ((imD (d0 y hy)).mul (imD (d1 y hy)))) fun y hy => by
        have := h y hy
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at this
        nlinarith [mul_self_nonneg (f' y).re, mul_self_nonneg (f' y).im]
  have F_nonneg : ∀ y ∈ Icc a b, 0 ≤ F y := fun y hy => by
    have := F_mono (left_mem_Icc.2 hab.le) hy hy.1
    simpa [F, ha] using this
  -- `G` is monotone, nonnegative, and vanishes at `b`.
  let G : ℝ → ℝ := fun x => (f x).re * (f x).re + (f x).im * (f x).im
  have G_mono : MonotoneOn G (Icc a b) :=
    mono (fun y hy => ((reD (d0 y hy)).mul (reD (d0 y hy))).add
      ((imD (d0 y hy)).mul (imD (d0 y hy)))) fun y hy => by
        have := F_nonneg y hy
        simp only [F] at this
        linarith
  intro y hy
  have hG : G y ≤ 0 := by
    have := G_mono hy (right_mem_Icc.2 hab.le) hy.2
    simpa [G, hb] using this
  rw [← Complex.normSq_eq_zero, Complex.normSq_apply]
  exact le_antisymm hG (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

namespace NavierStokesMode

/-! ### C. The wall-normal velocity of a non-decaying mode -/

/-- The wall-normal velocity `v` of a mode with `0 ≤ c.im` is not identically zero on `[a, b]`. In
particular this holds for every unstable mode, that is, when `0 < c.im`. -/
lemma exists_v_ne_zero (h : NavierStokesMode a b α β Re U c u v w p) (hc : 0 ≤ c.im) :
    ∃ y ∈ Icc a b, v y ≠ 0 := by
  by_contra! hv
  have hα : (α : ℂ) ≠ 0 := by exact_mod_cast h.α_pos.ne'
  have hRe : (Re : ℂ) ≠ 0 := by exact_mod_cast h.re_pos.ne'
  have hκ : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by
    have : α ^ 2 + β ^ 2 ≠ 0 := by
      have := h.α_pos
      positivity
    exact_mod_cast this
  -- The combination `β * u - α * w` vanishes.
  have hη : ∀ y ∈ Icc a b, (β : ℂ) * u y + (-α : ℂ) * w y = 0 := by
    refine eq_zero_of_nonneg_re_conj_mul (f := fun y => (β : ℂ) * u y + (-α : ℂ) * w y) h.lt
      ((contDiffOn_const.mul h.contDiffOn_u).add (contDiffOn_const.mul h.contDiffOn_w))
      (by simp [h.u_left, h.w_left]) (by simp [h.u_right, h.w_right]) fun y hy => ?_
    have e : iteratedDerivWithin 2 (fun y => (β : ℂ) * u y + (-α : ℂ) * w y) (Icc a b) y
        = ((α : ℂ) ^ 2 + (β : ℂ) ^ 2 + Complex.I * α * Re * (U y - c))
          * ((β : ℂ) * u y + (-α : ℂ) * w y) := by
      rw [iteratedDerivWithin_two_comb h.lt h.contDiffOn_u h.contDiffOn_w _ _ hy]
      have h1 := h.momentum_x y hy
      have h3 := h.momentum_z y hy
      rw [hv y hy] at h1
      field_simp at h1 h3
      linear_combination -(β : ℂ) * h1 + (α : ℂ) * h3
    rw [e]
    set η : ℂ := (β : ℂ) * u y + (-α : ℂ) * w y
    have hη : conj η * (((α : ℂ) ^ 2 + (β : ℂ) ^ 2 + Complex.I * α * Re * (U y - c)) * η)
        = ((α : ℂ) ^ 2 + (β : ℂ) ^ 2 + Complex.I * α * Re * (U y - c))
          * (Complex.normSq η : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    have hre : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2 + Complex.I * α * Re * (U y - c)).re
        = α ^ 2 + β ^ 2 + α * Re * c.im := by
      simp [pow_two]
    rw [hη, Complex.re_mul_ofReal, hre]
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    have := h.α_pos
    have := h.re_pos
    positivity
  -- By continuity, `α * u + β * w` vanishes as well.
  have hs : ∀ y ∈ Icc a b, (α : ℂ) * u y + (β : ℂ) * w y = 0 := fun y hy => by
    have hv' : derivWithin v (Icc a b) y = 0 := by
      rw [derivWithin_congr (f := fun _ => 0) hv (hv y hy)]
      simp
    have h4 := h.continuity y hy
    rw [hv'] at h4
    have h0 : Complex.I * ((α : ℂ) * u y + (β : ℂ) * w y) = 0 := by linear_combination h4
    exact (mul_eq_zero.1 h0).resolve_left Complex.I_ne_zero
  have hu : ∀ y ∈ Icc a b, u y = 0 := fun y hy => by
    have : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * u y = 0 := by
      linear_combination (α : ℂ) * hs y hy + (β : ℂ) * hη y hy
    exact (mul_eq_zero.1 this).resolve_left hκ
  have hw : ∀ y ∈ Icc a b, w y = 0 := fun y hy => by
    have : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * w y = 0 := by
      linear_combination (β : ℂ) * hs y hy - (α : ℂ) * hη y hy
    exact (mul_eq_zero.1 this).resolve_left hκ
  have hp : ∀ y ∈ Icc a b, p y = 0 := fun y hy => by
    have hu2 : iteratedDerivWithin 2 u (Icc a b) y = 0 := by
      rw [iteratedDerivWithin_congr (g := fun _ => 0) hu hy]
      simp
    have h1 := h.momentum_x y hy
    rw [hu2, hu y hy, hv y hy] at h1
    have h0 : Complex.I * (α : ℂ) * p y = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero Complex.I_ne_zero hα)
  obtain ⟨y, hy, hne⟩ := h.exists_ne_zero
  simp [hu y hy, hv y hy, hw y hy, hp y hy] at hne

/-! ### D. Reduction to two-dimensional modes -/

/-- Let `(u, v, w, p)` be a mode on `[a, b]` with wavenumbers `α` and `β` at Reynolds number `Re`,
and suppose that `v` is not identically zero on `[a, b]`. With `κ = √(α ^ 2 + β ^ 2)`, the fields
`(α * u + β * w) / κ`, `v`, `0` and `κ * p / α` form a mode on `[a, b]` with wavenumbers `κ` and `0`
at Reynolds number `α * Re / κ`, for the same profile `U` and phase speed `c`. -/
lemma two_dimensional (h : NavierStokesMode a b α β Re U c u v w p)
    (hv : ∃ y ∈ Icc a b, v y ≠ 0) :
    NavierStokesMode a b (√(α ^ 2 + β ^ 2)) 0 (α * Re / √(α ^ 2 + β ^ 2)) U c
      (fun y => ((α : ℂ) * u y + (β : ℂ) * w y) / ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ)) v (fun _ => 0)
      (fun y => ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) * p y / (α : ℂ)) := by
  have hκ : 0 < √(α ^ 2 + β ^ 2) := sqrt_sq_add_sq_pos h.α_pos β
  have hsq : ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) ^ 2 = (α : ℂ) ^ 2 + (β : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + β ^ 2)
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast h.α_pos.ne'
  have hRec : (Re : ℂ) ≠ 0 := by exact_mod_cast h.re_pos.ne'
  have hκc : ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  set κ : ℝ := √(α ^ 2 + β ^ 2)
  exact
    { lt := h.lt
      α_pos := hκ
      re_pos := div_pos (mul_pos h.α_pos h.re_pos) hκ
      contDiffOn_U := h.contDiffOn_U
      contDiffOn_u := ((contDiffOn_const.mul h.contDiffOn_u).add
        (contDiffOn_const.mul h.contDiffOn_w)).div_const _
      contDiffOn_v := h.contDiffOn_v
      contDiffOn_w := contDiffOn_const
      contDiffOn_p := (contDiffOn_const.mul h.contDiffOn_p).div_const _
      momentum_x := fun y hy => by
        have e : iteratedDerivWithin 2 (fun y => ((α : ℂ) * u y + β * w y) / (κ : ℂ)) (Icc a b) y
            = (α * iteratedDerivWithin 2 u (Icc a b) y
              + β * iteratedDerivWithin 2 w (Icc a b) y) / κ := by
          rw [← iteratedDerivWithin_two_comb h.lt h.contDiffOn_u h.contDiffOn_w _ _ hy]
          simp [div_eq_mul_inv]
        have h1 := h.momentum_x y hy
        have h3 := h.momentum_z y hy
        rw [e]
        push_cast
        field_simp at h1 h3 ⊢
        linear_combination (α : ℂ) * h1 + (β : ℂ) * h3
          + ((α : ℂ) * u y + β * w y + Re * Complex.I * p y) * hsq
      momentum_y := fun y hy => by
        have e : derivWithin (fun y => (κ : ℂ) * p y / (α : ℂ)) (Icc a b) y
            = κ * derivWithin p (Icc a b) y / α :=
          (((h.contDiffOn_p.differentiableOn one_ne_zero y hy).hasDerivWithinAt.const_mul
            (κ : ℂ)).div_const (α : ℂ)).derivWithin (uniqueDiffOn_Icc h.lt y hy)
        have h2 := h.momentum_y y hy
        rw [e]
        push_cast
        field_simp at h2 ⊢
        linear_combination h2 + v y * hsq
      momentum_z := fun y hy => by simp
      continuity := fun y hy => by
        have h4 := h.continuity y hy
        push_cast
        field_simp
        linear_combination h4
      u_left := by simp [h.u_left, h.w_left]
      u_right := by simp [h.u_right, h.w_right]
      v_left := h.v_left
      v_right := h.v_right
      w_left := rfl
      w_right := rfl
      exists_ne_zero := by
        obtain ⟨y, hy, hne⟩ := hv
        exact ⟨y, hy, Or.inr (Or.inl hne)⟩ }

/-- Every mode with `0 ≤ c.im`, that is, every unstable or neutral mode, gives a two-dimensional
mode with the same phase speed at a Reynolds number that is at most the original one. Precisely, let
`(u, v, w, p)` be a mode on `[a, b]` for the profile `U` and phase speed `c`, with wavenumbers `α`
and `β` at Reynolds number `Re`, and let `0 ≤ c.im`. With `κ = √(α ^ 2 + β ^ 2)`, the fields
`(α * u + β * w) / κ`, `v`, `0` and `κ * p / α` form a mode on `[a, b]` for the same `U` and the
same `c`, with wavenumbers `κ` and `0` at Reynolds number `α * Re / κ`; in particular they are not
all identically zero. Moreover `α * Re / κ ≤ Re`, and `α * Re / κ < Re` if `β ≠ 0`. -/
theorem squire_of_im_nonneg (h : NavierStokesMode a b α β Re U c u v w p) (hc : 0 ≤ c.im) :
    NavierStokesMode a b (√(α ^ 2 + β ^ 2)) 0 (α * Re / √(α ^ 2 + β ^ 2)) U c
        (fun y => ((α : ℂ) * u y + (β : ℂ) * w y) / ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ)) v (fun _ => 0)
        (fun y => ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) * p y / (α : ℂ))
      ∧ α * Re / √(α ^ 2 + β ^ 2) ≤ Re
      ∧ (β ≠ 0 → α * Re / √(α ^ 2 + β ^ 2) < Re) :=
  have hle := squire_reynolds_le h.α_pos β h.re_pos.le
  ⟨h.two_dimensional (h.exists_v_ne_zero hc), hle, fun hβ =>
    lt_of_le_of_ne hle (mt (squire_reynolds_eq_iff h.α_pos h.re_pos).1 hβ)⟩

/-- Every unstable mode gives an unstable two-dimensional mode at a Reynolds number that is at most
the original one. Precisely, let `(u, v, w, p)` be a mode on `[a, b]` for the profile `U` and phase
speed `c`, with wavenumbers `α` and `β` at Reynolds number `Re`, and let `0 < c.im`. With
`κ = √(α ^ 2 + β ^ 2)`, the fields `(α * u + β * w) / κ`, `v`, `0` and `κ * p / α` form a mode on
`[a, b]` for the same `U` and the same `c`, hence again unstable, with wavenumbers `κ` and `0` at
Reynolds number `α * Re / κ`; in particular they are not all identically zero. Moreover
`α * Re / κ ≤ Re`, and `α * Re / κ < Re` if `β ≠ 0`. -/
theorem squire (h : NavierStokesMode a b α β Re U c u v w p) (hc : 0 < c.im) :
    NavierStokesMode a b (√(α ^ 2 + β ^ 2)) 0 (α * Re / √(α ^ 2 + β ^ 2)) U c
        (fun y => ((α : ℂ) * u y + (β : ℂ) * w y) / ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ)) v (fun _ => 0)
        (fun y => ((√(α ^ 2 + β ^ 2) : ℝ) : ℂ) * p y / (α : ℂ))
      ∧ α * Re / √(α ^ 2 + β ^ 2) ≤ Re
      ∧ (β ≠ 0 → α * Re / √(α ^ 2 + β ^ 2) < Re) :=
  h.squire_of_im_nonneg hc.le

end NavierStokesMode

/-! ### E. Infima of Reynolds numbers -/

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has a mode whose phase speed
belongs to `C`: a `NavierStokesMode` for some wavenumbers `α > 0` and `β` and some phase speed
`c ∈ C`. -/
def modeReynolds (a b : ℝ) (U : ℝ → ℝ) (C : Set ℂ) : Set ℝ :=
  {Re | ∃ (α β : ℝ) (c : ℂ) (u v w p : ℝ → ℂ), NavierStokesMode a b α β Re U c u v w p ∧ c ∈ C}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has a two-dimensional mode
whose phase speed belongs to `C`: a `NavierStokesMode` with spanwise wavenumber `0` and spanwise
velocity `0`, for some streamwise wavenumber `α > 0` and some phase speed `c ∈ C`. -/
def modeReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) (C : Set ℂ) : Set ℝ :=
  {Re | ∃ (α : ℝ) (c : ℂ) (u v p : ℝ → ℂ),
    NavierStokesMode a b α 0 Re U c u v (fun _ => 0) p ∧ c ∈ C}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has an unstable mode: a
`NavierStokesMode` for some wavenumbers `α > 0` and `β` and some phase speed `c` with
`0 < c.im`. -/
def unstableReynolds (a b : ℝ) (U : ℝ → ℝ) : Set ℝ :=
  {Re | ∃ (α β : ℝ) (c : ℂ) (u v w p : ℝ → ℂ),
    NavierStokesMode a b α β Re U c u v w p ∧ 0 < c.im}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has an unstable
two-dimensional mode: a `NavierStokesMode` with spanwise wavenumber `0` and spanwise velocity `0`,
for some streamwise wavenumber `α > 0` and some phase speed `c` with `0 < c.im`. -/
def unstableReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) : Set ℝ :=
  {Re | ∃ (α : ℝ) (c : ℂ) (u v p : ℝ → ℂ),
    NavierStokesMode a b α 0 Re U c u v (fun _ => 0) p ∧ 0 < c.im}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has a neutral mode: a
`NavierStokesMode` for some wavenumbers `α > 0` and `β` and some phase speed `c` with
`c.im = 0`. -/
def neutralReynolds (a b : ℝ) (U : ℝ → ℝ) : Set ℝ :=
  modeReynolds a b U {c | c.im = 0}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has a neutral two-dimensional
mode: a `NavierStokesMode` with spanwise wavenumber `0` and spanwise velocity `0`, for some
streamwise wavenumber `α > 0` and some phase speed `c` with `c.im = 0`. -/
def neutralReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) : Set ℝ :=
  modeReynoldsTwoDim a b U {c | c.im = 0}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has a non-decaying mode: a
`NavierStokesMode` for some wavenumbers `α > 0` and `β` and some phase speed `c` with
`0 ≤ c.im`. -/
def nonDecayingReynolds (a b : ℝ) (U : ℝ → ℝ) : Set ℝ :=
  modeReynolds a b U {c | 0 ≤ c.im}

/-- The set of Reynolds numbers at which the profile `U` on `[a, b]` has a non-decaying
two-dimensional mode: a `NavierStokesMode` with spanwise wavenumber `0` and spanwise velocity `0`,
for some streamwise wavenumber `α > 0` and some phase speed `c` with `0 ≤ c.im`. -/
def nonDecayingReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) : Set ℝ :=
  modeReynoldsTwoDim a b U {c | 0 ≤ c.im}

variable {C : Set ℂ}

/-- A Reynolds number with a two-dimensional mode whose phase speed is in `C` is one with a mode
whose phase speed is in `C`. -/
lemma modeReynoldsTwoDim_subset (a b : ℝ) (U : ℝ → ℝ) (C : Set ℂ) :
    modeReynoldsTwoDim a b U C ⊆ modeReynolds a b U C := by
  rintro Re ⟨α, c, u, v, p, h, hc⟩
  exact ⟨α, 0, c, u, v, fun _ => 0, p, h, hc⟩

/-- Let `C` be a set of phase speeds with nonnegative imaginary part. If there is a mode with phase
speed in `C` at Reynolds number `Re`, then there is a two-dimensional mode with phase speed in `C`
at some Reynolds number that is at most `Re`. -/
lemma exists_mem_modeReynoldsTwoDim_le (hC : ∀ c ∈ C, 0 ≤ c.im) (h : Re ∈ modeReynolds a b U C) :
    ∃ Re₂ ∈ modeReynoldsTwoDim a b U C, Re₂ ≤ Re := by
  obtain ⟨α, β, c, u, v, w, p, h, hc⟩ := h
  obtain ⟨h2, hle, -⟩ := h.squire_of_im_nonneg (hC c hc)
  exact ⟨_, ⟨_, c, _, v, _, h2, hc⟩, hle⟩

/-- Let `C` be a set of phase speeds with nonnegative imaginary part. There is a two-dimensional
mode with phase speed in `C` at some Reynolds number exactly when there is a mode with phase speed
in `C` at some Reynolds number. -/
lemma modeReynoldsTwoDim_nonempty_iff (hC : ∀ c ∈ C, 0 ≤ c.im) :
    (modeReynoldsTwoDim a b U C).Nonempty ↔ (modeReynolds a b U C).Nonempty := by
  refine ⟨fun h => h.mono (modeReynoldsTwoDim_subset a b U C), ?_⟩
  rintro ⟨Re, h⟩
  obtain ⟨Re₂, h2, -⟩ := exists_mem_modeReynoldsTwoDim_le hC h
  exact ⟨Re₂, h2⟩

/-- Let `C` be a set of phase speeds with nonnegative imaginary part. The infimum of the Reynolds
numbers with a two-dimensional mode whose phase speed is in `C` equals the infimum of the Reynolds
numbers with any mode whose phase speed is in `C`. Both sets are bounded below by `0`. If one of
them is empty then so is the other, and both sides are `0` by the convention for `sInf` on `ℝ`; the
equality then carries no information. The infimum is not claimed to be attained. -/
lemma sInf_modeReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) (hC : ∀ c ∈ C, 0 ≤ c.im) :
    sInf (modeReynoldsTwoDim a b U C) = sInf (modeReynolds a b U C) := by
  have hbdd : BddBelow (modeReynolds a b U C) := by
    refine ⟨0, ?_⟩
    rintro Re ⟨α, β, c, u, v, w, p, h, -⟩
    exact h.re_pos.le
  have hsub := modeReynoldsTwoDim_subset a b U C
  rcases (modeReynolds a b U C).eq_empty_or_nonempty with h | h
  · rw [h, subset_empty_iff.1 (hsub.trans h.subset)]
  · refine le_antisymm (le_csInf h fun Re hRe => ?_)
      (csInf_le_csInf hbdd ((modeReynoldsTwoDim_nonempty_iff hC).2 h) hsub)
    obtain ⟨Re₂, h2, hle⟩ := exists_mem_modeReynoldsTwoDim_le hC hRe
    exact (csInf_le (hbdd.mono hsub) h2).trans hle

/-- A Reynolds number with an unstable two-dimensional mode is one with an unstable mode. -/
lemma unstableReynoldsTwoDim_subset (a b : ℝ) (U : ℝ → ℝ) :
    unstableReynoldsTwoDim a b U ⊆ unstableReynolds a b U :=
  modeReynoldsTwoDim_subset a b U {c | 0 < c.im}

/-- If there is an unstable mode at Reynolds number `Re`, then there is an unstable two-dimensional
mode at some Reynolds number that is at most `Re`. -/
lemma exists_mem_unstableReynoldsTwoDim_le (h : Re ∈ unstableReynolds a b U) :
    ∃ Re₂ ∈ unstableReynoldsTwoDim a b U, Re₂ ≤ Re :=
  exists_mem_modeReynoldsTwoDim_le (C := {c | 0 < c.im}) (fun _ hc => le_of_lt hc) h

/-- There is an unstable two-dimensional mode at some Reynolds number exactly when there is an
unstable mode at some Reynolds number. -/
lemma unstableReynoldsTwoDim_nonempty_iff :
    (unstableReynoldsTwoDim a b U).Nonempty ↔ (unstableReynolds a b U).Nonempty :=
  modeReynoldsTwoDim_nonempty_iff (C := {c | 0 < c.im}) fun _ hc => le_of_lt hc

/-- The infimum of the Reynolds numbers with an unstable two-dimensional mode equals the infimum of
the Reynolds numbers with any unstable mode. Both sets are bounded below by `0`. If one of them is
empty then so is the other, and both sides are `0` by the convention for `sInf` on `ℝ`; the equality
then carries no information. The infimum is not claimed to be attained. -/
theorem sInf_unstableReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) :
    sInf (unstableReynoldsTwoDim a b U) = sInf (unstableReynolds a b U) :=
  sInf_modeReynoldsTwoDim (C := {c | 0 < c.im}) a b U fun _ hc => le_of_lt hc

/-- The infimum of the Reynolds numbers with a neutral two-dimensional mode equals the infimum of
the Reynolds numbers with any neutral mode. Both sets are bounded below by `0`. If one of them is
empty then so is the other, and both sides are `0` by the convention for `sInf` on `ℝ`; the equality
then carries no information. The infimum is not claimed to be attained, nor to be related to the
infimum for unstable modes. -/
theorem sInf_neutralReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) :
    sInf (neutralReynoldsTwoDim a b U) = sInf (neutralReynolds a b U) :=
  sInf_modeReynoldsTwoDim a b U fun _ hc => ge_of_eq hc

/-- The infimum of the Reynolds numbers with a non-decaying two-dimensional mode equals the infimum
of the Reynolds numbers with any non-decaying mode. Both sets are bounded below by `0`. If one of
them is empty then so is the other, and both sides are `0` by the convention for `sInf` on `ℝ`; the
equality then carries no information. The infimum is not claimed to be attained. -/
theorem sInf_nonDecayingReynoldsTwoDim (a b : ℝ) (U : ℝ → ℝ) :
    sInf (nonDecayingReynoldsTwoDim a b U) = sInf (nonDecayingReynolds a b U) :=
  sInf_modeReynoldsTwoDim a b U fun _ hc => hc

namespace NavierStokesMode

/-! ### F. The Orr–Sommerfeld equation -/

/-- Let `(u, v, w, p)` be a mode on `[a, b]` with wavenumbers `α` and `β` at Reynolds number `Re`,
for a profile `U` that is twice continuously differentiable on `[a, b]`, and suppose that `v` is
not identically zero on `[a, b]`. Then `v` is an `OrrSommerfeldMode` on `[a, b]` with the same
wavenumbers, Reynolds number, profile and phase speed; in particular `v` is four times continuously
differentiable on `[a, b]`. -/
lemma orrSommerfeldMode (h : NavierStokesMode a b α β Re U c u v w p)
    (hU : ContDiffOn ℝ 2 U (Icc a b)) (hv : ∃ y ∈ Icc a b, v y ≠ 0) :
    OrrSommerfeldMode a b α β Re U c v := by
  have hI := uniqueDiffOn_Icc h.lt
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast h.α_pos.ne'
  have hRec : (Re : ℂ) ≠ 0 := by exact_mod_cast h.re_pos.ne'
  set K : ℂ := (α : ℂ) ^ 2 + (β : ℂ) ^ 2 with hK
  set U' := derivWithin U (Icc a b)
  -- Continuity expresses `v'` through `s = α * u + β * w`.
  let s : ℝ → ℂ := fun y => (α : ℂ) * u y + (β : ℂ) * w y
  have hs : ContDiffOn ℝ 2 s (Icc a b) :=
    (contDiffOn_const.mul h.contDiffOn_u).add (contDiffOn_const.mul h.contDiffOn_w)
  have hv1 : EqOn (derivWithin v (Icc a b)) (fun y => -Complex.I * s y) (Icc a b) :=
    fun y hy => by linear_combination h.continuity y hy
  -- The streamwise and spanwise momentum equations express `s''` through `G`.
  let G : ℝ → ℂ := fun y =>
    K * s y + Re * (Complex.I * α * (((U y : ℂ) - c) * s y) + α * (((U' y : ℝ) : ℂ) * v y)
      + Complex.I * K * p y)
  have hs2 : EqOn (iteratedDerivWithin 2 s (Icc a b)) G (Icc a b) := fun y hy => by
    have h1 := h.momentum_x y hy
    have h3 := h.momentum_z y hy
    simp only [s, G]
    rw [iteratedDerivWithin_two_comb h.lt h.contDiffOn_u h.contDiffOn_w _ _ hy]
    field_simp at h1 h3
    linear_combination -(α : ℂ) * h1 - (β : ℂ) * h3
  have hU1 : ContDiffOn ℝ 1 U' (Icc a b) := hU.derivWithin hI (by norm_num)
  have cast : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Icc a b) →
      ContDiffOn ℝ 1 (fun y => ((g y : ℝ) : ℂ)) (Icc a b) := fun hg =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn hg
  have hG : ContDiffOn ℝ 1 G (Icc a b) :=
    (contDiffOn_const.mul (hs.of_le (by norm_num))).add (contDiffOn_const.mul
      (((contDiffOn_const.mul (((cast h.contDiffOn_U).sub contDiffOn_const).mul
        (hs.of_le (by norm_num)))).add (contDiffOn_const.mul ((cast hU1).mul
          (h.contDiffOn_v.of_le (by norm_num))))).add (contDiffOn_const.mul h.contDiffOn_p)))
  -- Regularity: `s` is three times and `v` four times continuously differentiable.
  have hs3 : ContDiffOn ℝ 3 s (Icc a b) := by
    have hs1 : ContDiffOn ℝ 2 (derivWithin s (Icc a b)) (Icc a b) :=
      contDiffOn_succ_of_eqOn_derivWithin (n := 1) h.lt
        (fun y hy => (hasDerivWithinAt_derivWithin h.lt hs hy).differentiableWithinAt)
        (fun y hy => ((hasDerivWithinAt_derivWithin h.lt hs hy).derivWithin (hI y hy)).trans
          (hs2 hy)) hG
    exact contDiffOn_succ_of_eqOn_derivWithin (n := 2) h.lt (hs.differentiableOn two_ne_zero)
      (fun _ _ => rfl) hs1
  have hv4 : ContDiffOn ℝ 4 v (Icc a b) :=
    contDiffOn_succ_of_eqOn_derivWithin (n := 3) h.lt (h.contDiffOn_v.differentiableOn two_ne_zero)
      hv1 (contDiffOn_const.mul hs3)
  have v2 : ∀ y ∈ Icc a b,
      iteratedDerivWithin 2 v (Icc a b) y = -Complex.I * derivWithin s (Icc a b) y :=
    fun y hy => by
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hv1 hy,
        iteratedDerivWithin_const_mul_field, iteratedDerivWithin_one]
  have v4 : ∀ y ∈ Icc a b,
      iteratedDerivWithin 4 v (Icc a b) y = -Complex.I * derivWithin G (Icc a b) y :=
    fun y hy => by
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hv1 hy,
        iteratedDerivWithin_const_mul_field, iteratedDerivWithin_succ,
        derivWithin_congr hs2 (hs2 hy)]
  exact
    { lt := h.lt
      α_pos := h.α_pos
      re_pos := h.re_pos
      contDiffOn_U := hU
      contDiffOn_φ := hv4
      equation := fun y hy => by
        have ds := (hs.differentiableOn two_ne_zero y hy).hasDerivWithinAt
        have dv := (h.contDiffOn_v.differentiableOn two_ne_zero y hy).hasDerivWithinAt
        have dp := (h.contDiffOn_p.differentiableOn one_ne_zero y hy).hasDerivWithinAt
        have dU := (h.contDiffOn_U.differentiableOn one_ne_zero y hy).hasDerivWithinAt.ofReal_comp
        have dU' := (hU1.differentiableOn one_ne_zero y hy).hasDerivWithinAt.ofReal_comp
        have dG := ((ds.const_mul K).add ((((((dU.sub_const c).mul ds).const_mul
          (Complex.I * α)).add ((dU'.mul dv).const_mul (α : ℂ))).add
            (dp.const_mul (Complex.I * K))).const_mul (Re : ℂ))).derivWithin (hI y hy)
        have eG : derivWithin G (Icc a b) y = _ := dG
        have eU : iteratedDerivWithin 2 U (Icc a b) y = derivWithin U' (Icc a b) y := by
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        have h2 := h.momentum_y y hy
        rw [v2 y hy] at h2
        rw [v4 y hy, eG, v2 y hy, eU, hv1 hy]
        field_simp at h2 ⊢
        linear_combination -K * h2 + K * Re * derivWithin p (Icc a b) y * Complex.I_sq
      left := h.v_left
      right := h.v_right
      deriv_left := by
        rw [hv1 (left_mem_Icc.2 h.lt.le)]
        simp [s, h.u_left, h.w_left]
      deriv_right := by
        rw [hv1 (right_mem_Icc.2 h.lt.le)]
        simp [s, h.u_right, h.w_right]
      exists_ne_zero := hv }

/-- For an unstable mode, `0 < c.im`, and a profile `U` that is twice continuously differentiable on
`[a, b]`, the wall-normal velocity `v` is an `OrrSommerfeldMode` on `[a, b]` with wavenumbers
`√(α ^ 2 + β ^ 2)` and `0` at Reynolds number `α * Re / √(α ^ 2 + β ^ 2)`, for the same `U` and
`c`. -/
lemma orrSommerfeldMode_two_dimensional (h : NavierStokesMode a b α β Re U c u v w p)
    (hU : ContDiffOn ℝ 2 U (Icc a b)) (hc : 0 < c.im) :
    OrrSommerfeldMode a b (√(α ^ 2 + β ^ 2)) 0 (α * Re / √(α ^ 2 + β ^ 2)) U c v :=
  (h.orrSommerfeldMode hU (h.exists_v_ne_zero hc.le)).squire

end NavierStokesMode

end FluidDynamics.HydrodynamicStability
