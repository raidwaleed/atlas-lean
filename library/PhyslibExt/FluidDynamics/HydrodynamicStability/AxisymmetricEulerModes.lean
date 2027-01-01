/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.CentrifugalStability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The radial equation of a swirling flow from the amplitude equations of axisymmetric modes

Here an axisymmetric normal mode of an inviscid swirling flow between two coaxial cylinders is
given, by definition, by four amplitudes, of its velocity and its pressure, that satisfy the four
amplitude equations and the other conditions stated in the overview below; the derivation of these
equations from the linearised Euler equations is not formalised. The radial velocity amplitudes of
these modes are shown to be exactly the solutions of the boundary-value problem
`AxisymmetricSwirlMode` with the same cylinders, angular velocity, wavenumber and growth rate.

## i. Overview

The physical setting motivates the definition below and is not itself formalised. An inviscid,
incompressible fluid of unit density fills the region between the cylinders `r = R₁` and `r = R₂`,
with `0 < R₁ < R₂`, and moves with the purely azimuthal velocity `V r = r * Ω r`. Write the
linearised Euler equations in cylindrical coordinates for a small axisymmetric disturbance whose
velocity components and pressure are `u r`, `v r`, `w r` (radial, azimuthal, axial) and `p r`, each
multiplied by `exp (s * t + i * k * z)`. The amplitudes then satisfy

- `s * u - 2 * Ω * v = -p'` (radial momentum),
- `s * v + (2 * Ω + r * Ω') * u = 0` (azimuthal momentum),
- `s * w = -(i * k * p)` (axial momentum),
- `(r * u)' / r + i * k * w = 0` (incompressibility),

and `u` vanishes at the two cylinders, through which there is no flow. The coefficient
`2 * Ω + r * Ω'` equals `(r * V)' / r`, the axial vorticity of the basic flow; this physical reading
is not formalised. The structure `AxisymmetricEulerMode R₁ R₂ k Ω s u v w p` records these four
amplitude equations on `[R₁, R₂]` and the two wall conditions on `u`, with all derivatives taken
within `[R₁, R₂]`, so one-sided at the cylinders, with `u` and `p` differentiable and `Ω`
continuously differentiable on `[R₁, R₂]`, `s ≠ 0`, `k ≠ 0` and amplitudes that are not all
identically zero on `[R₁, R₂]`.

The bridge is the elimination of `v`, `w` and `p`. The axial and incompressibility equations give
`u' + u / r = -(k ^ 2 / s) * p`. Differentiating, and using the radial equation for `p'` and the
azimuthal equation for `v`, gives
`s ^ 2 * (u'' + u' / r - u / r ^ 2 - k ^ 2 * u) = k ^ 2 * Φ * u`, where
`Φ r = (d/dr) (r ^ 4 * Ω r ^ 2) / r ^ 3` is the Rayleigh discriminant, which equals
`2 * Ω * (2 * Ω + r * Ω')` on `[R₁, R₂]`. The equations also raise the regularity of the
amplitudes: only the differentiability of `u` and `p` on `[R₁, R₂]` is assumed, and `u` is then
twice continuously differentiable there. If `u` were identically zero on `[R₁, R₂]`, the relation
above would give `p = 0` there, since `k ≠ 0`, and then `v = w = 0`. So `u` is an
`AxisymmetricSwirlMode`. Conversely, from the radial velocity `u` of an `AxisymmetricSwirlMode`,
whose wavenumber is nonzero, the azimuthal equation, the relation above and the axial equation
give amplitudes `v`, `p` and `w` that make an `AxisymmetricEulerMode`. So for given cylinders,
angular velocity, wavenumber and growth rate, the two definitions give the same radial velocity
amplitudes.

The computation that gives the radial equation uses no hypothesis `k ≠ 0`. That condition is what
makes `u` nontrivial, given only that the four amplitudes are not all identically zero. If `k` were
allowed to be zero, the amplitudes `u = v = w = 0` and `p = 1` would meet every other condition of
the definition, for all admissible radii, angular velocities and growth rates `s ≠ 0`. They
describe a spatially constant shift of the pressure, not a nonzero velocity disturbance, and their
`u` is not an `AxisymmetricSwirlMode`. Requiring `k ≠ 0` excludes such pressure-only modes.

Through the bridge, the sufficient half of Rayleigh's circulation criterion holds for these modes:
if `Φ` is nonnegative on `[R₁, R₂]`, then `s.re = 0`. Nothing is claimed about disturbances that
are not axisymmetric normal modes in this sense or about `s = 0`, and neither the existence of
growing modes nor a general criterion for instability is proved.

## ii. Key results

- `FluidDynamics.HydrodynamicStability.AxisymmetricEulerMode`: an axisymmetric normal mode in terms
  of velocity and pressure amplitudes.
- `FluidDynamics.HydrodynamicStability.AxisymmetricEulerMode.axisymmetricSwirlMode`: its radial
  velocity amplitude is an `AxisymmetricSwirlMode`.
- `FluidDynamics.HydrodynamicStability.axisymmetricSwirlMode_iff_exists_axisymmetricEulerMode`: for
  given cylinders, angular velocity, wavenumber and growth rate, a function is an
  `AxisymmetricSwirlMode` if and only if it is the radial velocity amplitude of an
  `AxisymmetricEulerMode`.
- `FluidDynamics.HydrodynamicStability.AxisymmetricEulerMode.re_eq_zero`: the growth rate is purely
  imaginary when the Rayleigh discriminant is nonnegative on `[R₁, R₂]`.

## iii. Table of contents

- A. The amplitude equations
- B. Elimination of the other amplitudes
- C. The bridge to the radial eigenvalue problem
- D. The sufficient condition for stability
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set

/-! ### A. The amplitude equations -/

/-- An axisymmetric normal mode, with real axial wavenumber `k ≠ 0` and complex growth rate `s ≠ 0`,
of the swirling flow with angular velocity `Ω` between the cylinders `r = R₁` and `r = R₂`, where
`0 < R₁ < R₂`, defined by the amplitude equations and conditions below; the derivation of the
equations from the linearised Euler equations is not formalised. The angular velocity is
continuously differentiable on `[R₁, R₂]`. The complex amplitudes `u`, `v`, `w` of the radial,
azimuthal and axial velocity and `p` of the pressure are functions of the radius `r` which
satisfy, at every point of `[R₁, R₂]`,
`s * u - 2 * Ω * v = -p'`, `s * v + (2 * Ω + r * Ω') * u = 0`, `s * w = -(i * k * p)` and
`(r * u)' / r + i * k * w = 0`, with all derivatives taken within `[R₁, R₂]`, so one-sided at the
cylinders. The amplitude `u` vanishes at both cylinders, and at least one of the four amplitudes
is nonzero at some point of `[R₁, R₂]`.

The motivation is a disturbance proportional to `exp (s * t + i * k * z)` of an inviscid,
incompressible flow of unit density, governed by the linearised Euler equations; the definition
records the resulting equations with the wall conditions and the other conditions above, not their
derivation. The only regularity assumed of the amplitudes is that `u` and `p`, the two that are
differentiated, are differentiable on `[R₁, R₂]`. -/
structure AxisymmetricEulerMode (R₁ R₂ k : ℝ) (Ω : ℝ → ℝ) (s : ℂ) (u v w p : ℝ → ℂ) : Prop where
  /-- The inner radius is positive. -/
  pos : 0 < R₁
  /-- The inner radius is strictly smaller than the outer radius. -/
  lt : R₁ < R₂
  /-- The angular velocity is continuously differentiable on `[R₁, R₂]`. -/
  contDiffOn_Ω : ContDiffOn ℝ 1 Ω (Icc R₁ R₂)
  /-- The radial velocity amplitude is differentiable on `[R₁, R₂]`. -/
  differentiableOn_u : DifferentiableOn ℝ u (Icc R₁ R₂)
  /-- The pressure amplitude is differentiable on `[R₁, R₂]`. -/
  differentiableOn_p : DifferentiableOn ℝ p (Icc R₁ R₂)
  /-- The growth rate is nonzero. -/
  ne_zero : s ≠ 0
  /-- The axial wavenumber is nonzero. -/
  wavenumber_ne_zero : k ≠ 0
  /-- The radial momentum equation `s * u - 2 * Ω * v = -p'` on `[R₁, R₂]`. -/
  radial : ∀ r ∈ Icc R₁ R₂,
    s * u r - 2 * (Ω r : ℂ) * v r = -derivWithin p (Icc R₁ R₂) r
  /-- The azimuthal momentum equation `s * v + (2 * Ω + r * Ω') * u = 0` on `[R₁, R₂]`. -/
  azimuthal : ∀ r ∈ Icc R₁ R₂,
    s * v r + ((2 * Ω r + r * derivWithin Ω (Icc R₁ R₂) r : ℝ) : ℂ) * u r = 0
  /-- The axial momentum equation `s * w = -(i * k * p)` on `[R₁, R₂]`. -/
  axial : ∀ r ∈ Icc R₁ R₂, s * w r = -(Complex.I * (k : ℂ) * p r)
  /-- The incompressibility condition `(r * u)' / r + i * k * w = 0` on `[R₁, R₂]`. -/
  incompressible : ∀ r ∈ Icc R₁ R₂,
    derivWithin (fun x : ℝ => (x : ℂ) * u x) (Icc R₁ R₂) r / (r : ℂ)
      + Complex.I * (k : ℂ) * w r = 0
  /-- The radial velocity amplitude vanishes at the inner cylinder. -/
  left : u R₁ = 0
  /-- The radial velocity amplitude vanishes at the outer cylinder. -/
  right : u R₂ = 0
  /-- The four amplitudes are not all identically zero on `[R₁, R₂]`. -/
  exists_ne_zero : ∃ r ∈ Icc R₁ R₂, u r ≠ 0 ∨ v r ≠ 0 ∨ w r ≠ 0 ∨ p r ≠ 0

/-- If `0 < R₁ < R₂` and `Ω` is differentiable on `[R₁, R₂]`, then at every `r` in `[R₁, R₂]` the
Rayleigh discriminant is `2 * Ω r * (2 * Ω r + r * Ω' r)`, with the derivative of `Ω` taken within
`[R₁, R₂]`. -/
lemma rayleighDiscriminant_eq_two_mul {R₁ R₂ r : ℝ} {Ω : ℝ → ℝ} (h0 : 0 < R₁) (h : R₁ < R₂)
    (hΩ : DifferentiableOn ℝ Ω (Icc R₁ R₂)) (hr : r ∈ Icc R₁ R₂) :
    rayleighDiscriminant R₁ R₂ Ω r
      = 2 * Ω r * (2 * Ω r + r * derivWithin Ω (Icc R₁ R₂) r) := by
  have hr0 : r ≠ 0 := (h0.trans_le hr.1).ne'
  have h1 : HasDerivWithinAt (fun x => x ^ 4 * Ω x ^ 2) _ (Icc R₁ R₂) r :=
    (hasDerivAt_pow 4 r).hasDerivWithinAt.fun_mul ((hΩ r hr).hasDerivWithinAt.fun_pow 2)
  rw [rayleighDiscriminant, h1.derivWithin (uniqueDiffOn_Icc h r hr)]
  field_simp
  norm_num
  ring

/-- If `0 < R₁ < R₂`, `u` is differentiable on `[R₁, R₂]` and `r` lies in `[R₁, R₂]`, then
`(r * u)' / r = u' + u / r`, with derivatives within `[R₁, R₂]`. -/
private lemma derivWithin_ofReal_mul_div {R₁ R₂ r : ℝ} {u : ℝ → ℂ} (h0 : 0 < R₁) (h : R₁ < R₂)
    (hu : DifferentiableOn ℝ u (Icc R₁ R₂)) (hr : r ∈ Icc R₁ R₂) :
    derivWithin (fun x : ℝ => (x : ℂ) * u x) (Icc R₁ R₂) r / (r : ℂ)
      = derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0.trans_le hr.1).ne'
  have dr : HasDerivWithinAt (fun r : ℝ => (r : ℂ)) 1 (Icc R₁ R₂) r := by
    simpa using (hasDerivWithinAt_id r (Icc R₁ R₂)).ofReal_comp
  have h1 : HasDerivWithinAt (fun x : ℝ => (x : ℂ) * u x) _ (Icc R₁ R₂) r :=
    dr.fun_mul (hu r hr).hasDerivWithinAt
  rw [h1.derivWithin (uniqueDiffOn_Icc h r hr)]
  field_simp
  ring

namespace AxisymmetricEulerMode

variable {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ} {u v w p : ℝ → ℂ}

/-! ### B. Elimination of the other amplitudes -/

/-- For a mode in the sense of `AxisymmetricEulerMode`, the azimuthal velocity amplitude at every
point `r` of `[R₁, R₂]` is `-((2 * Ω + r * Ω') * u) / s`, with the derivative of `Ω` taken within
`[R₁, R₂]`. -/
lemma azimuthal_eq (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) {r : ℝ}
    (hr : r ∈ Icc R₁ R₂) :
    v r = -(((2 * Ω r + r * derivWithin Ω (Icc R₁ R₂) r : ℝ) : ℂ) * u r) / s := by
  rw [eq_div_iff h.ne_zero]
  linear_combination h.azimuthal r hr

/-- For a mode in the sense of `AxisymmetricEulerMode`, the derivative of the radial velocity
amplitude within `[R₁, R₂]` is `u' = -(k ^ 2 / s) * p - u / r` at every point of `[R₁, R₂]`. -/
lemma derivWithin_u_eq (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) {r : ℝ}
    (hr : r ∈ Icc R₁ R₂) :
    derivWithin u (Icc R₁ R₂) r = -((k : ℂ) ^ 2 / s) * p r - u r / (r : ℂ) := by
  have h1 := h.incompressible r hr
  rw [derivWithin_ofReal_mul_div h.pos h.lt h.differentiableOn_u hr,
    (eq_div_iff h.ne_zero).2 ((mul_comm _ _).trans (h.axial r hr))] at h1
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination h1 + (k : ℂ) ^ 2 * p r / s * h2

/-- For a mode in the sense of `AxisymmetricEulerMode`, the pressure amplitude is continuously
differentiable on `[R₁, R₂]`. -/
lemma contDiffOn_p (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) :
    ContDiffOn ℝ 1 p (Icc R₁ R₂) := by
  have hUD : UniqueDiffOn ℝ (Icc R₁ R₂) := uniqueDiffOn_Icc h.lt
  have hu := h.differentiableOn_u.continuousOn
  have hΩ := h.contDiffOn_Ω.continuousOn
  have hΩ' := h.contDiffOn_Ω.continuousOn_derivWithin hUD le_rfl
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_derivWithin hUD]
  refine ⟨h.differentiableOn_p, by simp, contDiffOn_zero.2 ?_⟩
  have h1 : ContinuousOn (fun r => 2 * (Ω r : ℂ)
      * (-(((2 * Ω r + r * derivWithin Ω (Icc R₁ R₂) r : ℝ) : ℂ) * u r) / s) - s * u r)
      (Icc R₁ R₂) := by
    fun_prop
  refine h1.congr fun r hr => ?_
  beta_reduce
  rw [← h.azimuthal_eq hr]
  linear_combination h.radial r hr

/-- For a mode in the sense of `AxisymmetricEulerMode`, the radial velocity amplitude is twice
continuously differentiable on `[R₁, R₂]`. -/
lemma contDiffOn_u (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) :
    ContDiffOn ℝ 2 u (Icc R₁ R₂) := by
  have hUD : UniqueDiffOn ℝ (Icc R₁ R₂) := uniqueDiffOn_Icc h.lt
  have hr0 : ∀ r ∈ Icc R₁ R₂, (r : ℂ) ≠ 0 := fun r hr =>
    Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'
  have hofReal : ∀ n, ContDiffOn ℝ n (fun r : ℝ => (r : ℂ)) (Icc R₁ R₂) := fun n =>
    Complex.ofRealCLM.contDiff.contDiffOn
  -- each order of differentiability of `u` gives the next, up to that of `p`
  have hstep : ∀ n : WithTop ℕ∞, n ≠ ⊤ → n ≤ 1 → ContDiffOn ℝ n u (Icc R₁ R₂) →
      ContDiffOn ℝ (n + 1) u (Icc R₁ R₂) := by
    intro n hn hn1 hu
    refine (contDiffOn_succ_iff_derivWithin hUD).2
      ⟨h.differentiableOn_u, fun hn' => absurd hn' hn, ?_⟩
    exact (((contDiffOn_const (c := -((k : ℂ) ^ 2 / s))).mul (h.contDiffOn_p.of_le hn1)).sub
      (hu.mul ((hofReal n).inv hr0))).congr fun r hr => by
        rw [h.derivWithin_u_eq hr, div_eq_mul_inv (u r), Pi.inv_apply]
  have h1 : ContDiffOn ℝ 1 u (Icc R₁ R₂) := by
    simpa using hstep 0 (by simp) (by simp) (contDiffOn_zero.2 h.differentiableOn_u.continuousOn)
  simpa [one_add_one_eq_two] using hstep 1 (by simp) le_rfl h1

/-- For a mode in the sense of `AxisymmetricEulerMode`, the radial velocity amplitude satisfies
`s ^ 2 * (u'' + u' / r - u / r ^ 2 - k ^ 2 * u) = k ^ 2 * Φ * u` at every point `r` of `[R₁, R₂]`,
with derivatives within `[R₁, R₂]` (`u''` is the second iterated derivative within `[R₁, R₂]`),
where `Φ` is `rayleighDiscriminant R₁ R₂ Ω`. -/
lemma radial_equation (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) {r : ℝ}
    (hr : r ∈ Icc R₁ R₂) :
    s ^ 2 * (iteratedDerivWithin 2 u (Icc R₁ R₂) r + derivWithin u (Icc R₁ R₂) r / (r : ℂ)
      - u r / (r : ℂ) ^ 2 - (k : ℂ) ^ 2 * u r)
      = (k : ℂ) ^ 2 * (rayleighDiscriminant R₁ R₂ Ω r : ℂ) * u r := by
  have hs := h.ne_zero
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'
  have dr : HasDerivWithinAt (fun r : ℝ => (r : ℂ)) 1 (Icc R₁ R₂) r := by
    simpa using (hasDerivWithinAt_id r (Icc R₁ R₂)).ofReal_comp
  have h2 : iteratedDerivWithin 2 u (Icc R₁ R₂) r
      = -((k : ℂ) ^ 2 / s) * derivWithin p (Icc R₁ R₂) r
        - (derivWithin u (Icc R₁ R₂) r * r - u r * 1) / (r : ℂ) ^ 2 := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (fun x hx => h.derivWithin_u_eq hx) (h.derivWithin_u_eq hr)]
    exact ((HasDerivWithinAt.const_mul _ (h.differentiableOn_p r hr).hasDerivWithinAt).fun_sub
      ((h.differentiableOn_u r hr).hasDerivWithinAt.fun_div dr hr0)).derivWithin
        (uniqueDiffOn_Icc h.lt r hr)
  have h3 : derivWithin p (Icc R₁ R₂) r = 2 * (Ω r : ℂ) * v r - s * u r := by
    linear_combination h.radial r hr
  rw [h2, h3, h.azimuthal_eq hr, rayleighDiscriminant_eq_two_mul h.pos h.lt
    (h.contDiffOn_Ω.differentiableOn one_ne_zero) hr]
  push_cast
  field_simp
  ring

/-- For a mode in the sense of `AxisymmetricEulerMode`, the radial velocity amplitude is not
identically zero on `[R₁, R₂]`: if it were, the other three amplitudes would vanish there too,
since `k ≠ 0` and `s ≠ 0`. -/
lemma exists_u_ne_zero (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) :
    ∃ r ∈ Icc R₁ R₂, u r ≠ 0 := by
  by_contra! hu
  have hk : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.wavenumber_ne_zero
  obtain ⟨r, hr, hne⟩ := h.exists_ne_zero
  have hv : v r = 0 := by simp [h.azimuthal_eq hr, hu r hr]
  have hp : p r = 0 := by
    have h1 := h.derivWithin_u_eq hr
    rw [derivWithin_congr hu (hu r hr), derivWithin_fun_const, hu r hr] at h1
    simpa [hk, h.ne_zero] using h1
  have hw : w r = 0 := by simpa [hp, h.ne_zero] using h.axial r hr
  simp [hu r hr, hv, hw, hp] at hne

/-! ### C. The bridge to the radial eigenvalue problem -/

/-- The radial velocity amplitude `u` of a mode in the sense of `AxisymmetricEulerMode`, with axial
wavenumber `k ≠ 0` and growth rate `s ≠ 0`, is an `AxisymmetricSwirlMode` with the same cylinders,
angular velocity, wavenumber and growth rate. In particular `u` is not identically zero on
`[R₁, R₂]`. This nontriviality is where the proof uses `k ≠ 0`; the computation of the radial
equation uses no such hypothesis. For `k = 0`, with the radii, angular velocity and `s ≠ 0` as in
`AxisymmetricEulerMode`, the amplitudes `u = v = w = 0` and `p = 1` would satisfy all the other
conditions of that definition. They are a spatially constant pressure shift with no velocity
disturbance, and their `u` is identically zero. -/
theorem axisymmetricSwirlMode (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) :
    AxisymmetricSwirlMode R₁ R₂ k Ω s u where
  pos := h.pos
  lt := h.lt
  contDiffOn_Ω := h.contDiffOn_Ω
  contDiffOn_u := h.contDiffOn_u
  ne_zero := h.ne_zero
  equation _ hr := h.radial_equation hr
  left := h.left
  right := h.right
  exists_ne_zero := h.exists_u_ne_zero

end AxisymmetricEulerMode

/-- The amplitude `u` of an `AxisymmetricSwirlMode` with growth rate `s` and axial wavenumber `k` is
the radial velocity amplitude of an `AxisymmetricEulerMode` with the same cylinders, angular
velocity, wavenumber and growth rate; the wavenumber of such a mode is nonzero
(`AxisymmetricSwirlMode.wavenumber_ne_zero`). The pressure amplitude is
`p = -(s / k ^ 2) * (u' + u / r)`, the azimuthal velocity amplitude is
`-((2 * Ω + r * Ω') * u) / s` and the axial velocity amplitude is `-(i * k * p) / s`, as functions
of `r`, with derivatives taken within `[R₁, R₂]`. -/
lemma AxisymmetricSwirlMode.axisymmetricEulerMode {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ} {u : ℝ → ℂ}
    (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u) :
    AxisymmetricEulerMode R₁ R₂ k Ω s u
      (fun r => -(((2 * Ω r + r * derivWithin Ω (Icc R₁ R₂) r : ℝ) : ℂ) * u r) / s)
      (fun r => -(Complex.I * (k : ℂ)
        * (-(s / (k : ℂ) ^ 2) * (derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ)))) / s)
      (fun r => -(s / (k : ℂ) ^ 2) * (derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ))) := by
  have hs := h.ne_zero
  have hk : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.wavenumber_ne_zero
  have hUD : UniqueDiffOn ℝ (Icc R₁ R₂) := uniqueDiffOn_Icc h.lt
  have hu : DifferentiableOn ℝ u (Icc R₁ R₂) := h.contDiffOn_u.differentiableOn (by norm_num)
  have hu' : DifferentiableOn ℝ (derivWithin u (Icc R₁ R₂)) (Icc R₁ R₂) :=
    (h.contDiffOn_u.derivWithin hUD (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have dp : ∀ r ∈ Icc R₁ R₂, HasDerivWithinAt
      (fun r : ℝ => -(s / (k : ℂ) ^ 2) * (derivWithin u (Icc R₁ R₂) r + u r / (r : ℂ)))
      (-(s / (k : ℂ) ^ 2) * (iteratedDerivWithin 2 u (Icc R₁ R₂) r
        + (derivWithin u (Icc R₁ R₂) r * r - u r * 1) / (r : ℂ) ^ 2)) (Icc R₁ R₂) r := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'
    have dr : HasDerivWithinAt (fun r : ℝ => (r : ℂ)) 1 (Icc R₁ R₂) r := by
      simpa using (hasDerivWithinAt_id r (Icc R₁ R₂)).ofReal_comp
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact HasDerivWithinAt.const_mul _ ((hu' r hr).hasDerivWithinAt.fun_add
      ((hu r hr).hasDerivWithinAt.fun_div dr hr0))
  refine ⟨h.pos, h.lt, h.contDiffOn_Ω, hu, fun r hr => (dp r hr).differentiableWithinAt, hs,
    h.wavenumber_ne_zero, fun r hr => ?_, fun r _ => ?_, fun r _ => ?_, fun r hr => ?_, h.left,
    h.right, ?_⟩
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'
    have h1 := h.equation r hr
    rw [rayleighDiscriminant_eq_two_mul h.pos h.lt
      (h.contDiffOn_Ω.differentiableOn one_ne_zero) hr] at h1
    rw [(dp r hr).derivWithin (hUD r hr)]
    push_cast at h1 ⊢
    field_simp at h1 ⊢
    linear_combination -h1
  · field_simp
    ring
  · field_simp
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos.trans_le hr.1).ne'
    rw [derivWithin_ofReal_mul_div h.pos h.lt hu hr]
    field_simp
    linear_combination (derivWithin u (Icc R₁ R₂) r * r + u r) * Complex.I_sq
  · obtain ⟨r, hr, hur⟩ := h.exists_ne_zero
    exact ⟨r, hr, Or.inl hur⟩

/-- Let `R₁`, `R₂` and `k` be real numbers, `Ω : ℝ → ℝ`, `s` a complex number and `u : ℝ → ℂ`.
Then `u` is an `AxisymmetricSwirlMode` with these cylinders, angular velocity, axial wavenumber and
growth rate if and only if there are functions `v`, `w` and `p` such that `u`, `v`, `w` and `p`
form an `AxisymmetricEulerMode` with the same data.

Unfolded: suppose `0 < R₁ < R₂`, `Ω` is continuously differentiable on `[R₁, R₂]` and `s ≠ 0`.
The first condition says that `u` is twice continuously differentiable on `[R₁, R₂]`, satisfies
`s ^ 2 * (u'' + u' / r - u / r ^ 2 - k ^ 2 * u) = k ^ 2 * Φ * u` at every point of `[R₁, R₂]`,
where `Φ` is the Rayleigh discriminant, vanishes at `R₁` and `R₂` and is nonzero at some point of
`[R₁, R₂]`. The second says that `k ≠ 0`, that `u` and `p` are differentiable on `[R₁, R₂]`, that
`s * u - 2 * Ω * v = -p'`, `s * v + (2 * Ω + r * Ω') * u = 0`, `s * w = -(i * k * p)` and
`(r * u)' / r + i * k * w = 0` at every point of `[R₁, R₂]`, that `u` vanishes at `R₁` and `R₂`,
and that one of `u`, `v`, `w`, `p` is nonzero at some point of `[R₁, R₂]`. Both conditions include
`0 < R₁ < R₂`, the regularity of `Ω` and `s ≠ 0`, and all derivatives are taken within
`[R₁, R₂]`. The condition `k ≠ 0` is part of the second and a consequence of the first. -/
theorem axisymmetricSwirlMode_iff_exists_axisymmetricEulerMode {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ}
    {u : ℝ → ℂ} :
    AxisymmetricSwirlMode R₁ R₂ k Ω s u ↔
      ∃ v w p : ℝ → ℂ, AxisymmetricEulerMode R₁ R₂ k Ω s u v w p :=
  ⟨fun h => ⟨_, _, _, h.axisymmetricEulerMode⟩, fun ⟨_, _, _, h⟩ => h.axisymmetricSwirlMode⟩

namespace AxisymmetricEulerMode

variable {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ} {u v w p : ℝ → ℂ}

/-! ### D. The sufficient condition for stability -/

/-- For a mode in the sense of `AxisymmetricEulerMode`, given by velocity and pressure amplitudes,
with growth rate `s`, if the Rayleigh discriminant is nonnegative on `[R₁, R₂]`, then `s ^ 2` is
real and not positive. -/
lemma sq_im_eq_zero_and_sq_re_nonpos (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p)
    (hΦ : ∀ r ∈ Icc R₁ R₂, 0 ≤ rayleighDiscriminant R₁ R₂ Ω r) :
    (s ^ 2).im = 0 ∧ (s ^ 2).re ≤ 0 :=
  h.axisymmetricSwirlMode.sq_im_eq_zero_and_sq_re_nonpos hΦ

/-- For a mode in the sense of `AxisymmetricEulerMode`, given by velocity and pressure amplitudes
between the cylinders `r = R₁` and `r = R₂` with `0 < R₁ < R₂`, with axial wavenumber `k ≠ 0` and
growth rate `s ≠ 0`, if the Rayleigh discriminant
`Φ r = (d/dr) (r ^ 4 * Ω r ^ 2) / r ^ 3`, with the derivative taken within `[R₁, R₂]`, is
nonnegative on `[R₁, R₂]`, then `s.re = 0`: the mode neither grows nor decays exponentially. -/
theorem re_eq_zero (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p)
    (hΦ : ∀ r ∈ Icc R₁ R₂, 0 ≤ rayleighDiscriminant R₁ R₂ Ω r) : s.re = 0 :=
  h.axisymmetricSwirlMode.re_eq_zero hΦ

end AxisymmetricEulerMode

end FluidDynamics.HydrodynamicStability
