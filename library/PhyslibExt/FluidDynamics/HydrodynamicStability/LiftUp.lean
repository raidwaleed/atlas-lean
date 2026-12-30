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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The lift-up mechanism

Streamwise-independent disturbances of a parallel shear flow between two walls: a streamwise
velocity that is affine in time without viscosity, and energy bounds of order `Re ^ 2` from above
and below with viscosity.

## i. Overview

A parallel flow with velocity `U y` in the `x` direction between the walls `y = a` and `y = b`,
with `a < b`, is disturbed by a small motion that does not depend on `x` and is proportional to
`exp (i * β * z)`, with a real wavenumber `β ≠ 0`. The amplitudes `u`, `v`, `w` of the streamwise,
wall-normal and spanwise velocity and the amplitude `p` of the pressure are complex functions of
`t` and `y`. This
ansatz and the linearisation of the equations of motion are motivation and are not formalised. The
module takes the resulting linear system for `(u, v, w, p)` as its definition, first without and
then with viscosity.

**Without viscosity.** The system is `∂ₜu = -U' * v`, `∂ₜv = -∂_y p`, `∂ₜw = -(i * β * p)`,
`∂_y v + i * β * w = 0`, with `v = 0` at both walls, where `U'` is the derivative of `U` within
`[a, b]`. It is posed on a time interval `J` that contains `0` and is not a single point; `J` may be
bounded or extend to negative times. The profile `U` is differentiable on `[a, b]`; at each time
`v` and `p` are differentiable and `w` is continuous in `y`; and `p` and `∂_y p` are jointly
continuous in `(t, y)`. Then, for `t ∈ J` and `y ∈ [a, b]`, `p` vanishes, `v` and `w` do not
depend on time, and `u t y = u 0 y - t * U' y * v 0 y`. At each `y ∈ [a, b]` the streamwise
velocity is thus an affine function of `t ∈ J`, with slope `-U' y * v 0 y`; this growth of `u`,
driven through the shear by the wall-normal velocity, is known as the lift-up mechanism. If `J`
contains every `t ≥ 0`, then `|u t y|` tends to infinity as `t → ∞` at each `y ∈ [a, b]` where this
slope is nonzero. If the four fields are `exp (σ * t)` times functions of `y` alone, with a complex
rate `σ ≠ 0`, then these functions vanish on `[a, b]`.

In the proof, let `φ` and `ψ` be the changes of `v` and `w` between two times. They satisfy
`∂_y φ + i * β * ψ = 0` and `φ` vanishes at the walls, so by parts the integral over `[a, b]` of
`re (conj φ * ∂_y p + conj ψ * i * β * p)` is zero at every time: the pressure does no work on
`(φ, ψ)`. Integrating in time gives `∫ (|φ| ^ 2 + |ψ| ^ 2) = 0`. So `v` and `w` are constant in
time, the spanwise equation gives `p = 0`, and the streamwise equation is integrated in time. The
argument uses no second derivatives.

**With viscosity.** Each of the three momentum equations gains the term
`(∂_y ^ 2 - β ^ 2) / Re`, for a Reynolds number `Re > 0`, applied to its velocity component, and all
three components vanish at the walls. The system is posed for all times `t ≥ 0`. The profile `U`
is differentiable on `[a, b]`; at each time `u`, `v` and `w` are twice continuously differentiable
and `p` is differentiable in `y`; and `u`, `v`, `w`, `p`, `∂_y p` and the second `y`-derivatives
of `u`, `v` and `w` are jointly continuous in `(t, y)`, including at `t = 0`. Two estimates are
proved for the kinetic energy, each with its own further assumption on the profile `U`.

* If `U` is continuously differentiable on `[a, b]` and `|U'| ≤ S` there, the energy at every time
  `t ≥ 0` is at most `1 + S ^ 2 * Re ^ 2 / (2 * β ^ 4)` times its initial value.
* If `U` is three times continuously differentiable on `[a, b]`, then for each initial velocity
  `(u₀, v₀, w₀)` such that `U' * v₀` is not identically zero on `[a, b]` there are constants `c > 0`
  and `τ > 0`, independent of `Re`, such that every solution with this initial velocity reaches at
  least `c * Re ^ 2` times its initial energy at some time in `[0, τ * Re]`. This is growth only
  when `c * Re ^ 2 > 1`; otherwise the initial time will do.

For the second estimate, the integral over `[a, b]` of the squared modulus of the change of the
cross-flow `(v, w)` since time `0` is at most a constant times `t / Re`. For times up to a small
multiple of `Re` the forcing `-U' * v` of `u` is therefore close to `-U' * v₀` in `L²`; no pointwise
closeness is claimed. Hence the integral of `re (conj (U' * v₀) * u)` changes at a rate bounded away
from zero, up to viscous terms that are small as long as the `L²` norm of `u` is small compared with
`Re`.

The existence of solutions of the viscous system is not proved. The estimates concern the solutions
that exist in the sense of the definition, whose regularity includes the initial time. No decay at
large times is proved, and the constants `c` and `τ` are not claimed to be optimal.

## ii. Key results

All names are in the namespace `FluidDynamics.HydrodynamicStability`.

- `InviscidStreamwiseIndependentDisturbance`: a solution of the inviscid system.
- `InviscidStreamwiseIndependentDisturbance.lift_up`: on the time interval `J` and for
  `y ∈ [a, b]`, `p` vanishes, `v` and `w` are constant in time and `u` is affine in time with slope
  `-U' * v 0`.
- `InviscidStreamwiseIndependentDisturbance.tendsto_norm_u_atTop`: if `J` contains every `t ≥ 0`,
  then `|u|` tends to infinity as `t → ∞` at each `y ∈ [a, b]` where `U' * v 0` is nonzero.
- `InviscidStreamwiseIndependentDisturbance.eq_zero_of_exponential`: if the fields are
  `exp (σ * t)` times functions of `y`, with `σ ≠ 0`, these functions vanish on `[a, b]`.
- `ViscousStreamwiseIndependentDisturbance`: a solution of the viscous system.
- `ViscousStreamwiseIndependentDisturbance.energy_le`: if `U` is continuously differentiable on
  `[a, b]` with `|U'| ≤ S` there, the energy at every time `t ≥ 0` is at most
  `1 + S ^ 2 * Re ^ 2 / (2 * β ^ 4)` times its initial value.
- `ViscousStreamwiseIndependentDisturbance.exists_transient_growth`: the lower bound of order
  `Re ^ 2` for the energy reached by time `τ * Re`, for a profile `U` three times continuously
  differentiable on `[a, b]` and a fixed initial velocity with `U' * v₀` not identically zero on
  `[a, b]`.

## iii. Table of contents

- A. The real pairing of two amplitudes
- B. The inviscid problem
- C. The lift-up mechanism
- D. The viscous problem
- E. Estimates for the viscous problem
- F. Transient growth of the energy
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set Filter
open scoped ComplexConjugate

/-! ### A. The real pairing of two amplitudes -/

section Pairing

variable {a b : ℝ} {f g f' g' : ℝ → ℂ}

/-- The interval integral from `a` to `b` of the real part of `conj f * g`. -/
private noncomputable def pairing (a b : ℝ) (f g : ℝ → ℂ) : ℝ :=
  ∫ y in a..b, (conj (f y) * g y).re

/-- If `f` and `g` are continuous on `s`, then so is the real part of `conj f * g`. -/
private lemma continuousOn_re_conj_mul {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (conj (f x) * g x).re) s :=
  Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hf).mul hg)

/-- If `f` and `g` have derivatives `f'` and `g'` within `s` at `y`, then the real part of
`conj f * g` has derivative `re (conj f' * g + conj f * g')` within `s` at `y`. -/
private lemma hasDerivWithinAt_re_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {s : Set ℝ} {y : ℝ}
    (hf : HasDerivWithinAt f f' s y) (hg : HasDerivWithinAt g g' s y) :
    HasDerivWithinAt (fun x => (conj (f x) * g x).re) (conj f' * g y + conj (f y) * g').re s y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hf).mul hg)

/-- Integration by parts for the pairing: if `f` vanishes at `a` and `b`, then the pairing of `f`
with `g'` is minus the pairing of `f'` with `g`. -/
private lemma pairing_deriv_right (hab : a ≤ b)
    (hf : ∀ y ∈ Icc a b, HasDerivWithinAt f (f' y) (Icc a b) y)
    (hg : ∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y)
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (ha : f a = 0) (hb : f b = 0) :
    pairing a b f g' = -pairing a b f' g := by
  have cf : ContinuousOn f (Icc a b) := fun y hy => (hf y hy).continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun y hy => (hg y hy).continuousWithinAt
  have h1 := (continuousOn_re_conj_mul hf' cg).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    hab
  have h2 := (continuousOn_re_conj_mul cf hg').intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    hab
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_re_conj_mul cf cg)
    (fun y hy => (hasDerivWithinAt_re_conj_mul (hf y (Ioo_subset_Icc_self hy))
      (hg y (Ioo_subset_Icc_self hy))).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
    (by simpa only [Complex.add_re] using h1.add h2)
  simp only [Complex.add_re] at h3
  rw [intervalIntegral.integral_add h1 h2] at h3
  simp only [ha, hb, map_zero, zero_mul, Complex.zero_re, sub_zero] at h3
  simp only [pairing]
  linarith

/-- The pairing is additive in its second argument, for continuous functions. -/
private lemma pairing_add_right (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b)) :
    pairing a b f (fun y => g y + g' y) = pairing a b f g + pairing a b f g' := by
  simp only [pairing, mul_add, Complex.add_re]
  exact intervalIntegral.integral_add
    ((continuousOn_re_conj_mul hf hg).intervalIntegrable_of_Icc hab)
    ((continuousOn_re_conj_mul hf hg').intervalIntegrable_of_Icc hab)

/-- The pairing with a real multiple of a function. -/
private lemma pairing_const_mul_right (r : ℝ) (f g : ℝ → ℂ) :
    pairing a b f (fun y => (r : ℂ) * g y) = r * pairing a b f g := by
  rw [pairing, pairing, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp
  ring

/-- The pairing with the negative of a function. -/
private lemma pairing_neg_right (f g : ℝ → ℂ) :
    pairing a b f (fun y => -g y) = -pairing a b f g := by
  simpa using pairing_const_mul_right (a := a) (b := b) (-1) f g

/-- The pairing is symmetric. -/
private lemma pairing_comm (f g : ℝ → ℂ) : pairing a b f g = pairing a b g f := by
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp
  ring

/-- For every `ρ > 0`, the pairing of two continuous functions is at most
`ρ / 2 * ∫ |f| ^ 2 + (∫ |g| ^ 2) / (2 * ρ)` in absolute value. -/
private lemma abs_pairing_le {ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    |pairing a b f g| ≤ ρ / 2 * pairing a b f f + pairing a b g g / (2 * ρ) := by
  have i1 := (continuousOn_re_conj_mul hf hg).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    hab
  have i2 := (continuousOn_re_conj_mul hf hf).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    hab
  have i3 := (continuousOn_re_conj_mul hg hg).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    hab
  have hr : pairing a b g g / (2 * ρ) = (2 * ρ)⁻¹ * pairing a b g g := div_eq_inv_mul _ _
  rw [hr, pairing, pairing, pairing, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i2.const_mul _) (i3.const_mul _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab i1.abs ((i2.const_mul _).add (i3.const_mul _))
      fun y _ => ?_)
  have e : ∀ q : ℝ, ρ / 2 * q ^ 2 = (2 * ρ)⁻¹ * (ρ * q) ^ 2 := fun q => by
    field_simp
  have hi : 0 < (2 * ρ)⁻¹ := by positivity
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have e1 := e (f y).re
  have e2 := e (f y).im
  have e3 : ∀ q r : ℝ, (2 * ρ)⁻¹ * (2 * (ρ * q * r)) = q * r := fun q r => by
    field_simp
  have e4 := e3 (f y).re (g y).re
  have e5 := e3 (f y).im (g y).im
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hi.le (sq_nonneg (ρ * (f y).re + (g y).re)),
      mul_nonneg hi.le (sq_nonneg (ρ * (f y).im + (g y).im))]
  · nlinarith [mul_nonneg hi.le (sq_nonneg (ρ * (f y).re - (g y).re)),
      mul_nonneg hi.le (sq_nonneg (ρ * (f y).im - (g y).im))]

/-- The pairing of a difference of continuous functions with a continuous function. -/
private lemma pairing_sub_left (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hf' : ContinuousOn f' (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    pairing a b (fun y => f y - f' y) g = pairing a b f g - pairing a b f' g := by
  simp only [pairing, map_sub, sub_mul, Complex.sub_re]
  exact intervalIntegral.integral_sub
    ((continuousOn_re_conj_mul hf hg).intervalIntegrable_of_Icc hab)
    ((continuousOn_re_conj_mul hf' hg).intervalIntegrable_of_Icc hab)

/-- The pairing only depends on the values of the functions on `[a, b]`. -/
private lemma pairing_congr {f₁ g₁ : ℝ → ℂ} (hab : a ≤ b) (hf : EqOn f f₁ (Icc a b))
    (hg : EqOn g g₁ (Icc a b)) : pairing a b f g = pairing a b f₁ g₁ :=
  intervalIntegral.integral_congr fun y hy => by
    rw [uIcc_of_le hab] at hy
    simp only [hf hy, hg hy]

/-- The pressure does no work on an incompressible velocity field with no flow through the walls:
if `V' = -(i * β * W)` and `V` vanishes at `a` and `b`, then the pairings of `V` with `P'` and of
`W` with `i * β * P` add up to zero. -/
private lemma pairing_pressure {β : ℝ} {V W P P' : ℝ → ℂ} (hab : a ≤ b)
    (hV : ∀ y ∈ Icc a b, HasDerivWithinAt V (-(Complex.I * β * W y)) (Icc a b) y)
    (hW : ContinuousOn W (Icc a b))
    (hP : ∀ y ∈ Icc a b, HasDerivWithinAt P (P' y) (Icc a b) y)
    (hP' : ContinuousOn P' (Icc a b)) (ha : V a = 0) (hb : V b = 0) :
    pairing a b V P' + pairing a b W (fun y => Complex.I * β * P y) = 0 := by
  rw [pairing_deriv_right hab hV hP (by fun_prop) hP' ha hb, neg_add_eq_zero]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp
  ring

/-- For `a ≤ b`, the pairing of a function with itself is nonnegative. -/
private lemma pairing_self_nonneg (hab : a ≤ b) (f : ℝ → ℂ) : 0 ≤ pairing a b f f :=
  intervalIntegral.integral_nonneg hab fun y _ => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-- For `a < b`, the pairing with itself of a function that is continuous on `[a, b]` and nonzero at
some point of `[a, b]` is positive. -/
private lemma pairing_self_pos (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hne : ∃ y ∈ Icc a b, f y ≠ 0) : 0 < pairing a b f f := by
  obtain ⟨y, hy, hfy⟩ := hne
  refine intervalIntegral.integral_pos hab (continuousOn_re_conj_mul hf hf) (fun x _ => ?_)
    ⟨y, hy, ?_⟩
  · rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hfy

/-- The integral over `[a, b]` of a function `F t y` at time `t₁` is its integral at time `t₀` plus
the integral over `[t₀, t₁]` of the integral over `[a, b]` of the time derivative `F'`, when `F'` is
jointly continuous on `[t₀, t₁] × [a, b]`. -/
private lemma integral_eq_add_integral_deriv {t₀ t₁ : ℝ} {F F' : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (ht : t₀ ≤ t₁) (h₀ : ContinuousOn (F t₀) (Icc a b)) (h₁ : ContinuousOn (F t₁) (Icc a b))
    (hF' : ContinuousOn (Function.uncurry F') (Icc t₀ t₁ ×ˢ Icc a b))
    (hF : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun s => F s y) (F' t y) (Icc t₀ t₁) t) :
    ∫ y in a..b, F t₁ y
      = (∫ y in a..b, F t₀ y) + ∫ t in t₀..t₁, ∫ y in a..b, F' t y := by
  have hint : MeasureTheory.IntegrableOn (Function.uncurry F') (uIoc t₀ t₁ ×ˢ uIoc a b) := by
    rw [uIoc_of_le ht, uIoc_of_le hab]
    exact (hF'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint, ← sub_eq_iff_eq_add',
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable_of_Icc hab)
      (h₀.intervalIntegrable_of_Icc hab)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hab] at hy
  have hc : ContinuousOn (fun t => F' t y) (Icc t₀ t₁) :=
    hF'.comp (f := fun t => (t, y)) (by fun_prop) fun t ht => ⟨ht, hy⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun t ht => (hF t ht y hy).continuousWithinAt)
    (fun t ht => (hF t (Ioo_subset_Icc_self ht) y hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hc.intervalIntegrable_of_Icc ht)).symm

/-- If the time derivative `F'` of `F t y` is jointly continuous on `[t₀, t₁] × [a, b]` and its
integral over `[a, b]` is at most `C` at each time, then the integral of `F` over `[a, b]` grows by
at most `C * (t₁ - t₀)`. -/
private lemma integral_le_add_of_deriv_le {t₀ t₁ C : ℝ} {F F' : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (ht : t₀ ≤ t₁) (h₀ : ContinuousOn (F t₀) (Icc a b)) (h₁ : ContinuousOn (F t₁) (Icc a b))
    (hF' : ContinuousOn (Function.uncurry F') (Icc t₀ t₁ ×ˢ Icc a b))
    (hF : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun s => F s y) (F' t y) (Icc t₀ t₁) t)
    (hC : ∀ t ∈ Icc t₀ t₁, ∫ y in a..b, F' t y ≤ C) :
    ∫ y in a..b, F t₁ y ≤ (∫ y in a..b, F t₀ y) + C * (t₁ - t₀) := by
  have hint : MeasureTheory.IntegrableOn (Function.uncurry F') (Ioc t₀ t₁ ×ˢ Ioc a b) :=
    (hF'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
    ← MeasureTheory.Measure.prod_restrict] at hint
  have hint' : IntervalIntegrable (fun t => ∫ y in a..b, F' t y) MeasureTheory.volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simp only [intervalIntegral.integral_of_le hab]
    exact hint.integral_prod_left
  rw [integral_eq_add_integral_deriv hab ht h₀ h₁ hF' hF]
  have h2 := intervalIntegral.integral_mono_on ht hint' intervalIntegrable_const hC
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
  linarith

end Pairing

/-! ### B. The inviscid problem -/

/-- A streamwise-independent disturbance, with spanwise wavenumber `β ≠ 0`, of the inviscid
parallel flow with velocity `U y` in the `x` direction between the walls `y = a` and `y = b`, where
`a < b`, over a time interval `J` that contains `0` and more than one point.

The amplitudes `u`, `v`, `w` of the streamwise, wall-normal and spanwise velocity and the pressure
amplitude `p` are functions of the time `t` and of `y`. For `t ∈ J` and `y ∈ [a, b]` they satisfy
`∂ₜu = -U' * v`, `∂ₜv = -∂_y p`, `∂ₜw = -(i * β * p)` and `∂_y v + i * β * w = 0`,
and `v` vanishes at both walls. Time derivatives are taken within `J` and derivatives in `y` within
`[a, b]`.

The regularity assumed is that `U` is differentiable on `[a, b]`; that, at each time, `v` and `p`
are differentiable and `w` is continuous in `y`; and that `p` and `∂_y p` are jointly continuous in
`(t, y)`. The time derivatives of `u`, `v` and `w` are only required to exist. -/
structure InviscidStreamwiseIndependentDisturbance (J : Set ℝ) (a b β : ℝ) (U : ℝ → ℝ)
    (u v w p : ℝ → ℝ → ℂ) : Prop where
  /-- The walls are distinct, with `a` below `b`. -/
  lt : a < b
  /-- The spanwise wavenumber is nonzero. -/
  β_ne_zero : β ≠ 0
  /-- The set of times is an interval. -/
  ordConnected : J.OrdConnected
  /-- The set of times is not a single point. -/
  nontrivial : J.Nontrivial
  /-- The initial time `0` is one of the times. -/
  zero_mem : 0 ∈ J
  /-- The velocity profile is differentiable on `[a, b]`. -/
  differentiableOn_U : DifferentiableOn ℝ U (Icc a b)
  /-- At each time the wall-normal velocity is differentiable on `[a, b]`. -/
  differentiableOn_v : ∀ t ∈ J, DifferentiableOn ℝ (v t) (Icc a b)
  /-- At each time the spanwise velocity is continuous on `[a, b]`. -/
  continuousOn_w : ∀ t ∈ J, ContinuousOn (w t) (Icc a b)
  /-- At each time the pressure is differentiable on `[a, b]`. -/
  differentiableOn_p : ∀ t ∈ J, DifferentiableOn ℝ (p t) (Icc a b)
  /-- The pressure is jointly continuous in time and in `y`. -/
  continuousOn_p : ContinuousOn (fun q : ℝ × ℝ => p q.1 q.2) (J ×ˢ Icc a b)
  /-- The wall-normal pressure gradient is jointly continuous in time and in `y`. -/
  continuousOn_deriv_p :
    ContinuousOn (fun q : ℝ × ℝ => derivWithin (p q.1) (Icc a b) q.2) (J ×ˢ Icc a b)
  /-- The streamwise momentum equation. -/
  momentum_x : ∀ t ∈ J, ∀ y ∈ Icc a b,
    HasDerivWithinAt (fun s => u s y) (-(((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y)) J t
  /-- The wall-normal momentum equation. -/
  momentum_y : ∀ t ∈ J, ∀ y ∈ Icc a b,
    HasDerivWithinAt (fun s => v s y) (-derivWithin (p t) (Icc a b) y) J t
  /-- The spanwise momentum equation. -/
  momentum_z : ∀ t ∈ J, ∀ y ∈ Icc a b,
    HasDerivWithinAt (fun s => w s y) (-(Complex.I * β * p t y)) J t
  /-- The continuity equation. -/
  continuity : ∀ t ∈ J, ∀ y ∈ Icc a b,
    derivWithin (v t) (Icc a b) y + Complex.I * β * w t y = 0
  /-- There is no flow through the lower wall. -/
  v_left : ∀ t ∈ J, v t a = 0
  /-- There is no flow through the upper wall. -/
  v_right : ∀ t ∈ J, v t b = 0

namespace InviscidStreamwiseIndependentDisturbance

variable {J : Set ℝ} {a b β : ℝ} {U : ℝ → ℝ} {u v w p : ℝ → ℝ → ℂ}

/-- Derivatives within the set of times are unique. -/
private lemma uniqueDiffOn (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p) :
    UniqueDiffOn ℝ J := by
  obtain ⟨s, hs, t, ht, hst⟩ := h.nontrivial.exists_lt
  exact uniqueDiffOn_convex h.ordConnected.convex
    ((nonempty_Ioo.2 hst).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (h.ordConnected.out hs ht)) isOpen_Ioo))

/-- At each time in `J`, the pressure force does no work on the change of the velocity between two
times in `J`. -/
private lemma pressure_work (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p)
    {t₀ t₁ s : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) (hs : s ∈ J) :
    ∫ y in a..b, ((conj (v t₁ y - v t₀ y) * (-derivWithin (p s) (Icc a b) y)).re
      + (conj (w t₁ y - w t₀ y) * (-(Complex.I * β * p s y))).re) = 0 := by
  have hv : ∀ t ∈ J, ∀ y ∈ Icc a b,
      HasDerivWithinAt (v t) (-(Complex.I * β * w t y)) (Icc a b) y := fun t ht y hy =>
    (h.differentiableOn_v t ht y hy).hasDerivWithinAt.congr_deriv
      (eq_neg_of_add_eq_zero_left (h.continuity t ht y hy))
  have cp : ContinuousOn (p s) (Icc a b) := (h.differentiableOn_p s hs).continuousOn
  have cp' : ContinuousOn (derivWithin (p s) (Icc a b)) (Icc a b) :=
    h.continuousOn_deriv_p.comp (f := fun y => (s, y)) (by fun_prop) fun y hy => ⟨hs, hy⟩
  have cv : ContinuousOn (fun y => v t₁ y - v t₀ y) (Icc a b) :=
    (h.differentiableOn_v _ h₁).continuousOn.sub (h.differentiableOn_v _ h₀).continuousOn
  have cw : ContinuousOn (fun y => w t₁ y - w t₀ y) (Icc a b) :=
    (h.continuousOn_w _ h₁).sub (h.continuousOn_w _ h₀)
  have key := pairing_pressure (β := β) h.lt.le
    (fun y hy => ((hv _ h₁ y hy).fun_sub (hv _ h₀ y hy)).congr_deriv
      (show _ = -(Complex.I * β * (w t₁ y - w t₀ y)) by ring)) cw
    (fun y hy => (h.differentiableOn_p s hs y hy).hasDerivWithinAt) cp'
    (by simp [h.v_left _ h₁, h.v_left _ h₀]) (by simp [h.v_right _ h₁, h.v_right _ h₀])
  have cq : ContinuousOn (fun y => -(Complex.I * β * p s y)) (Icc a b) := by fun_prop
  rw [intervalIntegral.integral_add
    ((continuousOn_re_conj_mul cv cp'.fun_neg).intervalIntegrable_of_Icc h.lt.le)
    ((continuousOn_re_conj_mul cw cq).intervalIntegrable_of_Icc h.lt.le)]
  change pairing a b _ (fun y => -derivWithin (p s) (Icc a b) y)
    + pairing a b _ (fun y => -(Complex.I * β * p s y)) = 0
  rw [pairing_neg_right, pairing_neg_right, ← neg_add, key, neg_zero]

/-- Between two times `t₀ ≤ t₁` the wall-normal and spanwise velocities do not change. -/
private lemma cross_flow_eq_of_le (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) (ht : t₀ ≤ t₁) {y : ℝ} (hy : y ∈ Icc a b) :
    v t₁ y = v t₀ y ∧ w t₁ y = w t₀ y := by
  have hJ : Icc t₀ t₁ ⊆ J := h.ordConnected.out h₀ h₁
  set φ : ℝ → ℂ := fun y => v t₁ y - v t₀ y
  set ψ : ℝ → ℂ := fun y => w t₁ y - w t₀ y
  have cφ : ContinuousOn φ (Icc a b) :=
    (h.differentiableOn_v _ h₁).continuousOn.sub (h.differentiableOn_v _ h₀).continuousOn
  have cψ : ContinuousOn ψ (Icc a b) := (h.continuousOn_w _ h₁).sub (h.continuousOn_w _ h₀)
  have hc : ∀ t ∈ J, ContinuousOn
      (fun y => (conj (φ y) * v t y).re + (conj (ψ y) * w t y).re) (Icc a b) := fun t ht =>
    (continuousOn_re_conj_mul cφ (h.differentiableOn_v _ ht).continuousOn).add
      (continuousOn_re_conj_mul cψ (h.continuousOn_w _ ht))
  have key := integral_eq_add_integral_deriv
    (F := fun t y => (conj (φ y) * v t y).re + (conj (ψ y) * w t y).re)
    (F' := fun t y => (conj (φ y) * (-derivWithin (p t) (Icc a b) y)).re
      + (conj (ψ y) * (-(Complex.I * β * p t y))).re) h.lt.le ht (hc _ h₀) (hc _ h₁) ?_ ?_
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => h.pressure_work h₀ h₁
        (hJ (by rwa [uIcc_of_le ht] at hs)), intervalIntegral.integral_zero, add_zero,
      ← sub_eq_zero, ← intervalIntegral.integral_sub
        ((hc _ h₁).intervalIntegrable_of_Icc h.lt.le)
        ((hc _ h₀).intervalIntegrable_of_Icc h.lt.le)] at key
    have hsum : ∀ x, (conj (φ x) * v t₁ x).re + (conj (ψ x) * w t₁ x).re
        - ((conj (φ x) * v t₀ x).re + (conj (ψ x) * w t₀ x).re)
        = Complex.normSq (φ x) + Complex.normSq (ψ x) := fun x => by
      simp only [φ, ψ, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im]
      ring
    simp only [hsum] at key
    by_contra hne
    refine (intervalIntegral.integral_pos h.lt ?_ (fun x _ => add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)) ⟨y, hy, ?_⟩).ne' key
    · exact (Complex.continuous_normSq.comp_continuousOn cφ).add
        (Complex.continuous_normSq.comp_continuousOn cψ)
    · refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        fun h0 => hne ?_
      have h1 := Complex.normSq_nonneg (φ y)
      have h2 := Complex.normSq_nonneg (ψ y)
      exact ⟨sub_eq_zero.1 (Complex.normSq_eq_zero.1 (by linarith : Complex.normSq (φ y) = 0)),
        sub_eq_zero.1 (Complex.normSq_eq_zero.1 (by linarith : Complex.normSq (ψ y) = 0))⟩
  · have hsub : Icc t₀ t₁ ×ˢ Icc a b ⊆ J ×ˢ Icc a b := prod_mono hJ Subset.rfl
    have h2 : MapsTo Prod.snd (Icc t₀ t₁ ×ˢ Icc a b) (Icc a b) := fun q hq => hq.2
    exact (continuousOn_re_conj_mul (cφ.comp continuousOn_snd h2)
      (h.continuousOn_deriv_p.mono hsub).neg).add
      (continuousOn_re_conj_mul (cψ.comp continuousOn_snd h2)
        (continuousOn_const.mul (h.continuousOn_p.mono hsub)).neg)
  · intro t ht y hy
    have e1 := hasDerivWithinAt_re_conj_mul (hasDerivWithinAt_const t (Icc t₀ t₁) (φ y))
      ((h.momentum_y t (hJ ht) y hy).mono hJ)
    have e2 := hasDerivWithinAt_re_conj_mul (hasDerivWithinAt_const t (Icc t₀ t₁) (ψ y))
      ((h.momentum_z t (hJ ht) y hy).mono hJ)
    simpa using e1.fun_add e2

/-! ### C. The lift-up mechanism -/

/-- For an inviscid streamwise-independent disturbance, at every time `t ∈ J` and every
`y ∈ [a, b]` the wall-normal velocity has its value at time `0`: `v t y = v 0 y`. -/
lemma v_eq (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p) {t y : ℝ} (ht : t ∈ J)
    (hy : y ∈ Icc a b) : v t y = v 0 y := by
  rcases le_total 0 t with h0 | h0
  · exact (h.cross_flow_eq_of_le h.zero_mem ht h0 hy).1
  · exact (h.cross_flow_eq_of_le ht h.zero_mem h0 hy).1.symm

/-- For an inviscid streamwise-independent disturbance, at every time `t ∈ J` and every
`y ∈ [a, b]` the spanwise velocity has its value at time `0`: `w t y = w 0 y`. -/
lemma w_eq (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p) {t y : ℝ} (ht : t ∈ J)
    (hy : y ∈ Icc a b) : w t y = w 0 y := by
  rcases le_total 0 t with h0 | h0
  · exact (h.cross_flow_eq_of_le h.zero_mem ht h0 hy).2
  · exact (h.cross_flow_eq_of_le ht h.zero_mem h0 hy).2.symm

/-- For an inviscid streamwise-independent disturbance, the pressure vanishes at every time in `J`
and every point of `[a, b]`. -/
lemma p_eq_zero (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p) {t y : ℝ}
    (ht : t ∈ J) (hy : y ∈ Icc a b) : p t y = 0 := by
  have h1 := (h.uniqueDiffOn t ht).eq_deriv _ (h.momentum_z t ht y hy)
    ((hasDerivWithinAt_const t J (w 0 y)).congr (fun s hs => h.w_eq hs hy) (h.w_eq ht hy))
  have h2 : Complex.I * (β : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 h.β_ne_zero)
  exact (mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left h2

/-- For an inviscid streamwise-independent disturbance, the streamwise velocity at a time `t ∈ J`
and a point `y ∈ [a, b]` is `u 0 y - t * U' y * v 0 y`, with `U'` taken within `[a, b]`. -/
lemma u_eq (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p) {t y : ℝ}
    (ht : t ∈ J) (hy : y ∈ Icc a b) :
    u t y = u 0 y - t * ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v 0 y := by
  have hd : ∀ s ∈ J, HasDerivWithinAt
      (fun s : ℝ => u s y + s * ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v 0 y) 0 J s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s : ℝ => (s : ℂ)) 1 J s := by
      simpa using (hasDerivWithinAt_id s J).ofReal_comp
    refine ((h.momentum_x s hs y hy).add ((h1.mul_const _).mul_const _)).congr_deriv ?_
    rw [h.v_eq hs hy]
    ring
  have h1 := h.ordConnected.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => by
      rw [← toSpanSingleton_derivWithin, (hd s hs).derivWithin (h.uniqueDiffOn s hs)]
      simp) ht h.zero_mem
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
  exact eq_sub_of_add_eq h1

/-- The lift-up mechanism without viscosity. For an inviscid streamwise-independent disturbance over
the time interval `J`, at every time `t ∈ J` and every `y ∈ [a, b]` the pressure vanishes, the
wall-normal and spanwise velocities have their values at time `0`, and
`u t y = u 0 y - t * U' y * v 0 y`, where `U'` is the derivative of `U` within `[a, b]`. -/
theorem lift_up (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p) {t y : ℝ}
    (ht : t ∈ J) (hy : y ∈ Icc a b) :
    p t y = 0 ∧ v t y = v 0 y ∧ w t y = w 0 y ∧
      u t y = u 0 y - t * ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v 0 y :=
  ⟨h.p_eq_zero ht hy, h.v_eq ht hy, h.w_eq ht hy, h.u_eq ht hy⟩

/-- For an inviscid streamwise-independent disturbance over a time interval that contains every
`t ≥ 0`, the modulus of the streamwise velocity tends to infinity as `t → ∞` at every `y ∈ [a, b]`
with `U' y * v 0 y ≠ 0`, where `U'` is the derivative of `U` within `[a, b]`. -/
lemma tendsto_norm_u_atTop (h : InviscidStreamwiseIndependentDisturbance J a b β U u v w p)
    (hJ : Ici 0 ⊆ J) {y : ℝ} (hy : y ∈ Icc a b) (hne : derivWithin U (Icc a b) y * v 0 y ≠ 0) :
    Tendsto (fun t => ‖u t y‖) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => t * ‖derivWithin U (Icc a b) y * v 0 y‖ + -‖u 0 y‖)
      atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (norm_pos_iff.2 hne))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.u_eq (hJ ht) hy, mul_assoc]
  have h2 := norm_sub_norm_le ((t : ℂ) * (derivWithin U (Icc a b) y * v 0 y)) (u 0 y)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at h2
  rw [norm_sub_rev]
  linarith

/-- There is no exponential growth or decay: if the four fields of an inviscid
streamwise-independent disturbance are `exp (σ * t)` times functions of `y` alone, with a complex
rate `σ ≠ 0`, then these functions vanish on `[a, b]`. -/
lemma eq_zero_of_exponential {σ : ℂ} {u v w p : ℝ → ℂ} (hσ : σ ≠ 0)
    (h : InviscidStreamwiseIndependentDisturbance J a b β U (fun t y => Complex.exp (σ * t) * u y)
      (fun t y => Complex.exp (σ * t) * v y) (fun t y => Complex.exp (σ * t) * w y)
      (fun t y => Complex.exp (σ * t) * p y)) {y : ℝ} (hy : y ∈ Icc a b) :
    u y = 0 ∧ v y = 0 ∧ w y = 0 ∧ p y = 0 := by
  have hexp : ∀ z : ℂ, HasDerivWithinAt (fun t : ℝ => Complex.exp (σ * t) * z) (σ * z) J 0 :=
    fun z => by
      have h1 : HasDerivWithinAt (fun s : ℝ => σ * (s : ℂ)) (σ * 1) J 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) J).ofReal_comp).const_mul σ
      simpa using h1.cexp.mul_const z
  have hU := h.uniqueDiffOn 0 h.zero_mem
  have hp : p y = 0 := by simpa using h.p_eq_zero h.zero_mem hy
  have hv0 : σ * v y = 0 := hU.eq_deriv _ (hexp (v y))
    ((hasDerivWithinAt_const (0 : ℝ) J _).congr (fun s hs => h.v_eq hs hy) rfl)
  have hv := (mul_eq_zero.1 hv0).resolve_left hσ
  have hw := hU.eq_deriv _ (hexp (w y)) (h.momentum_z 0 h.zero_mem y hy)
  have hu := hU.eq_deriv _ (hexp (u y)) (h.momentum_x 0 h.zero_mem y hy)
  simp only [hp, hv, mul_zero, neg_zero] at hw hu
  exact ⟨(mul_eq_zero.1 hu).resolve_left hσ, hv, (mul_eq_zero.1 hw).resolve_left hσ, hp⟩

end InviscidStreamwiseIndependentDisturbance

/-! ### D. The viscous problem -/

/-- A streamwise-independent disturbance, with spanwise wavenumber `β ≠ 0`, of the viscous
parallel flow with velocity `U y` in the `x` direction between the no-slip walls `y = a` and
`y = b`, where `a < b`, at Reynolds number `Re > 0`, for all times `t ≥ 0`.

The amplitudes `u`, `v`, `w` of the streamwise, wall-normal and spanwise velocity and the pressure
amplitude `p` are functions of the time `t` and of `y`. For `t ≥ 0` and `y ∈ [a, b]` they satisfy
`∂ₜu = -U' * v + (∂_y ^ 2 u - β ^ 2 * u) / Re`,
`∂ₜv = -∂_y p + (∂_y ^ 2 v - β ^ 2 * v) / Re`,
`∂ₜw = -(i * β * p) + (∂_y ^ 2 w - β ^ 2 * w) / Re` and `∂_y v + i * β * w = 0`,
and `u`, `v` and `w` vanish at both walls. Time derivatives are taken within `[0, ∞)` and
derivatives in `y` within `[a, b]`.

The regularity assumed is that `U` is differentiable on `[a, b]`; that, at each time, `u`, `v` and
`w` are twice continuously differentiable and `p` is differentiable in `y`; and that `u`, `v`, `w`,
`p`, `∂_y p` and the second `y`-derivatives of `u`, `v` and `w` are jointly continuous in `(t, y)`.
This includes the initial time `t = 0`, which restricts the initial velocities covered. -/
structure ViscousStreamwiseIndependentDisturbance (a b β Re : ℝ) (U : ℝ → ℝ)
    (u v w p : ℝ → ℝ → ℂ) : Prop where
  /-- The walls are distinct, with `a` below `b`. -/
  lt : a < b
  /-- The spanwise wavenumber is nonzero. -/
  β_ne_zero : β ≠ 0
  /-- The Reynolds number is positive. -/
  re_pos : 0 < Re
  /-- The velocity profile is differentiable on `[a, b]`. -/
  differentiableOn_U : DifferentiableOn ℝ U (Icc a b)
  /-- At each time the streamwise velocity is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_u : ∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (u t) (Icc a b)
  /-- At each time the wall-normal velocity is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_v : ∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (v t) (Icc a b)
  /-- At each time the spanwise velocity is twice continuously differentiable on `[a, b]`. -/
  contDiffOn_w : ∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (w t) (Icc a b)
  /-- At each time the pressure is differentiable on `[a, b]`. -/
  differentiableOn_p : ∀ t ∈ Ici (0 : ℝ), DifferentiableOn ℝ (p t) (Icc a b)
  /-- The streamwise velocity is jointly continuous in time and in `y`. -/
  continuousOn_u : ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) (Ici 0 ×ˢ Icc a b)
  /-- The wall-normal velocity is jointly continuous in time and in `y`. -/
  continuousOn_v : ContinuousOn (fun q : ℝ × ℝ => v q.1 q.2) (Ici 0 ×ˢ Icc a b)
  /-- The spanwise velocity is jointly continuous in time and in `y`. -/
  continuousOn_w : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Ici 0 ×ˢ Icc a b)
  /-- The pressure is jointly continuous in time and in `y`. -/
  continuousOn_p : ContinuousOn (fun q : ℝ × ℝ => p q.1 q.2) (Ici 0 ×ˢ Icc a b)
  /-- The second derivative of `u` in `y` is jointly continuous in time and in `y`. -/
  continuousOn_deriv2_u : ContinuousOn
    (fun q : ℝ × ℝ => iteratedDerivWithin 2 (u q.1) (Icc a b) q.2) (Ici 0 ×ˢ Icc a b)
  /-- The second derivative of `v` in `y` is jointly continuous in time and in `y`. -/
  continuousOn_deriv2_v : ContinuousOn
    (fun q : ℝ × ℝ => iteratedDerivWithin 2 (v q.1) (Icc a b) q.2) (Ici 0 ×ˢ Icc a b)
  /-- The second derivative of `w` in `y` is jointly continuous in time and in `y`. -/
  continuousOn_deriv2_w : ContinuousOn
    (fun q : ℝ × ℝ => iteratedDerivWithin 2 (w q.1) (Icc a b) q.2) (Ici 0 ×ˢ Icc a b)
  /-- The wall-normal pressure gradient is jointly continuous in time and in `y`. -/
  continuousOn_deriv_p : ContinuousOn
    (fun q : ℝ × ℝ => derivWithin (p q.1) (Icc a b) q.2) (Ici 0 ×ˢ Icc a b)
  /-- The streamwise momentum equation. -/
  momentum_x : ∀ t ∈ Ici (0 : ℝ), ∀ y ∈ Icc a b, HasDerivWithinAt (fun s => u s y)
    (-(((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y)
      + (iteratedDerivWithin 2 (u t) (Icc a b) y - (β : ℂ) ^ 2 * u t y) / (Re : ℂ)) (Ici 0) t
  /-- The wall-normal momentum equation. -/
  momentum_y : ∀ t ∈ Ici (0 : ℝ), ∀ y ∈ Icc a b, HasDerivWithinAt (fun s => v s y)
    (-derivWithin (p t) (Icc a b) y
      + (iteratedDerivWithin 2 (v t) (Icc a b) y - (β : ℂ) ^ 2 * v t y) / (Re : ℂ)) (Ici 0) t
  /-- The spanwise momentum equation. -/
  momentum_z : ∀ t ∈ Ici (0 : ℝ), ∀ y ∈ Icc a b, HasDerivWithinAt (fun s => w s y)
    (-(Complex.I * β * p t y)
      + (iteratedDerivWithin 2 (w t) (Icc a b) y - (β : ℂ) ^ 2 * w t y) / (Re : ℂ)) (Ici 0) t
  /-- The continuity equation. -/
  continuity : ∀ t ∈ Ici (0 : ℝ), ∀ y ∈ Icc a b,
    derivWithin (v t) (Icc a b) y + Complex.I * β * w t y = 0
  /-- The streamwise velocity vanishes at the lower wall. -/
  u_left : ∀ t ∈ Ici (0 : ℝ), u t a = 0
  /-- The streamwise velocity vanishes at the upper wall. -/
  u_right : ∀ t ∈ Ici (0 : ℝ), u t b = 0
  /-- The wall-normal velocity vanishes at the lower wall. -/
  v_left : ∀ t ∈ Ici (0 : ℝ), v t a = 0
  /-- The wall-normal velocity vanishes at the upper wall. -/
  v_right : ∀ t ∈ Ici (0 : ℝ), v t b = 0
  /-- The spanwise velocity vanishes at the lower wall. -/
  w_left : ∀ t ∈ Ici (0 : ℝ), w t a = 0
  /-- The spanwise velocity vanishes at the upper wall. -/
  w_right : ∀ t ∈ Ici (0 : ℝ), w t b = 0

/-- Half the interval integral from `a` to `b` of `|u| ^ 2 + |v| ^ 2 + |w| ^ 2` at time `t`. For
ordered walls `a < b` this is the kinetic energy of the velocity amplitudes `u`, `v` and `w`. The
definition accepts any `a` and `b`, and the integral is oriented: the value is zero when `a = b` and
changes sign when `a` and `b` are swapped. If the integrand is not interval integrable between `a`
and `b`, Lean's integral, and so this value, is zero. -/
noncomputable def disturbanceEnergy (a b : ℝ) (u v w : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  (∫ y in a..b, (Complex.normSq (u t y) + Complex.normSq (v t y) + Complex.normSq (w t y))) / 2

section Laplacian

variable {a b β : ℝ} {f g : ℝ → ℂ}

/-- The operator `f ↦ f'' - β ^ 2 * f`, with the second derivative taken within `[a, b]`. -/
private noncomputable def lap (a b β : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  iteratedDerivWithin 2 f (Icc a b) y - (β : ℂ) ^ 2 * f y

/-- `f'' - β ^ 2 * f` is continuous when `f` is twice continuously differentiable. -/
private lemma continuousOn_lap (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContinuousOn (lap a b β f) (Icc a b) :=
  (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).sub
    (continuousOn_const.mul hf.continuousOn)

/-- If `g` vanishes at `a` and `b`, the pairing of `g` with `f'' - β ^ 2 * f` is minus the sum of
the pairing of `g'` with `f'` and `β ^ 2` times the pairing of `g` with `f`. -/
private lemma pairing_lap (hab : a < b) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (ha : g a = 0) (hb : g b = 0) :
    pairing a b g (lap a b β f)
      = -(pairing a b (derivWithin g (Icc a b)) (derivWithin f (Icc a b))
        + β ^ 2 * pairing a b g f) := by
  have hUD := uniqueDiffOn_Icc hab
  have cg' := hg.continuousOn_derivWithin hUD (by norm_num)
  have cf2 := hf.continuousOn_iteratedDerivWithin (m := 2) le_rfl hUD
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) := hf.derivWithin hUD (by norm_num)
  have h2 : ∀ y ∈ Icc a b, HasDerivWithinAt (derivWithin f (Icc a b))
      (iteratedDerivWithin 2 f (Icc a b) y) (Icc a b) y := fun y hy => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hf1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  have e1 : lap a b β f = fun y => iteratedDerivWithin 2 f (Icc a b) y
      + ((-β ^ 2 : ℝ) : ℂ) * f y := by
    funext y
    simp only [lap]
    push_cast
    ring
  rw [e1, pairing_add_right (g' := fun y => ((-β ^ 2 : ℝ) : ℂ) * f y) hab.le hg.continuousOn cf2
      (continuousOn_const.mul hf.continuousOn),
    pairing_const_mul_right, pairing_deriv_right hab.le
      (fun y hy => (hg.differentiableOn two_ne_zero y hy).hasDerivWithinAt) h2 cg' cf2 ha hb]
  ring

/-- For `a < b`, if `f` is twice continuously differentiable on `[a, b]` and vanishes at `a` and
`b`, the pairing of `f` with `f'' - β ^ 2 * f` is at most `-β ^ 2` times the pairing of `f` with
itself. -/
private lemma pairing_lap_self_le (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (ha : f a = 0) (hb : f b = 0) :
    pairing a b f (lap a b β f) ≤ -(β ^ 2 * pairing a b f f) := by
  rw [pairing_lap hab hf hf ha hb]
  linarith [pairing_self_nonneg hab.le (derivWithin f (Icc a b))]

/-- For `a < b`, if `f` is twice continuously differentiable on `[a, b]` and vanishes at `a` and
`b`, the pairing of `f` with `f'' - β ^ 2 * f` is at most zero. -/
private lemma pairing_lap_self_nonpos (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (ha : f a = 0) (hb : f b = 0) : pairing a b f (lap a b β f) ≤ 0 :=
  (pairing_lap_self_le hab hf ha hb).trans
    (neg_nonpos.2 (mul_nonneg (sq_nonneg β) (pairing_self_nonneg hab.le _)))

/-- The operator `f ↦ f'' - β ^ 2 * f` is symmetric for the pairing on functions that vanish at `a`
and `b`. -/
private lemma pairing_lap_comm (hab : a < b) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hga : g a = 0) (hgb : g b = 0) (hfa : f a = 0)
    (hfb : f b = 0) : pairing a b g (lap a b β f) = pairing a b (lap a b β g) f := by
  rw [pairing_lap hab hg hf hga hgb, pairing_comm (lap a b β g), pairing_lap hab hf hg hfa hfb,
    pairing_comm g f, pairing_comm (derivWithin g _)]

/-- The time derivative of `u` prescribed by the streamwise momentum equation. -/
private noncomputable def accelU (a b β Re : ℝ) (U : ℝ → ℝ) (u v : ℝ → ℝ → ℂ) (t y : ℝ) : ℂ :=
  -(((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y) + ((Re⁻¹ : ℝ) : ℂ) * lap a b β (u t) y

/-- The time derivative of `v` prescribed by the wall-normal momentum equation. -/
private noncomputable def accelV (a b β Re : ℝ) (v p : ℝ → ℝ → ℂ) (t y : ℝ) : ℂ :=
  -derivWithin (p t) (Icc a b) y + ((Re⁻¹ : ℝ) : ℂ) * lap a b β (v t) y

/-- The time derivative of `w` prescribed by the spanwise momentum equation. -/
private noncomputable def accelW (a b β Re : ℝ) (w p : ℝ → ℝ → ℂ) (t y : ℝ) : ℂ :=
  -(Complex.I * β * p t y) + ((Re⁻¹ : ℝ) : ℂ) * lap a b β (w t) y

end Laplacian

/-! ### E. Estimates for the viscous problem -/

namespace ViscousStreamwiseIndependentDisturbance

variable {a b β Re : ℝ} {U : ℝ → ℝ} {u v w p : ℝ → ℝ → ℂ}

/-- A function of `(t, y)` that is jointly continuous for `t ≥ 0` is continuous in `y` at each such
time. -/
private lemma continuousOn_slice {F : ℝ → ℝ → ℂ} {a b t : ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Ici 0 ×ˢ Icc a b)) (ht : t ∈ Ici (0 : ℝ)) :
    ContinuousOn (F t) (Icc a b) :=
  hF.comp (f := fun y => (t, y)) (by fun_prop) fun _ hy => ⟨ht, hy⟩

/-- The prescribed time derivative of `u` is jointly continuous when `U'` is continuous. -/
private lemma continuousOn_accelU (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    (hU : ContinuousOn (derivWithin U (Icc a b)) (Icc a b)) :
    ContinuousOn (fun q : ℝ × ℝ => accelU a b β Re U u v q.1 q.2) (Ici 0 ×ˢ Icc a b) :=
  (((Complex.continuous_ofReal.comp_continuousOn hU).comp continuousOn_snd
    (show MapsTo Prod.snd (Ici (0 : ℝ) ×ˢ Icc a b) (Icc a b) from fun _ hq => hq.2)).mul
      h.continuousOn_v).neg.add (continuousOn_const.mul
      (h.continuousOn_deriv2_u.sub (continuousOn_const.mul h.continuousOn_u)))

/-- The prescribed time derivative of `v` is jointly continuous. -/
private lemma continuousOn_accelV
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p) :
    ContinuousOn (fun q : ℝ × ℝ => accelV a b β Re v p q.1 q.2) (Ici 0 ×ˢ Icc a b) :=
  h.continuousOn_deriv_p.neg.add (continuousOn_const.mul
    (h.continuousOn_deriv2_v.sub (continuousOn_const.mul h.continuousOn_v)))

/-- The prescribed time derivative of `w` is jointly continuous. -/
private lemma continuousOn_accelW
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p) :
    ContinuousOn (fun q : ℝ × ℝ => accelW a b β Re w p q.1 q.2) (Ici 0 ×ˢ Icc a b) :=
  (continuousOn_const.mul h.continuousOn_p).neg.add (continuousOn_const.mul
    (h.continuousOn_deriv2_w.sub (continuousOn_const.mul h.continuousOn_w)))

/-- The streamwise momentum equation on `[0, T]`, in terms of `accelU`. -/
private lemma hasDerivWithinAt_u (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    {T t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun s => u s y) (accelU a b β Re U u v t y) (Icc 0 T) t :=
  ((h.momentum_x t ht.1 y hy).mono Icc_subset_Ici_self).congr_deriv (by
    simp only [accelU, lap, div_eq_inv_mul, Complex.ofReal_inv])

/-- The wall-normal momentum equation on `[0, T]`, in terms of `accelV`. -/
private lemma hasDerivWithinAt_v (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    {T t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun s => v s y) (accelV a b β Re v p t y) (Icc 0 T) t :=
  ((h.momentum_y t ht.1 y hy).mono Icc_subset_Ici_self).congr_deriv (by
    simp only [accelV, lap, div_eq_inv_mul, Complex.ofReal_inv])

/-- The spanwise momentum equation on `[0, T]`, in terms of `accelW`. -/
private lemma hasDerivWithinAt_w (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    {T t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun s => w s y) (accelW a b β Re w p t y) (Icc 0 T) t :=
  ((h.momentum_z t ht.1 y hy).mono Icc_subset_Ici_self).congr_deriv (by
    simp only [accelW, lap, div_eq_inv_mul, Complex.ofReal_inv])

/-- The pairing of a continuous amplitude with the time derivative of `u`. -/
private lemma pairing_accelU (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    (hU : ContinuousOn (derivWithin U (Icc a b)) (Icc a b)) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    pairing a b g (accelU a b β Re U u v t)
      = -pairing a b g (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y)
        + Re⁻¹ * pairing a b g (lap a b β (u t)) := by
  unfold accelU
  rw [pairing_add_right (g := fun y => -(((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y))
    (g' := fun y => ((Re⁻¹ : ℝ) : ℂ) * lap a b β (u t) y) h.lt.le hg
    ((Complex.continuous_ofReal.comp_continuousOn hU).mul (h.contDiffOn_v t ht).continuousOn).neg
    (continuousOn_const.mul (continuousOn_lap h.lt (h.contDiffOn_u t ht))), pairing_neg_right,
    pairing_const_mul_right]

/-- Pairing an incompressible cross-flow `(g, k)` with no flow through the walls with the time
derivative of `(v, w)` leaves only the viscous terms. -/
private lemma pairing_accelV_add_pairing_accelW
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p) {g k : ℝ → ℂ}
    (hg : ∀ y ∈ Icc a b, HasDerivWithinAt g (-(Complex.I * β * k y)) (Icc a b) y)
    (hk : ContinuousOn k (Icc a b)) (hga : g a = 0) (hgb : g b = 0) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    pairing a b g (accelV a b β Re v p t) + pairing a b k (accelW a b β Re w p t)
      = Re⁻¹ * (pairing a b g (lap a b β (v t)) + pairing a b k (lap a b β (w t))) := by
  have cg : ContinuousOn g (Icc a b) := fun y hy => (hg y hy).continuousWithinAt
  have cp := continuousOn_slice h.continuousOn_p ht
  have cp' : ContinuousOn (derivWithin (p t) (Icc a b)) (Icc a b) :=
    continuousOn_slice (F := fun t => derivWithin (p t) (Icc a b)) h.continuousOn_deriv_p ht
  have cv := continuousOn_lap (β := β) h.lt (h.contDiffOn_v t ht)
  have cw := continuousOn_lap (β := β) h.lt (h.contDiffOn_w t ht)
  have key := pairing_pressure h.lt.le hg hk
    (fun y hy => (h.differentiableOn_p t ht y hy).hasDerivWithinAt) cp' hga hgb
  unfold accelV accelW
  rw [pairing_add_right (g := fun y => -derivWithin (p t) (Icc a b) y)
      (g' := fun y => ((Re⁻¹ : ℝ) : ℂ) * lap a b β (v t) y) h.lt.le cg cp'.fun_neg
      (continuousOn_const.mul cv),
    pairing_add_right (g := fun y => -(Complex.I * β * p t y))
      (g' := fun y => ((Re⁻¹ : ℝ) : ℂ) * lap a b β (w t) y) h.lt.le hk (by fun_prop)
      (continuousOn_const.mul cw), pairing_neg_right, pairing_neg_right, pairing_const_mul_right,
    pairing_const_mul_right]
  linear_combination -key

/-- Let `g` and `k` be time-independent amplitudes of an incompressible cross-flow that vanishes at
the walls. If minus the pairing of `(g'' - β ^ 2 * g, k'' - β ^ 2 * k)` with `(v, w)` is at most `C`
on `[0, T]`, then the integral of `|v - g| ^ 2 + |w - k| ^ 2` grows by at most `2 * C * T / Re`. -/
private lemma cross_flow_distance_le
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p) {g k : ℝ → ℂ}
    (hg : ContDiffOn ℝ 2 g (Icc a b)) (hk : ContDiffOn ℝ 2 k (Icc a b))
    (hdiv : ∀ y ∈ Icc a b, derivWithin g (Icc a b) y + Complex.I * β * k y = 0)
    (hga : g a = 0) (hgb : g b = 0) (hka : k a = 0) (hkb : k b = 0) {C T : ℝ} (hT : 0 ≤ T)
    (hC : ∀ t ∈ Icc 0 T,
      -(pairing a b (lap a b β g) (v t) + pairing a b (lap a b β k) (w t)) ≤ C) :
    pairing a b (fun y => v T y - g y) (fun y => v T y - g y)
        + pairing a b (fun y => w T y - k y) (fun y => w T y - k y)
      ≤ pairing a b (fun y => v 0 y - g y) (fun y => v 0 y - g y)
        + pairing a b (fun y => w 0 y - k y) (fun y => w 0 y - k y) + 2 * C / Re * T := by
  have hdv : ∀ t ∈ Ici (0 : ℝ), ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun y => v t y - g y) (-(Complex.I * β * (w t y - k y))) (Icc a b) y := by
    intro t ht y hy
    refine ((h.contDiffOn_v t ht).differentiableOn two_ne_zero y hy).hasDerivWithinAt.fun_sub
      (hg.differentiableOn two_ne_zero y hy).hasDerivWithinAt |>.congr_deriv ?_
    linear_combination h.continuity t ht y hy - hdiv y hy
  have cδ : ∀ t ∈ Ici (0 : ℝ), ContinuousOn (fun y => v t y - g y) (Icc a b) := fun t ht =>
    (h.contDiffOn_v t ht).continuousOn.sub hg.continuousOn
  have cε : ∀ t ∈ Ici (0 : ℝ), ContinuousOn (fun y => w t y - k y) (Icc a b) := fun t ht =>
    (h.contDiffOn_w t ht).continuousOn.sub hk.continuousOn
  let F : ℝ → ℝ → ℝ := fun t y => (conj (v t y - g y) * (v t y - g y)).re
    + (conj (w t y - k y) * (w t y - k y)).re
  let V' := accelV a b β Re v p
  let W' := accelW a b β Re w p
  have cV' : ContinuousOn (fun q : ℝ × ℝ => V' q.1 q.2) (Ici 0 ×ˢ Icc a b) := h.continuousOn_accelV
  have cW' : ContinuousOn (fun q : ℝ × ℝ => W' q.1 q.2) (Ici 0 ×ˢ Icc a b) := h.continuousOn_accelW
  let F' : ℝ → ℝ → ℝ := fun t y => 2 * ((conj (v t y - g y) * V' t y).re
    + (conj (w t y - k y) * W' t y).re)
  have hsplit : ∀ t ∈ Ici (0 : ℝ), ∫ y in a..b, F t y
      = pairing a b (fun y => v t y - g y) (fun y => v t y - g y)
        + pairing a b (fun y => w t y - k y) (fun y => w t y - k y) := fun t ht =>
    intervalIntegral.integral_add
      ((continuousOn_re_conj_mul (cδ t ht) (cδ t ht)).intervalIntegrable_of_Icc h.lt.le)
      ((continuousOn_re_conj_mul (cε t ht) (cε t ht)).intervalIntegrable_of_Icc h.lt.le)
  have hsub : Icc 0 T ×ˢ Icc a b ⊆ Ici (0 : ℝ) ×ˢ Icc a b :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  have h2 : MapsTo Prod.snd (Icc 0 T ×ˢ Icc a b) (Icc a b) := fun q hq => hq.2
  have key := integral_le_add_of_deriv_le (F := F) (F' := F') (C := 2 * C / Re) h.lt.le hT
    ((continuousOn_re_conj_mul (cδ 0 self_mem_Ici) (cδ 0 self_mem_Ici)).add
      (continuousOn_re_conj_mul (cε 0 self_mem_Ici) (cε 0 self_mem_Ici)))
    ((continuousOn_re_conj_mul (cδ T hT) (cδ T hT)).add
      (continuousOn_re_conj_mul (cε T hT) (cε T hT)))
    (continuousOn_const.mul ((continuousOn_re_conj_mul ((h.continuousOn_v.mono hsub).sub
        (hg.continuousOn.comp continuousOn_snd h2)) (cV'.mono hsub)).add
      (continuousOn_re_conj_mul ((h.continuousOn_w.mono hsub).sub
        (hk.continuousOn.comp continuousOn_snd h2)) (cW'.mono hsub)))) ?_ ?_
  · rwa [hsplit T hT, hsplit 0 self_mem_Ici, sub_zero] at key
  · intro t ht y hy
    have ev : HasDerivWithinAt (fun s => v s y - g y) (V' t y) (Icc 0 T) t :=
      (h.hasDerivWithinAt_v ht hy).sub_const (g y)
    have ew : HasDerivWithinAt (fun s => w s y - k y) (W' t y) (Icc 0 T) t :=
      (h.hasDerivWithinAt_w ht hy).sub_const (k y)
    refine ((hasDerivWithinAt_re_conj_mul ev ev).fun_add
      (hasDerivWithinAt_re_conj_mul ew ew)).congr_deriv ?_
    simp only [F', Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · intro t ht
    have ht0 : t ∈ Ici (0 : ℝ) := ht.1
    have cv := continuousOn_lap (β := β) h.lt (h.contDiffOn_v t ht0)
    have cw := continuousOn_lap (β := β) h.lt (h.contDiffOn_w t ht0)
    have e1 : ∫ y in a..b, F' t y = 2 * (pairing a b (fun y => v t y - g y) (V' t)
        + pairing a b (fun y => w t y - k y) (W' t)) := by
      simp only [F']
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((continuousOn_re_conj_mul (cδ t ht0)
          (continuousOn_slice cV' ht0)).intervalIntegrable_of_Icc h.lt.le)
        ((continuousOn_re_conj_mul (cε t ht0)
          (continuousOn_slice cW' ht0)).intervalIntegrable_of_Icc h.lt.le)]
      rfl
    have e2 := h.pairing_accelV_add_pairing_accelW (hdv t ht0) (cε t ht0)
      (by simp [h.v_left t ht0, hga]) (by simp [h.v_right t ht0, hgb]) ht0
    rw [pairing_sub_left h.lt.le (h.contDiffOn_v t ht0).continuousOn hg.continuousOn cv,
      pairing_sub_left h.lt.le (h.contDiffOn_w t ht0).continuousOn hk.continuousOn cw,
      pairing_lap_comm h.lt hg (h.contDiffOn_v t ht0) hga hgb (h.v_left t ht0) (h.v_right t ht0),
      pairing_lap_comm h.lt hk (h.contDiffOn_w t ht0) hka hkb (h.w_left t ht0) (h.w_right t ht0)]
      at e2
    have n1 := pairing_lap_self_nonpos (β := β) h.lt (h.contDiffOn_v t ht0) (h.v_left t ht0)
      (h.v_right t ht0)
    have n2 := pairing_lap_self_nonpos (β := β) h.lt (h.contDiffOn_w t ht0) (h.w_left t ht0)
      (h.w_right t ht0)
    rw [e1, e2, div_eq_inv_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hC t ht]) (inv_nonneg.2 h.re_pos.le)

/-- If `χ` is a time-independent amplitude that vanishes at the walls, and at each time in `[0, T]`
the pairing of `χ` with `∂ₜu` is at most `C`, then the pairing of `χ` with `u` grows by at most
`C * T`. The pairing of `χ` with `∂ₜu` is written out with the streamwise momentum equation. -/
private lemma pairing_u_le (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    (hU : ContinuousOn (derivWithin U (Icc a b)) (Icc a b)) {χ : ℝ → ℂ}
    (hχ : ContDiffOn ℝ 2 χ (Icc a b)) (hχa : χ a = 0) (hχb : χ b = 0) {C T : ℝ} (hT : 0 ≤ T)
    (hC : ∀ t ∈ Icc 0 T, -pairing a b χ (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y)
      + Re⁻¹ * pairing a b (lap a b β χ) (u t) ≤ C) :
    pairing a b χ (u T) ≤ pairing a b χ (u 0) + C * T := by
  have h2 : MapsTo Prod.snd (Ici (0 : ℝ) ×ˢ Icc a b) (Icc a b) := fun q hq => hq.2
  have key := integral_le_add_of_deriv_le (F := fun t y => (conj (χ y) * u t y).re)
    (F' := fun t y => (conj (χ y) * accelU a b β Re U u v t y).re) (C := C) h.lt.le hT
    (continuousOn_re_conj_mul hχ.continuousOn (h.contDiffOn_u 0 self_mem_Ici).continuousOn)
    (continuousOn_re_conj_mul hχ.continuousOn (h.contDiffOn_u T hT).continuousOn)
    ((continuousOn_re_conj_mul (hχ.continuousOn.comp continuousOn_snd h2)
      (h.continuousOn_accelU hU)).mono (prod_mono Icc_subset_Ici_self Subset.rfl)) ?_ ?_
  · rwa [sub_zero] at key
  · intro t ht y hy
    simpa using hasDerivWithinAt_re_conj_mul (hasDerivWithinAt_const t (Icc 0 T) (χ y))
      (h.hasDerivWithinAt_u ht hy)
  · intro t ht
    have ht0 : t ∈ Ici (0 : ℝ) := ht.1
    change pairing a b χ (accelU a b β Re U u v t) ≤ C
    rw [h.pairing_accelU hU hχ.continuousOn ht0,
      pairing_lap_comm h.lt hχ (h.contDiffOn_u t ht0) hχa hχb (h.u_left t ht0) (h.u_right t ht0)]
    exact hC t ht

/-- At time `t`, twice the kinetic energy is the sum of the pairings of `u`, `v` and `w` with
themselves. -/
private lemma two_mul_energy (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    2 * disturbanceEnergy a b u v w t
      = pairing a b (u t) (u t) + pairing a b (v t) (v t) + pairing a b (w t) (w t) := by
  have i : ∀ {f : ℝ → ℂ}, ContDiffOn ℝ 2 f (Icc a b) →
      IntervalIntegrable (fun y => (conj (f y) * f y).re) MeasureTheory.volume a b := fun hf =>
    (continuousOn_re_conj_mul hf.continuousOn hf.continuousOn).intervalIntegrable_of_Icc h.lt.le
  have e : ∀ z : ℂ, Complex.normSq z = (conj z * z).re := fun z => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [disturbanceEnergy, mul_div_cancel₀ _ two_ne_zero]
  simp only [e]
  rw [intervalIntegral.integral_add ((i (h.contDiffOn_u t ht)).add (i (h.contDiffOn_v t ht)))
    (i (h.contDiffOn_w t ht)),
    intervalIntegral.integral_add (i (h.contDiffOn_u t ht)) (i (h.contDiffOn_v t ht))]
  rfl

/-- The energy of the cross-flow `(v, w)` does not exceed its initial value. -/
private lemma cross_flow_energy_le
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    pairing a b (v t) (v t) + pairing a b (w t) (w t)
      ≤ pairing a b (v 0) (v 0) + pairing a b (w 0) (w 0) := by
  have h0 : ∀ f : ℝ → ℂ, pairing a b (lap a b β (fun _ => 0)) f = 0 := fun f => by
    simp [pairing, lap]
  have key := h.cross_flow_distance_le (g := fun _ => 0) (k := fun _ => 0) (C := 0) contDiffOn_const
    contDiffOn_const (by simp) rfl rfl rfl rfl ht (fun s _ => by simp [h0])
  simpa only [sub_zero, mul_zero, zero_div, zero_mul, add_zero] using key

/-- After a time `t` the cross-flow `(v, w)` differs from its initial value, in mean square, by at
most `t / Re` times a constant fixed by the initial cross-flow. -/
private lemma cross_flow_drift_le
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    pairing a b (fun y => v t y - v 0 y) (fun y => v t y - v 0 y)
        + pairing a b (fun y => w t y - w 0 y) (fun y => w t y - w 0 y)
      ≤ (pairing a b (lap a b β (v 0)) (lap a b β (v 0))
          + pairing a b (lap a b β (w 0)) (lap a b β (w 0))
          + (pairing a b (v 0) (v 0) + pairing a b (w 0) (w 0))) / Re * t := by
  have h0 := self_mem_Ici (a := (0 : ℝ))
  have hz : ∀ f : ℝ → ℂ, pairing a b (fun y => f y - f y) (fun y => f y - f y) = 0 := fun f => by
    simp [pairing]
  have key := h.cross_flow_distance_le (g := v 0) (k := w 0) (T := t)
    (C := (pairing a b (lap a b β (v 0)) (lap a b β (v 0))
      + pairing a b (lap a b β (w 0)) (lap a b β (w 0))
      + (pairing a b (v 0) (v 0) + pairing a b (w 0) (w 0))) / 2)
    (h.contDiffOn_v 0 h0) (h.contDiffOn_w 0 h0) (h.continuity 0 h0) (h.v_left 0 h0)
    (h.v_right 0 h0) (h.w_left 0 h0) (h.w_right 0 h0) ht fun s hs => by
      have e := h.cross_flow_energy_le (t := s) hs.1
      have b1 := (abs_le.1 (abs_pairing_le h.lt.le one_pos
        (continuousOn_lap (β := β) h.lt (h.contDiffOn_v 0 h0))
        (h.contDiffOn_v s hs.1).continuousOn)).1
      have b2 := (abs_le.1 (abs_pairing_le h.lt.le one_pos
        (continuousOn_lap (β := β) h.lt (h.contDiffOn_w 0 h0))
        (h.contDiffOn_w s hs.1).continuousOn)).1
      linarith
  rw [hz, hz, zero_add, zero_add, mul_div_cancel₀ _ two_ne_zero] at key
  exact key

/-- The growth estimate with explicit constants. Write `χ = U' * v 0` and let `m > 0` be the
integral of `|χ| ^ 2`. Let `Q`, `G` and `B` be upper bounds for the integral of `|U' * χ| ^ 2`, for
the integral of `|χ'' - β ^ 2 * χ| ^ 2` and for the constant in the drift estimate. If the constants
satisfy the stated inequalities and the pairing of `χ` with `u 0` is at most `Re * (τ * m / 16)`,
then at some time in `[0, τ * Re]` the integral of `|u| ^ 2` is at least `ε * Re ^ 2`. -/
private lemma exists_le_pairing_u
    (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    (hU : ContDiffOn ℝ 3 U (Icc a b)) {χ : ℝ → ℂ}
    (hχ : χ = fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v 0 y) {m Q G B l r τ ε : ℝ}
    (hm : m = pairing a b χ χ) (hm0 : 0 < m)
    (hQ : pairing a b (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y)
      (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y) ≤ Q)
    (hG : pairing a b (lap a b β χ) (lap a b β χ) ≤ G)
    (hB : pairing a b (lap a b β (v 0)) (lap a b β (v 0))
      + pairing a b (lap a b β (w 0)) (lap a b β (w 0))
      + (pairing a b (v 0) (v 0) + pairing a b (w 0) (w 0)) ≤ B)
    (hl : 0 < l) (hr : 0 < r) (hτ : 0 < τ) (hlQ : l * Q ≤ m / 2) (hτB : B * τ ≤ l * (m / 2))
    (hrG : r * G ≤ m / 4) (hεr : ε ≤ r * (m / 4)) (hετ : ε < τ ^ 2 * m / 64)
    (hu : pairing a b χ (u 0) ≤ Re * (τ * m / 16)) :
    ∃ t ∈ Icc 0 (τ * Re), ε * Re ^ 2 ≤ pairing a b (u t) (u t) := by
  by_contra! hcon
  have hRe := h.re_pos
  have h0 := self_mem_Ici (a := (0 : ℝ))
  have hUD := uniqueDiffOn_Icc h.lt
  have hd : ContDiffOn ℝ 2 (derivWithin U (Icc a b)) (Icc a b) := hU.derivWithin hUD (by norm_num)
  have hdc : ContDiffOn ℝ 2 (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ)) (Icc a b) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hd
  have hχ2 : ContDiffOn ℝ 2 χ (Icc a b) := hχ ▸ hdc.mul (h.contDiffOn_v 0 h0)
  have hχa : χ a = 0 := by simp [hχ, h.v_left 0 h0]
  have hχb : χ b = 0 := by simp [hχ, h.v_right 0 h0]
  have cdχ : ContinuousOn (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y) (Icc a b) :=
    hdc.continuousOn.mul hχ2.continuousOn
  have hT : 0 ≤ τ * Re := by positivity
  -- moving the real factor `U'` across the pairing
  have hmove : ∀ f : ℝ → ℂ, pairing a b χ (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * f y)
      = pairing a b (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y) f := fun f => by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp
    ring
  have hrate : ∀ t ∈ Icc 0 (τ * Re),
      -pairing a b χ (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y)
        + Re⁻¹ * pairing a b (lap a b β χ) (u t) ≤ -(m / 4) := by
    intro t ht
    have cv := (h.contDiffOn_v t ht.1).continuousOn
    have cv0 := (h.contDiffOn_v 0 h0).continuousOn
    -- the forcing stays close to its initial value
    have f1 : pairing a b χ (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v t y)
        = m + pairing a b (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y)
          (fun y => v t y - v 0 y) := by
      rw [pairing_comm _ (fun y => v t y - v 0 y), pairing_sub_left h.lt.le cv cv0 cdχ,
        pairing_comm (v t), pairing_comm (v 0), ← hmove, ← hmove, hm]
      simp only [hχ]
      ring
    have f2 := (abs_le.1 (abs_pairing_le h.lt.le hl cdχ (cv.fun_sub cv0))).1
    have f3 : pairing a b (fun y => v t y - v 0 y) (fun y => v t y - v 0 y) ≤ l * (m / 2) := by
      have e1 := h.cross_flow_drift_le ht.1
      have e2 := pairing_self_nonneg h.lt.le (fun y => w t y - w 0 y)
      have hB0 : 0 ≤ B := le_trans (add_nonneg (add_nonneg (pairing_self_nonneg h.lt.le _)
        (pairing_self_nonneg h.lt.le _)) (add_nonneg (pairing_self_nonneg h.lt.le _)
        (pairing_self_nonneg h.lt.le _))) hB
      have e3 := mul_le_mul (div_le_div_of_nonneg_right hB hRe.le) ht.2 ht.1
        (div_nonneg hB0 hRe.le)
      have e4 : B / Re * (τ * Re) = B * τ := by field_simp
      linarith
    have f4 : pairing a b (fun y => v t y - v 0 y) (fun y => v t y - v 0 y) / (2 * l) ≤ m / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have f5 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ l / 2)
    -- the viscous term is small while `u` is small
    have g1 := (abs_le.1 (abs_pairing_le h.lt.le (mul_pos hRe hr)
      (continuousOn_lap (β := β) h.lt hχ2) (h.contDiffOn_u t ht.1).continuousOn)).2
    have g2 := mul_le_mul_of_nonneg_left g1 (inv_nonneg.2 hRe.le)
    have g3 : Re⁻¹ * (Re * r / 2 * pairing a b (lap a b β χ) (lap a b β χ)
        + pairing a b (u t) (u t) / (2 * (Re * r)))
        = r / 2 * pairing a b (lap a b β χ) (lap a b β χ)
          + pairing a b (u t) (u t) / (2 * r * Re ^ 2) := by
      field_simp
    have g4 := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ r / 2)
    have g5 : pairing a b (u t) (u t) / (2 * r * Re ^ 2) ≤ m / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hcon t ht, mul_le_mul_of_nonneg_right hεr (sq_nonneg Re)]
    rw [f1]
    linarith
  have hfin := h.pairing_u_le hd.continuousOn hχ2 hχa hχb hT hrate
  have k1 := (abs_le.1 (abs_pairing_le h.lt.le (by positivity : 0 < Re * (τ / 8)) hχ2.continuousOn
    (h.contDiffOn_u _ hT).continuousOn)).1
  have k2 : pairing a b (u (τ * Re)) (u (τ * Re)) / (2 * (Re * (τ / 8))) ≤ Re * (τ * m / 16) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hcon _ (right_mem_Icc.2 hT), mul_lt_mul_of_pos_right hετ (pow_pos hRe 2)]
  rw [← hm] at k1
  nlinarith [mul_pos (mul_pos hRe hτ) hm0]

/-! ### F. Transient growth of the energy -/

/-- An upper bound for the energy growth. For a viscous streamwise-independent disturbance, if `U`
is continuously differentiable on `[a, b]` and `|U'| ≤ S` there, with `U'` taken within `[a, b]`,
then at every time `t ≥ 0` the kinetic energy is at most `1 + S ^ 2 * Re ^ 2 / (2 * β ^ 4)` times
its initial value. -/
theorem energy_le (h : ViscousStreamwiseIndependentDisturbance a b β Re U u v w p)
    (hU : ContDiffOn ℝ 1 U (Icc a b)) {S : ℝ} (hS : ∀ y ∈ Icc a b, |derivWithin U (Icc a b) y| ≤ S)
    {t : ℝ} (ht : 0 ≤ t) :
    disturbanceEnergy a b u v w t
      ≤ (1 + S ^ 2 * Re ^ 2 / (2 * β ^ 4)) * disturbanceEnergy a b u v w 0 := by
  have hRe := h.re_pos
  have hβ : 0 < β ^ 2 := by have := h.β_ne_zero; positivity
  have hd : ContinuousOn (derivWithin U (Icc a b)) (Icc a b) :=
    hU.continuousOn_derivWithin (uniqueDiffOn_Icc h.lt) le_rfl
  have h0 := self_mem_Ici (a := (0 : ℝ))
  set κ := S ^ 2 * Re ^ 2 / (2 * β ^ 4) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have cu : ∀ s ∈ Ici (0 : ℝ), ContinuousOn (u s) (Icc a b) := fun s hs =>
    (h.contDiffOn_u s hs).continuousOn
  have cv : ∀ s ∈ Ici (0 : ℝ), ContinuousOn (v s) (Icc a b) := fun s hs =>
    (h.contDiffOn_v s hs).continuousOn
  have cw : ∀ s ∈ Ici (0 : ℝ), ContinuousOn (w s) (Icc a b) := fun s hs =>
    (h.contDiffOn_w s hs).continuousOn
  let I : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ := fun f g y => (conj (f y) * g y).re
  -- the integral of a weighted sum of three products
  have hsplit : ∀ f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℂ, ContinuousOn f₁ (Icc a b) →
      ContinuousOn f₂ (Icc a b) → ContinuousOn f₃ (Icc a b) → ContinuousOn g₁ (Icc a b) →
      ContinuousOn g₂ (Icc a b) → ContinuousOn g₃ (Icc a b) →
      ∫ y in a..b, (I f₁ g₁ y + κ * (I f₂ g₂ y + I f₃ g₃ y))
        = pairing a b f₁ g₁ + κ * (pairing a b f₂ g₂ + pairing a b f₃ g₃) := by
    intro f₁ f₂ f₃ g₁ g₂ g₃ c1 c2 c3 d1 d2 d3
    have i1 := (continuousOn_re_conj_mul c1 d1).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) h.lt.le
    have i2 := (continuousOn_re_conj_mul c2 d2).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) h.lt.le
    have i3 := (continuousOn_re_conj_mul c3 d3).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) h.lt.le
    rw [intervalIntegral.integral_add i1 ((i2.add i3).const_mul κ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add i2 i3]
    rfl
  have hc : ∀ s ∈ Ici (0 : ℝ), ContinuousOn
      (fun y => I (u s) (u s) y + κ * (I (v s) (v s) y + I (w s) (w s) y)) (Icc a b) := fun s hs =>
    (continuousOn_re_conj_mul (cu s hs) (cu s hs)).add (continuousOn_const.mul
      ((continuousOn_re_conj_mul (cv s hs) (cv s hs)).add
        (continuousOn_re_conj_mul (cw s hs) (cw s hs))))
  have key := integral_le_add_of_deriv_le
    (F := fun s y => I (u s) (u s) y + κ * (I (v s) (v s) y + I (w s) (w s) y))
    (F' := fun s y => 2 * (I (u s) (accelU a b β Re U u v s) y
      + κ * (I (v s) (accelV a b β Re v p s) y + I (w s) (accelW a b β Re w p s) y)))
    (C := 0) h.lt.le ht (hc 0 h0) (hc t ht) ?_ ?_ ?_
  · rw [hsplit _ _ _ _ _ _ (cu t ht) (cv t ht) (cw t ht) (cu t ht) (cv t ht) (cw t ht),
      hsplit _ _ _ _ _ _ (cu 0 h0) (cv 0 h0) (cw 0 h0) (cu 0 h0) (cv 0 h0) (cw 0 h0)] at key
    have e0 := h.two_mul_energy h0
    have e1 := h.two_mul_energy ht
    have e2 := h.cross_flow_energy_le ht
    have n1 := mul_nonneg hκ0 (pairing_self_nonneg h.lt.le (u 0))
    have n2 := mul_nonneg hκ0 (pairing_self_nonneg h.lt.le (v t))
    have n3 := mul_nonneg hκ0 (pairing_self_nonneg h.lt.le (w t))
    have e3 : κ * (2 * disturbanceEnergy a b u v w 0) = κ * pairing a b (u 0) (u 0)
        + κ * (pairing a b (v 0) (v 0) + pairing a b (w 0) (w 0)) := by
      rw [e0]
      ring
    linarith
  · refine ContinuousOn.mono ?_ (prod_mono Icc_subset_Ici_self Subset.rfl)
    exact continuousOn_const.mul ((continuousOn_re_conj_mul h.continuousOn_u
      (h.continuousOn_accelU hd)).add (continuousOn_const.mul
        ((continuousOn_re_conj_mul h.continuousOn_v h.continuousOn_accelV).add
          (continuousOn_re_conj_mul h.continuousOn_w h.continuousOn_accelW))))
  · intro s hs y hy
    have du := h.hasDerivWithinAt_u hs hy
    have dv := h.hasDerivWithinAt_v hs hy
    have dw := h.hasDerivWithinAt_w hs hy
    refine ((hasDerivWithinAt_re_conj_mul du du).fun_add (((hasDerivWithinAt_re_conj_mul dv
      dv).fun_add (hasDerivWithinAt_re_conj_mul dw dw)).const_mul κ)).congr_deriv ?_
    simp only [I, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · intro s hs
    have hs0 : s ∈ Ici (0 : ℝ) := hs.1
    rw [intervalIntegral.integral_const_mul, hsplit _ _ _ _ _ _ (cu s hs0) (cv s hs0) (cw s hs0)
      (continuousOn_slice (h.continuousOn_accelU hd) hs0)
      (continuousOn_slice h.continuousOn_accelV hs0) (continuousOn_slice h.continuousOn_accelW hs0),
      h.pairing_accelU hd (cu s hs0) hs0, h.pairing_accelV_add_pairing_accelW
        (fun y hy => (((h.contDiffOn_v s hs0).differentiableOn two_ne_zero y hy).hasDerivWithinAt
          ).congr_deriv (eq_neg_of_add_eq_zero_left (h.continuity s hs0 y hy)))
        (cw s hs0) (h.v_left s hs0) (h.v_right s hs0) hs0]
    have n1 := pairing_lap_self_le (β := β) h.lt (h.contDiffOn_u s hs0) (h.u_left s hs0)
      (h.u_right s hs0)
    have n2 := pairing_lap_self_le (β := β) h.lt (h.contDiffOn_v s hs0) (h.v_left s hs0)
      (h.v_right s hs0)
    have n3 := pairing_lap_self_le (β := β) h.lt (h.contDiffOn_w s hs0) (h.w_left s hs0)
      (h.w_right s hs0)
    have cdv : ContinuousOn (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v s y) (Icc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn hd).mul (cv s hs0)
    -- the forcing of `u` by `v` is absorbed by the dissipation of `u` and of the cross-flow
    have n4 := (abs_le.1 (abs_pairing_le h.lt.le (by positivity : 0 < Re⁻¹ * β ^ 2)
      (cu s hs0) cdv)).1
    have n5 : pairing a b (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v s y)
        (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v s y)
        ≤ S ^ 2 * pairing a b (v s) (v s) := by
      rw [pairing, pairing, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h.lt.le
        ((continuousOn_re_conj_mul cdv cdv).intervalIntegrable_of_Icc h.lt.le)
        ((continuousOn_const.mul
          (continuousOn_re_conj_mul (cv s hs0) (cv s hs0))).intervalIntegrable_of_Icc h.lt.le)
        fun y hy => ?_
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.ofReal_re, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hS y hy)).1 (abs_le.1 (hS y hy)).2)
        (Complex.normSq_nonneg _)
    have n6 : κ * (Re⁻¹ * β ^ 2) = S ^ 2 / (2 * (Re⁻¹ * β ^ 2)) := by
      rw [hκ]
      field_simp
    have n7 := div_le_div_of_nonneg_right n5 (by positivity : 0 ≤ 2 * (Re⁻¹ * β ^ 2))
    rw [mul_div_right_comm, ← n6] at n7
    have n8 := mul_le_mul_of_nonneg_left n1 (inv_nonneg.2 hRe.le)
    have n9 := mul_le_mul_of_nonneg_left (add_le_add n2 n3)
      (mul_nonneg hκ0 (inv_nonneg.2 hRe.le))
    have n10 := mul_nonneg (mul_nonneg hκ0 (by positivity : 0 ≤ Re⁻¹ * β ^ 2))
      (pairing_self_nonneg h.lt.le (w s))
    have n11 := mul_nonneg (by positivity : 0 ≤ Re⁻¹ * β ^ 2) (pairing_self_nonneg h.lt.le (u s))
    linarith

/-- Transient growth of order `Re ^ 2`. Let `U` be three times continuously differentiable on
`[a, b]`, and let `(u₀, v₀, w₀)` be an initial velocity such that `U' * v₀` is not identically zero
on `[a, b]`, with `U'` taken within `[a, b]`. Then there are `c > 0` and `τ > 0`, depending on `a`,
`b`, `β`, `U` and the initial velocity but not on the Reynolds number, such that every viscous
streamwise-independent disturbance, at any Reynolds number `Re`, that has this initial velocity
reaches at some time in `[0, τ * Re]` a kinetic energy of at least `c * Re ^ 2` times its initial
one.

The theorem does not assert that a disturbance with a given initial velocity exists. When
`c * Re ^ 2 ≤ 1` the conclusion already holds at time `0`; growth is asserted for larger `Re`. -/
theorem exists_transient_growth {u₀ v₀ w₀ : ℝ → ℂ} (hU : ContDiffOn ℝ 3 U (Icc a b))
    (hne : ∃ y ∈ Icc a b, ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v₀ y ≠ 0) :
    ∃ c > 0, ∃ τ > 0, ∀ (Re : ℝ) (u v w p : ℝ → ℝ → ℂ),
      ViscousStreamwiseIndependentDisturbance a b β Re U u v w p →
      (∀ y ∈ Icc a b, u 0 y = u₀ y ∧ v 0 y = v₀ y ∧ w 0 y = w₀ y) →
      ∃ t ∈ Icc 0 (τ * Re),
        c * Re ^ 2 * disturbanceEnergy a b u v w 0 ≤ disturbanceEnergy a b u v w t := by
  -- if no disturbance has the given initial velocity there is nothing to prove
  by_cases hex : ∃ (Re : ℝ) (u v w p : ℝ → ℝ → ℂ),
      ViscousStreamwiseIndependentDisturbance a b β Re U u v w p ∧
        ∀ y ∈ Icc a b, u 0 y = u₀ y ∧ v 0 y = v₀ y ∧ w 0 y = w₀ y
  swap
  · exact ⟨1, one_pos, 1, one_pos, fun Re u v w p h h0 => absurd ⟨Re, u, v, w, p, h, h0⟩ hex⟩
  have hlap : ∀ {f g : ℝ → ℂ}, EqOn f g (Icc a b) → EqOn (lap a b β f) (lap a b β g) (Icc a b) :=
    fun hfg y hy => by simp only [lap, iteratedDerivWithin_congr hfg hy, hfg hy]
  obtain ⟨hab, hv₀⟩ : a < b ∧ ContinuousOn v₀ (Icc a b) := by
    obtain ⟨Re, u, v, w, p, h, h0⟩ := hex
    exact ⟨h.lt, (h.contDiffOn_v 0 self_mem_Ici).continuousOn.congr fun y hy => (h0 y hy).2.1.symm⟩
  have hd : ContinuousOn (derivWithin U (Icc a b)) (Icc a b) :=
    hU.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  set χ : ℝ → ℂ := fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v₀ y with hχ
  set m := pairing a b χ χ with hm
  set Q := pairing a b (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y)
    (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * χ y) with hQ
  set G := pairing a b (lap a b β χ) (lap a b β χ) with hG
  set E := pairing a b v₀ v₀ + pairing a b w₀ w₀ with hE
  set E₀ := pairing a b u₀ u₀ with hE₀
  set P := |pairing a b χ u₀| with hP
  set B := pairing a b (lap a b β v₀) (lap a b β v₀) + pairing a b (lap a b β w₀) (lap a b β w₀)
    + E with hB
  have hm0 : 0 < m := pairing_self_pos hab
    ((Complex.continuous_ofReal.comp_continuousOn hd).mul hv₀) hne
  have hQ0 : 0 ≤ Q := pairing_self_nonneg hab.le _
  have hG0 : 0 ≤ G := pairing_self_nonneg hab.le _
  have hE0 : 0 < E := add_pos_of_pos_of_nonneg
    (pairing_self_pos hab hv₀ (hne.imp fun y hy => ⟨hy.1, right_ne_zero_of_mul hy.2⟩))
    (pairing_self_nonneg hab.le _)
  have hE₀0 : 0 ≤ E₀ := pairing_self_nonneg hab.le _
  have hP0 : 0 ≤ P := abs_nonneg _
  have hB0 : 0 < B := add_pos_of_nonneg_of_pos (add_nonneg (pairing_self_nonneg hab.le _)
    (pairing_self_nonneg hab.le _)) hE0
  set l := m / (2 * (Q + 1)) with hl
  set r := m / (4 * (G + 1)) with hr
  set τ := l * (m / 2) / B with hτ
  set ε := min (r * (m / 4)) (τ ^ 2 * m / 128) with hε
  have hl0 : 0 < l := by positivity
  have hr0 : 0 < r := by positivity
  have hτ0 : 0 < τ := by positivity
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  set R := 16 * P / (τ * m) with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨min (ε / (E₀ + E)) (1 / (R + 1) ^ 2), lt_min (by positivity) (by positivity), τ, hτ0,
    fun Re u v w p h h0 => ?_⟩
  have hRe := h.re_pos
  have hen : ∀ t ∈ Ici (0 : ℝ), 0 ≤ disturbanceEnergy a b u v w t := fun t ht => by
    have e1 := h.two_mul_energy ht
    linarith [pairing_self_nonneg hab.le (u t), pairing_self_nonneg hab.le (v t),
      pairing_self_nonneg hab.le (w t)]
  have hen0 := hen 0 self_mem_Ici
  -- for small Reynolds numbers the initial time will do
  rcases le_or_gt Re R with hReR | hReR
  · refine ⟨0, left_mem_Icc.2 (by positivity), ?_⟩
    have e1 : min (ε / (E₀ + E)) (1 / (R + 1) ^ 2) * Re ^ 2 ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact pow_le_pow_left₀ hRe.le (by linarith) 2
    exact mul_le_of_le_one_left hen0 e1
  have huE : EqOn (u 0) u₀ (Icc a b) := fun y hy => (h0 y hy).1
  have hvE : EqOn (v 0) v₀ (Icc a b) := fun y hy => (h0 y hy).2.1
  have hwE : EqOn (w 0) w₀ (Icc a b) := fun y hy => (h0 y hy).2.2
  have hχE : EqOn (fun y => ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v 0 y) χ (Icc a b) :=
    fun y hy => by simp only [hχ, hvE hy]
  obtain ⟨t, ht, hu⟩ := h.exists_le_pairing_u hU rfl (m := m) (Q := Q)
    (G := G) (B := B) (l := l) (r := r) (τ := τ) (ε := ε)
    (by rw [hm, pairing_congr hab.le hχE hχE]) hm0
    (le_of_eq (pairing_congr hab.le (fun y hy => congrArg _ (hχE hy))
      fun y hy => congrArg _ (hχE hy)))
    (le_of_eq (pairing_congr hab.le (hlap hχE) (hlap hχE)))
    (le_of_eq (by rw [pairing_congr hab.le (hlap hvE) (hlap hvE),
      pairing_congr hab.le (hlap hwE) (hlap hwE), pairing_congr hab.le hvE hvE,
      pairing_congr hab.le hwE hwE]))
    hl0 hr0 hτ0
    (by rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
    (by rw [hτ, mul_div_cancel₀ _ hB0.ne'])
    (by rw [hr, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
    (min_le_left _ _)
    ((min_le_right _ _).trans_lt (by
      have : 0 < τ ^ 2 * m := by positivity
      linarith))
    (by
      rw [pairing_congr hab.le hχE huE]
      refine (le_abs_self _).trans ?_
      rw [hR, div_lt_iff₀ (by positivity)] at hReR
      linarith)
  refine ⟨t, ht, ?_⟩
  have e0 := h.two_mul_energy (self_mem_Ici (a := (0 : ℝ)))
  have e1 := h.two_mul_energy ht.1
  rw [pairing_congr hab.le huE huE, pairing_congr hab.le hvE hvE, pairing_congr hab.le hwE hwE,
    ← hE₀, add_assoc, ← hE] at e0
  have e2 : ε / (E₀ + E) * Re ^ 2 * (2 * disturbanceEnergy a b u v w 0) = ε * Re ^ 2 := by
    rw [e0]
    field_simp
  have e3 := pairing_self_nonneg h.lt.le (v t)
  have e4 := pairing_self_nonneg h.lt.le (w t)
  have e5 := mul_le_mul_of_nonneg_right (min_le_left (ε / (E₀ + E)) (1 / (R + 1) ^ 2))
    (mul_nonneg (sq_nonneg Re) hen0)
  linarith

end ViscousStreamwiseIndependentDisturbance

end FluidDynamics.HydrodynamicStability
