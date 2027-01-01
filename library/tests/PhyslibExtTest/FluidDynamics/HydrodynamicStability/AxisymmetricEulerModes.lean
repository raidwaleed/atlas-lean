/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.AxisymmetricEulerModes
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the axisymmetric Euler modes

## i. Overview

Modes are those of `AxisymmetricEulerMode`; the derivation of its amplitude equations from the
linearised Euler equations is not formalised. The examples:

- for a mode in the sense of `AxisymmetricEulerMode`, its radial velocity amplitude is an
  `AxisymmetricSwirlMode` with the same data;
- for an `AxisymmetricSwirlMode`, there are amplitudes `v`, `w`, `p` that make an
  `AxisymmetricEulerMode` with the same data;
- for a mode in the sense of `AxisymmetricEulerMode` whose Rayleigh discriminant is nonnegative on
  `[R₁, R₂]`, `s.re = 0`;
- for a mode in the sense of `AxisymmetricEulerMode` of a uniform rotation (constant angular
  velocity `ω`), `s.re = 0`, with no hypothesis on the discriminant;
- on `[√π, √(2 * π)]`, with axial wavenumber `1`, growth rate `I` and
  `Ω r = √(1 / 4 + 2 * r ^ 2 / 3)`, an explicit mode with radial velocity amplitude
  `sin (r ^ 2) / r` exists and the Rayleigh discriminant is nonnegative there, so the hypotheses of
  the stability condition can hold together;
- for all real `R₁`, `R₂`, every `Ω` and every complex `s`, with `k = 0`, there are amplitudes `u`,
  `v`, `w`, `p`, with `p` the constant `1`, that satisfy the four amplitude identities at every real
  `r` and the boundary conditions on `u`, and this `u` is not an `AxisymmetricSwirlMode`; the proof
  takes `u = v = w = 0`, a spatially constant pressure shift, which the condition `k ≠ 0` of
  `AxisymmetricEulerMode` excludes.

## ii. Key results

This file contains only examples, one private auxiliary lemma and axiom checks.

## iii. Table of contents

- A. Applications
- B. An explicit mode
- C. The case of zero wavenumber
-/

open Set FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.AxisymmetricEulerModes

/-! ### A. Applications -/

section

variable {R₁ R₂ k : ℝ} {Ω : ℝ → ℝ} {s : ℂ} {u v w p : ℝ → ℂ}

/-- The radial velocity amplitude of a mode solves the radial eigenvalue problem. -/
example (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p) : AxisymmetricSwirlMode R₁ R₂ k Ω s u :=
  h.axisymmetricSwirlMode

/-- A solution of the radial eigenvalue problem comes from velocity and pressure amplitudes. -/
example (h : AxisymmetricSwirlMode R₁ R₂ k Ω s u) :
    ∃ v w p : ℝ → ℂ, AxisymmetricEulerMode R₁ R₂ k Ω s u v w p :=
  axisymmetricSwirlMode_iff_exists_axisymmetricEulerMode.1 h

/-- A mode has `s.re = 0` when the Rayleigh discriminant is nonnegative on `[R₁, R₂]`. -/
example (h : AxisymmetricEulerMode R₁ R₂ k Ω s u v w p)
    (hΦ : ∀ r ∈ Icc R₁ R₂, 0 ≤ rayleighDiscriminant R₁ R₂ Ω r) : s.re = 0 :=
  h.re_eq_zero hΦ

/-- A mode of a uniform rotation, with constant angular velocity `ω`, has `s.re = 0`. -/
example {ω : ℝ} (h : AxisymmetricEulerMode R₁ R₂ k (fun _ => ω) s u v w p) : s.re = 0 := by
  refine h.re_eq_zero fun r hr => ?_
  rw [rayleighDiscriminant_eq_two_mul h.pos h.lt (differentiableOn_const ω) hr,
    derivWithin_fun_const]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  exact mul_self_nonneg _

end

/-! ### B. An explicit mode -/

/-- For every `r`, the function `x ↦ √(1 / 4 + 2 * x ^ 2 / 3)` has the derivative
`2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3))` at `r`. -/
private lemma hasDerivAt_sqrt (r : ℝ) : HasDerivAt (fun x : ℝ => √(1 / 4 + 2 * x ^ 2 / 3))
    (2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3))) r := by
  have h0 : 0 < 1 / 4 + 2 * r ^ 2 / 3 := by positivity
  have h1 : √(1 / 4 + 2 * r ^ 2 / 3) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine ((((hasDerivAt_pow 2 r).const_mul 2).div_const 3).const_add (1 / 4)
    |>.sqrt h0.ne').congr_deriv ?_
  field_simp
  norm_num

/-- The hypotheses of the stability condition can hold together. On `[√π, √(2 * π)]`, with axial
wavenumber `1`, growth rate `I` and `Ω r = √(1 / 4 + 2 * r ^ 2 / 3)`, there is a mode with radial
velocity amplitude `sin (r ^ 2) / r`, and the Rayleigh discriminant is nonnegative. The proof uses
the pressure amplitude `-2 * I * cos (r ^ 2)` and the axial velocity amplitude
`2 * I * cos (r ^ 2)`. -/
example : ∃ v w p : ℝ → ℂ,
    AxisymmetricEulerMode √Real.pi √(2 * Real.pi) 1 (fun r => √(1 / 4 + 2 * r ^ 2 / 3)) Complex.I
      (fun r => ((Real.sin (r ^ 2) / r : ℝ) : ℂ)) v w p ∧
    ∀ r ∈ Icc √Real.pi √(2 * Real.pi), 0 ≤ rayleighDiscriminant √Real.pi √(2 * Real.pi)
      (fun r => √(1 / 4 + 2 * r ^ 2 / 3)) r := by
  have hR : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hlt : √Real.pi < √(2 * Real.pi) :=
    Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_pos])
  have hUD := uniqueDiffOn_Icc hlt
  have hr0 : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), r ≠ 0 := fun r hr => (hR.trans_le hr.1).ne'
  have hΩ0 : ∀ r : ℝ, 0 < √(1 / 4 + 2 * r ^ 2 / 3) := fun r => Real.sqrt_pos.2 (by positivity)
  have hΩ2 : ∀ r : ℝ, √(1 / 4 + 2 * r ^ 2 / 3) ^ 2 = 1 / 4 + 2 * r ^ 2 / 3 := fun r =>
    Real.sq_sqrt (by positivity)
  have dΩ : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), derivWithin
      (fun x : ℝ => √(1 / 4 + 2 * x ^ 2 / 3)) (Icc √Real.pi √(2 * Real.pi)) r
        = 2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3)) := fun r hr =>
    (hasDerivAt_sqrt r).hasDerivWithinAt.derivWithin (hUD r hr)
  have dp : ∀ r : ℝ, HasDerivAt (fun x : ℝ => -2 * Complex.I * ((Real.cos (x ^ 2) : ℝ) : ℂ))
      (-2 * Complex.I * ((-Real.sin (r ^ 2) * (2 * r) : ℝ) : ℂ)) r := fun r => by
    refine HasDerivAt.const_mul _ (HasDerivAt.ofReal_comp ?_)
    simpa using (hasDerivAt_pow 2 r).cos
  have dru : ∀ r ∈ Icc √Real.pi √(2 * Real.pi), HasDerivWithinAt
      (fun x : ℝ => (x : ℂ) * ((Real.sin (x ^ 2) / x : ℝ) : ℂ))
      ((Real.cos (r ^ 2) * (2 * r) : ℝ) : ℂ) (Icc √Real.pi √(2 * Real.pi)) r := fun r hr => by
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (x ^ 2)) (Real.cos (r ^ 2) * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).sin
    refine h1.ofReal_comp.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) hr
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (hr0 x hx)]
  refine ⟨fun r => Complex.I * ((2 * √(1 / 4 + 2 * r ^ 2 / 3)
      + r * (2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3))) : ℝ) : ℂ) * ((Real.sin (r ^ 2) / r : ℝ) : ℂ),
    fun r => 2 * Complex.I * ((Real.cos (r ^ 2) : ℝ) : ℂ),
    fun r => -2 * Complex.I * ((Real.cos (r ^ 2) : ℝ) : ℂ),
    ⟨hR, hlt, ?_, ?_, fun r _ => (dp r).differentiableAt.differentiableWithinAt, Complex.I_ne_zero,
      one_ne_zero, fun r hr => ?_, fun r hr => ?_, fun r _ => ?_, fun r hr => ?_, ?_, ?_, ?_⟩,
    fun r hr => ?_⟩
  · exact (ContDiff.sqrt (by fun_prop) fun r => by positivity).contDiffOn
  · intro r hr
    exact ((hasDerivAt_pow 2 r).sin.fun_div (hasDerivAt_id' r)
      (hr0 r hr)).ofReal_comp.differentiableAt.differentiableWithinAt
  · have h1 : 2 * √(1 / 4 + 2 * r ^ 2 / 3) * (2 * √(1 / 4 + 2 * r ^ 2 / 3)
        + r * (2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3)))) = 4 * r ^ 2 + 1 := by
      have h2 := (hΩ0 r).ne'
      have h3 := hΩ2 r
      generalize √(1 / 4 + 2 * r ^ 2 / 3) = S at h2 h3 ⊢
      field_simp
      linear_combination 12 * h3
    have h2 := congrArg (Complex.ofReal) h1
    rw [(dp r).hasDerivWithinAt.derivWithin (hUD r hr)]
    rw [Complex.ofReal_mul] at h2
    have h3 : ((Real.sin (r ^ 2) / r : ℝ) : ℂ) * r = (Real.sin (r ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (hr0 r hr)]
    generalize ((Real.sin (r ^ 2) / r : ℝ) : ℂ) = U at h3 ⊢
    generalize ((2 * √(1 / 4 + 2 * r ^ 2 / 3)
        + r * (2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3))) : ℝ) : ℂ) = A at h2 ⊢
    push_cast at h2 h3 ⊢
    linear_combination (-Complex.I * U) * h2 - 4 * Complex.I * r * h3
  · rw [dΩ r hr]
    linear_combination ((2 * √(1 / 4 + 2 * r ^ 2 / 3)
        + r * (2 * r / (3 * √(1 / 4 + 2 * r ^ 2 / 3))) : ℝ) : ℂ)
      * ((Real.sin (r ^ 2) / r : ℝ) : ℂ) * Complex.I_sq
  · push_cast
    ring
  · have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr0 r hr)
    rw [(dru r hr).derivWithin (hUD r hr)]
    push_cast
    field_simp
    linear_combination 2 * Complex.cos ((r : ℂ) ^ 2) * Complex.I_sq
  · simp [Real.sq_sqrt Real.pi_pos.le]
  · have h1 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp only [Real.sq_sqrt h1, Real.sin_two_pi, zero_div, Complex.ofReal_zero]
  · refine ⟨√Real.pi, left_mem_Icc.2 hlt.le, Or.inr (Or.inr (Or.inl ?_))⟩
    simp [Real.sq_sqrt Real.pi_pos.le]
  · have h1 : 0 < r := hR.trans_le hr.1
    rw [rayleighDiscriminant_eq_two_mul hR hlt
      (fun x _ => (hasDerivAt_sqrt x).differentiableAt.differentiableWithinAt) hr, dΩ r hr]
    positivity

/-! ### C. The case of zero wavenumber -/

/-- For all real `R₁`, `R₂`, every function `Ω` and every complex `s`, there are amplitudes `u`,
`v`, `w`, `p` such that `p` is the constant `1`, `u` vanishes at `R₁` and `R₂`, the four amplitude
identities with `k = 0` hold at every real `r`, and `u` is not an `AxisymmetricSwirlMode` with
`k = 0`. The statement does not say that the velocity amplitudes are zero; the proof chooses
`u = v = w = 0`, which is a spatially constant pressure shift.

The identities use Lean's total functions: `derivWithin` is zero where the derivative does not
exist, and division by zero gives zero. They are the amplitude equations in their classical sense
only where the derivatives exist and `r ≠ 0`, as on `[R₁, R₂]` when `0 < R₁ < R₂` and `Ω` is
continuously differentiable there. -/
example (R₁ R₂ : ℝ) (Ω : ℝ → ℝ) (s : ℂ) :
    ∃ u v w p : ℝ → ℂ, p = (fun _ => 1) ∧ u R₁ = 0 ∧ u R₂ = 0 ∧
      (∀ r, s * u r - 2 * (Ω r : ℂ) * v r = -derivWithin p (Icc R₁ R₂) r) ∧
      (∀ r, s * v r + ((2 * Ω r + r * derivWithin Ω (Icc R₁ R₂) r : ℝ) : ℂ) * u r = 0) ∧
      (∀ r, s * w r = -(Complex.I * ((0 : ℝ) : ℂ) * p r)) ∧
      (∀ r, derivWithin (fun x : ℝ => (x : ℂ) * u x) (Icc R₁ R₂) r / (r : ℂ)
        + Complex.I * ((0 : ℝ) : ℂ) * w r = 0) ∧
      ¬ AxisymmetricSwirlMode R₁ R₂ 0 Ω s u :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, rfl, rfl, rfl, by simp, by simp, by simp,
    by simp, fun h => h.wavenumber_ne_zero rfl⟩

#print axioms AxisymmetricEulerMode.axisymmetricSwirlMode
#print axioms axisymmetricSwirlMode_iff_exists_axisymmetricEulerMode
#print axioms AxisymmetricEulerMode.sq_im_eq_zero_and_sq_re_nonpos
#print axioms AxisymmetricEulerMode.re_eq_zero

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.AxisymmetricEulerModes
