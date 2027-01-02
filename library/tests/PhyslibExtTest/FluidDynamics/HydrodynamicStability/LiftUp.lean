/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.LiftUp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tests for the lift-up mechanism

## i. Overview

The inviscid theorem and the two viscous energy estimates are applied as stated. Two explicit
disturbances of the flow `U y = y` show that the hypotheses can hold together with `U' * v 0` not
identically zero.

Without viscosity, on `[0, 1]` with `β = 1`, the disturbance has `v = sin (π * y)` and
`u = -t * sin (π * y)`. With viscosity, on `[-1, 1]` with `β = 1` and `Re = 1`, the disturbance is
`exp (-(1 + μ ^ 2) * t)` times functions of `y`, where `μ` is a positive solution of
`μ * sin μ * cosh 1 + cos μ * sinh 1 = 0`. This viscous example shows that a solution with nonzero
forcing `-U' * v` exists at `Re = 1`. It is not an example of transient growth: all its amplitudes
carry the decaying factor `exp (-(1 + μ ^ 2) * t)`.

## ii. Key results

- `exists_inviscid`: the inviscid example.
- `exists_viscous`: the viscous example, with nonzero forcing at `Re = 1`.

## iii. Table of contents

- A. Applications of the theorems
- B. An inviscid disturbance
- C. A viscous disturbance
-/

open Set Filter FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.LiftUp

/-! ### A. Applications of the theorems -/

/-- The formulas for an inviscid disturbance defined at all times `t ≥ 0`. -/
example {a b β : ℝ} {U : ℝ → ℝ} {u v w p : ℝ → ℝ → ℂ}
    (h : InviscidStreamwiseIndependentDisturbance (Ici 0) a b β U u v w p) {t y : ℝ} (ht : 0 ≤ t)
    (hy : y ∈ Icc a b) :
    p t y = 0 ∧ v t y = v 0 y ∧ w t y = w 0 y ∧
      u t y = u 0 y - t * ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v 0 y :=
  h.lift_up ht hy

/-- The energy estimates for viscous disturbances with a given initial velocity: the energy is at
most `1 + S ^ 2 * Re ^ 2 / (2 * β ^ 4)` times its initial value, and at some time in `[0, τ * Re]`
it is at least `c * Re ^ 2` times its initial value. -/
example {a b β S : ℝ} {U : ℝ → ℝ} {u₀ v₀ w₀ : ℝ → ℂ} (hU : ContDiffOn ℝ 3 U (Icc a b))
    (hS : ∀ y ∈ Icc a b, |derivWithin U (Icc a b) y| ≤ S)
    (hne : ∃ y ∈ Icc a b, ((derivWithin U (Icc a b) y : ℝ) : ℂ) * v₀ y ≠ 0) :
    ∃ c > 0, ∃ τ > 0, ∀ (Re : ℝ) (u v w p : ℝ → ℝ → ℂ),
      ViscousStreamwiseIndependentDisturbance a b β Re U u v w p →
      (∀ y ∈ Icc a b, u 0 y = u₀ y ∧ v 0 y = v₀ y ∧ w 0 y = w₀ y) →
      (∀ t, 0 ≤ t → disturbanceEnergy a b u v w t
        ≤ (1 + S ^ 2 * Re ^ 2 / (2 * β ^ 4)) * disturbanceEnergy a b u v w 0) ∧
      ∃ t ∈ Icc 0 (τ * Re),
        c * Re ^ 2 * disturbanceEnergy a b u v w 0 ≤ disturbanceEnergy a b u v w t := by
  obtain ⟨c, hc, τ, hτ, H⟩ :=
    ViscousStreamwiseIndependentDisturbance.exists_transient_growth (β := β) (u₀ := u₀) (w₀ := w₀)
      hU hne
  exact ⟨c, hc, τ, hτ, fun Re u v w p h h0 =>
    ⟨fun t ht => h.energy_le (hU.of_le (by norm_num)) hS ht, H Re u v w p h h0⟩⟩

/-! ### B. An inviscid disturbance -/

/-- Let `r` have the derivative `r₁`. On `[a, b]`, with `a < b`, the function `c * r`, with a
complex constant `c`, has the derivative `c * r₁` within `[a, b]`. -/
private lemma derivWithin_const_mul_ofReal {a b : ℝ} (hab : a < b) {r r₁ : ℝ → ℝ}
    (h₁ : ∀ y, HasDerivAt r (r₁ y) y) (c : ℂ) {y : ℝ} (hy : y ∈ Icc a b) :
    derivWithin (fun y => c * (r y : ℂ)) (Icc a b) y = c * (r₁ y : ℂ) :=
  ((h₁ y).ofReal_comp.const_mul c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab y hy)

/-- The profile `U y = y` has derivative `1` within `[a, b]`, for `a < b`. -/
private lemma derivWithin_linear {a b : ℝ} (hab : a < b) {y : ℝ} (hy : y ∈ Icc a b) :
    derivWithin (fun y : ℝ => y) (Icc a b) y = 1 :=
  (hasDerivAt_id' y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab y hy)

/-- An inviscid disturbance of the flow `U y = y` on `[0, 1]` with `β = 1`, at all real times, for
which `U' * v 0` is not identically zero. -/
private lemma exists_inviscid : ∃ u v w p : ℝ → ℝ → ℂ,
    InviscidStreamwiseIndependentDisturbance univ 0 1 1 (fun y => y) u v w p ∧
      ∃ y ∈ Icc (0 : ℝ) 1,
        ((derivWithin (fun y : ℝ => y) (Icc 0 1) y : ℝ) : ℂ) * v 0 y ≠ 0 := by
  have hs : ∀ y : ℝ, HasDerivAt (fun y => Real.sin (Real.pi * y))
      (Real.pi * Real.cos (Real.pi * y)) y := fun y => by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul Real.pi).sin
  refine ⟨fun t y => -(t : ℂ) * (Real.sin (Real.pi * y) : ℂ),
    fun _ y => 1 * (Real.sin (Real.pi * y) : ℂ),
    fun _ y => Complex.I * ((Real.pi * Real.cos (Real.pi * y) : ℝ) : ℂ), fun _ _ => 0, ?_, ?_⟩
  · refine
      { lt := one_pos
        β_ne_zero := one_ne_zero
        ordConnected := ordConnected_univ
        nontrivial := nontrivial_univ
        zero_mem := mem_univ _
        differentiableOn_U := differentiableOn_id
        differentiableOn_v := fun t _ y _ =>
          ((hs y).ofReal_comp.const_mul 1).differentiableAt.differentiableWithinAt
        continuousOn_w := fun t _ => by fun_prop
        differentiableOn_p := fun t _ => differentiableOn_const _
        continuousOn_p := continuousOn_const
        continuousOn_deriv_p := by simpa using continuousOn_const
        momentum_x := fun t _ y hy => ?_
        momentum_y := fun t _ y _ => by simpa using hasDerivAt_const t _
        momentum_z := fun t _ y _ => by simpa using hasDerivAt_const t _
        continuity := fun t _ y hy => ?_
        v_left := fun _ _ => by simp
        v_right := fun _ _ => by simp }
    · rw [derivWithin_linear one_pos hy]
      simpa using ((hasDerivWithinAt_id t univ).ofReal_comp.fun_neg.mul_const
        (Real.sin (Real.pi * y) : ℂ))
    · rw [derivWithin_const_mul_ofReal one_pos hs 1 hy]
      push_cast
      linear_combination (Real.pi * Complex.cos (Real.pi * y)) * Complex.I_mul_I
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    have h1 : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [derivWithin_linear one_pos (by constructor <;> norm_num)]
    simp only [h1]
    simp

/-! ### C. A viscous disturbance -/

/-- Let `r`, `r₁` and `r₂` be a function and its first two derivatives. On `[a, b]`, with `a < b`,
the second derivative of `c * r` within `[a, b]` is `c * r₂`. -/
private lemma iteratedDerivWithin_const_mul_ofReal {a b : ℝ} (hab : a < b) {r r₁ r₂ : ℝ → ℝ}
    (h₁ : ∀ y, HasDerivAt r (r₁ y) y) (h₂ : ∀ y, HasDerivAt r₁ (r₂ y) y) (c : ℂ) {y : ℝ}
    (hy : y ∈ Icc a b) :
    iteratedDerivWithin 2 (fun y => c * (r y : ℂ)) (Icc a b) y = c * (r₂ y : ℂ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun x hx => derivWithin_const_mul_ofReal hab h₁ c hx)
      (derivWithin_const_mul_ofReal hab h₁ c hy), derivWithin_const_mul_ofReal hab h₂ c hy]

/-- A viscous disturbance of the flow `U y = y` on `[-1, 1]` with `β = 1` and `Re = 1`, for which
`U' * v 0` is not identically zero. The statement gives nonzero forcing of `u`, not growth of the
energy. -/
private lemma exists_viscous : ∃ u v w p : ℝ → ℝ → ℂ,
    ViscousStreamwiseIndependentDisturbance (-1) 1 1 1 (fun y => y) u v w p ∧
      ∃ y ∈ Icc (-1 : ℝ) 1,
        ((derivWithin (fun y : ℝ => y) (Icc (-1) 1) y : ℝ) : ℂ) * v 0 y ≠ 0 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  -- the wavenumber `μ`
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧
      μ * Real.sin μ * Real.cosh 1 + Real.cos μ * Real.sinh 1 = 0 := by
    have hc : ContinuousOn
        (fun x : ℝ => x * Real.sin x * Real.cosh 1 + Real.cos x * Real.sinh 1)
        (Icc (Real.pi / 2) Real.pi) := by fun_prop
    have hle : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    obtain ⟨μ, hμ, h0⟩ := intermediate_value_Icc' hle hc (show (0 : ℝ) ∈ _ from
      ⟨by simp,
        by
          simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
          have := Real.cosh_pos 1
          have := Real.pi_pos
          positivity⟩)
    exact ⟨μ, (by linarith [Real.pi_pos, hμ.1] : 0 < μ), h0⟩
  have hc0 : Real.cos μ ≠ 0 := fun h => by
    rw [h, zero_mul, add_zero] at hμ
    have h1 : Real.sin μ = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hμ).resolve_right
      (Real.cosh_pos 1).ne')).resolve_left hμ0.ne'
    simpa [h, h1] using Real.sin_sq_add_cos_sq μ
  have hl : (0 : ℝ) < 1 + μ ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, Real.sin μ * Real.cosh 1 / (2 * μ)
      - Real.cosh 1 * Real.cos μ / (1 + μ ^ 2) + K * Real.cos μ = 0 :=
    ⟨-(Real.sin μ * Real.cosh 1 / (2 * μ) - Real.cosh 1 * Real.cos μ / (1 + μ ^ 2)) / Real.cos μ,
      by field_simp; ring⟩
  -- the amplitudes and their derivatives
  let V : ℝ → ℝ := fun y => Real.cos (μ * y) * Real.cosh 1 - Real.cosh y * Real.cos μ
  let V₁ : ℝ → ℝ := fun y => -(μ * Real.sin (μ * y)) * Real.cosh 1 - Real.sinh y * Real.cos μ
  let V₂ : ℝ → ℝ := fun y => -(μ ^ 2 * Real.cos (μ * y)) * Real.cosh 1 - Real.cosh y * Real.cos μ
  let V₃ : ℝ → ℝ := fun y => μ ^ 3 * Real.sin (μ * y) * Real.cosh 1 - Real.sinh y * Real.cos μ
  let P : ℝ → ℝ := fun y => -((1 + μ ^ 2) * Real.cos μ) * Real.sinh y
  let P₁ : ℝ → ℝ := fun y => -((1 + μ ^ 2) * Real.cos μ) * Real.cosh y
  let q : ℝ → ℝ := fun y => y * Real.sin (μ * y) * (Real.cosh 1 / (2 * μ))
    - Real.cosh y * (Real.cos μ / (1 + μ ^ 2)) + K * Real.cos (μ * y)
  let q₁ : ℝ → ℝ := fun y => (Real.sin (μ * y) + y * (μ * Real.cos (μ * y)))
      * (Real.cosh 1 / (2 * μ))
    - Real.sinh y * (Real.cos μ / (1 + μ ^ 2)) + K * -(μ * Real.sin (μ * y))
  let q₂ : ℝ → ℝ := fun y => (2 * (μ * Real.cos (μ * y)) - y * (μ ^ 2 * Real.sin (μ * y)))
      * (Real.cosh 1 / (2 * μ))
    - Real.cosh y * (Real.cos μ / (1 + μ ^ 2)) + K * -(μ ^ 2 * Real.cos (μ * y))
  have ds : ∀ y : ℝ, HasDerivAt (fun y => Real.sin (μ * y)) (μ * Real.cos (μ * y)) y := fun y => by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul μ).sin
  have dc : ∀ y : ℝ, HasDerivAt (fun y => Real.cos (μ * y)) (-(μ * Real.sin (μ * y))) y :=
    fun y => by simpa [mul_comm] using ((hasDerivAt_id y).const_mul μ).cos
  have dV : ∀ y, HasDerivAt V (V₁ y) y := fun y =>
    ((dc y).mul_const _).fun_sub ((Real.hasDerivAt_cosh y).mul_const _)
  have dV₁ : ∀ y, HasDerivAt V₁ (V₂ y) y := fun y =>
    ((((ds y).const_mul μ).fun_neg.mul_const _).fun_sub
      ((Real.hasDerivAt_sinh y).mul_const _)).congr_deriv (by simp only [V₂]; ring)
  have dV₂ : ∀ y, HasDerivAt V₂ (V₃ y) y := fun y =>
    ((((dc y).const_mul (μ ^ 2)).fun_neg.mul_const _).fun_sub
      ((Real.hasDerivAt_cosh y).mul_const _)).congr_deriv (by simp only [V₃]; ring)
  have dP : ∀ y, HasDerivAt P (P₁ y) y := fun y => (Real.hasDerivAt_sinh y).const_mul _
  have dq : ∀ y, HasDerivAt q (q₁ y) y := fun y =>
    ((((((hasDerivAt_id' y).fun_mul (ds y)).mul_const _).fun_sub
      ((Real.hasDerivAt_cosh y).mul_const _)).fun_add ((dc y).const_mul K))).congr_deriv (by
        simp only [q₁]; ring)
  have dq₁ : ∀ y, HasDerivAt q₁ (q₂ y) y := fun y =>
    (((((ds y).fun_add ((hasDerivAt_id' y).fun_mul ((dc y).const_mul μ))).mul_const _).fun_sub
      ((Real.hasDerivAt_sinh y).mul_const _)).fun_add
        (((ds y).const_mul μ).fun_neg.const_mul K)).congr_deriv (by simp only [q₂]; ring)
  -- the time factor
  let e : ℝ → ℝ := fun t => Real.exp (-(1 + μ ^ 2) * t)
  have de : ∀ t, HasDerivAt e (-(1 + μ ^ 2) * e t) t := fun t =>
    ((hasDerivAt_id' t).const_mul (-(1 + μ ^ 2))).exp.congr_deriv (by ring)
  have dt : ∀ (c z : ℂ) (t : ℝ), HasDerivWithinAt (fun s => c * (e s : ℂ) * z)
      (c * ((-(1 + μ ^ 2) * e t : ℝ) : ℂ) * z) (Ici 0) t := fun c z t =>
    (((de t).ofReal_comp.const_mul c).mul_const z).hasDerivWithinAt
  -- identities between the amplitudes
  have iq : ∀ y, q₂ y = V y - μ ^ 2 * q y := fun y => by
    simp only [q, q₂, V]
    field_simp
    ring
  have iV : ∀ y, V₂ y = P₁ y - μ ^ 2 * V y := fun y => by
    simp only [V, V₂, P₁]
    ring
  have iW : ∀ y, V₃ y = P y - μ ^ 2 * V₁ y := fun y => by
    simp only [V₁, V₃, P]
    ring
  have cd : ∀ {f : ℝ → ℝ} (c : ℂ), ContDiff ℝ 2 f →
      ContDiffOn ℝ 2 (fun y => c * (f y : ℂ)) (Icc (-1) 1) := fun c hf =>
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)).contDiffOn
  have hmem : ∀ x : ℝ × ℝ, x ∈ Ici (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1 → x.2 ∈ Icc (-1 : ℝ) 1 :=
    fun x hx => hx.2
  refine ⟨fun t y => 1 * (e t : ℂ) * (q y : ℂ), fun t y => 1 * (e t : ℂ) * (V y : ℂ),
    fun t y => Complex.I * (e t : ℂ) * (V₁ y : ℂ), fun t y => 1 * (e t : ℂ) * (P y : ℂ), ?_, ?_⟩
  · refine
      { lt := hab
        β_ne_zero := one_ne_zero
        re_pos := one_pos
        differentiableOn_U := differentiableOn_id
        contDiffOn_u := fun t _ => cd _ (by fun_prop)
        contDiffOn_v := fun t _ => cd _ (by fun_prop)
        contDiffOn_w := fun t _ => cd _ (by fun_prop)
        differentiableOn_p := fun t _ => (cd _ (by fun_prop)).differentiableOn two_ne_zero
        continuousOn_u := by fun_prop
        continuousOn_v := by fun_prop
        continuousOn_w := by fun_prop
        continuousOn_p := by fun_prop
        continuousOn_deriv2_u := ContinuousOn.congr
          (f := fun x : ℝ × ℝ => 1 * (e x.1 : ℂ) * (q₂ x.2 : ℂ)) (by fun_prop)
          fun x hx => iteratedDerivWithin_const_mul_ofReal hab dq dq₁ _ (hmem x hx)
        continuousOn_deriv2_v := ContinuousOn.congr
          (f := fun x : ℝ × ℝ => 1 * (e x.1 : ℂ) * (V₂ x.2 : ℂ)) (by fun_prop)
          fun x hx => iteratedDerivWithin_const_mul_ofReal hab dV dV₁ _ (hmem x hx)
        continuousOn_deriv2_w := ContinuousOn.congr
          (f := fun x : ℝ × ℝ => Complex.I * (e x.1 : ℂ) * (V₃ x.2 : ℂ)) (by fun_prop)
          fun x hx => iteratedDerivWithin_const_mul_ofReal hab dV₁ dV₂ _ (hmem x hx)
        continuousOn_deriv_p := ContinuousOn.congr
          (f := fun x : ℝ × ℝ => 1 * (e x.1 : ℂ) * (P₁ x.2 : ℂ)) (by fun_prop)
          fun x hx => derivWithin_const_mul_ofReal hab dP _ (hmem x hx)
        momentum_x := fun t _ y hy => (dt 1 (q y) t).congr_deriv ?_
        momentum_y := fun t _ y hy => (dt 1 (V y) t).congr_deriv ?_
        momentum_z := fun t _ y hy => (dt Complex.I (V₁ y) t).congr_deriv ?_
        continuity := fun t _ y hy => ?_
        u_left := fun t _ => ?_
        u_right := fun t _ => ?_
        v_left := fun t _ => ?_
        v_right := fun t _ => ?_
        w_left := fun t _ => ?_
        w_right := fun t _ => ?_ }
    · rw [derivWithin_linear hab hy, iteratedDerivWithin_const_mul_ofReal hab dq dq₁ _ hy, iq]
      push_cast
      ring
    · rw [derivWithin_const_mul_ofReal hab dP _ hy,
        iteratedDerivWithin_const_mul_ofReal hab dV dV₁ _ hy, iV]
      push_cast
      ring
    · rw [iteratedDerivWithin_const_mul_ofReal hab dV₁ dV₂ _ hy, iW]
      push_cast
      ring
    · rw [derivWithin_const_mul_ofReal hab dV _ hy]
      push_cast
      linear_combination ((e t : ℂ) * (V₁ y : ℂ)) * Complex.I_mul_I
    · have h1 : q (-1) = 0 := by
        simp only [q, mul_neg, mul_one, Real.sin_neg, Real.cos_neg, Real.cosh_neg]
        linear_combination hK
      simp [h1]
    · have h1 : q 1 = 0 := by
        simp only [q, mul_one]
        linear_combination hK
      simp [h1]
    · have h1 : V (-1) = 0 := by
        simp only [V, mul_neg, mul_one, Real.cos_neg, Real.cosh_neg]
        ring
      simp [h1]
    · have h1 : V 1 = 0 := by
        simp only [V, mul_one]
        ring
      simp [h1]
    · have h1 : V₁ (-1) = 0 := by
        simp only [V₁, mul_neg, mul_one, Real.sin_neg, Real.sinh_neg]
        linear_combination hμ
      simp [h1]
    · have h1 : V₁ 1 = 0 := by
        simp only [V₁, mul_one]
        linear_combination -hμ
      simp [h1]
  · refine ⟨0, by constructor <;> norm_num, ?_⟩
    have h1 : V 0 ≠ 0 := by
      have h2 := Real.one_lt_cosh.2 (one_ne_zero (α := ℝ))
      have h3 := Real.cos_le_one μ
      simp only [V, mul_zero, Real.cos_zero, Real.cosh_zero, one_mul]
      linarith
    rw [derivWithin_linear hab (by constructor <;> norm_num)]
    simp [e, h1]

#print axioms InviscidStreamwiseIndependentDisturbance.lift_up
#print axioms InviscidStreamwiseIndependentDisturbance.tendsto_norm_u_atTop
#print axioms InviscidStreamwiseIndependentDisturbance.eq_zero_of_exponential
#print axioms ViscousStreamwiseIndependentDisturbance.energy_le
#print axioms ViscousStreamwiseIndependentDisturbance.exists_transient_growth

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.LiftUp
