/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.DampedOscillator

/-!
# Absorbed power and half-power width of a driven damped oscillator

For `m x'' + mγx' + mω₀²x = F₀ cos(ωt)` with `m`, `ω₀`, `γ` positive and `F₀`
nonzero, the complex response `xhat ω = F₀ / (m * (ω₀² - ω² + iγω))` gives the
harmonic steady state `x(t) = Re(xhat e^{iωt})` at every positive driving
frequency. Its mean input power over a full period equals its mean dissipated
power and equals `P(ω) = F₀²/(2m) * γω²/((ω₀²-ω²)²+γ²ω²)`. The power has a unique
maximum on positive frequencies at `ω₀`, of value `F₀²/(2mγ)`; its positive
half-power frequencies are exactly `ωMinus = (√(γ²+4ω₀²)-γ)/2` and
`ωPlus = (√(γ²+4ω₀²)+γ)/2`, of difference `γ`, product `ω₀²` and relative full
width `1/Q` for `Q = ω₀/γ`. Time averages use Mathlib's interval average over
one period `2π/ω`.

## i. Overview

The real and imaginary parts of the complex response give the harmonic
coefficients `A` and `B`; the oscillator equation then follows from
`EarthScience.damped_oscillator_ode` with normalized forcing `F₀/m` and damping
parameter `γ/2`. Both power averages reduce to the period integrals of `cos²`,
`sin²` and `sin·cos`, computed from Mathlib's integrals of the same three
functions via a linear change of variable. The maximum, the half-power
frequencies and the width are field and square-root identities for the power
formula.

## ii. Key results

- `PhyslibExt.Physics.dampedOscillator_absorbedPower`: the steady-state
  oscillator equation, the mean-power formula, its unique maximum, the exact
  half-power frequencies, and the width identities.

## iii. Table of contents

- A. Harmonic derivatives
- B. Period integrals
- C. Complex response and oscillator equation
- D. Power formula, maximum, half-power frequencies and width

## iv. References

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Vol. I, New Millennium Edition (Basic Books, 2010), Sections 23-2, 23-4, 24-1
  and 24-2, online edition by the California Institute of Technology:
  https://www.feynmanlectures.caltech.edu/I_23.html and
  https://www.feynmanlectures.caltech.edu/I_24.html. Equations (23.8), (23.11)
  and (24.3)–(24.4) give the forced response and the mean-power formula; the
  exact half-power frequencies here follow by solving that formula.
-/

@[expose] public section

namespace PhyslibExt.Physics

open MeasureTheory intervalIntegral

/-! ## A. Harmonic derivatives -/

private theorem hasDerivAt_harmonic (A B ω t : ℝ) :
    HasDerivAt (fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u))
      (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t :=
  (((hasDerivAt_const_mul ω).cos.const_mul A).add
    ((hasDerivAt_const_mul ω).sin.const_mul B)).congr_deriv (by ring)

private theorem deriv_deriv_harmonic (A B ω t : ℝ) :
    deriv (deriv (fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u))) t
      = -ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t)) := by
  have e1 : deriv (fun u => A * Real.cos (ω * u) + B * Real.sin (ω * u))
      = fun u => (B * ω) * Real.cos (ω * u) + (-A * ω) * Real.sin (ω * u) := by
    funext u
    rw [(hasDerivAt_harmonic A B ω u).deriv]
    ring
  have h2 := (hasDerivAt_harmonic (B * ω) (-A * ω) ω t).deriv
  rw [e1, h2]
  ring

/-! ## B. Period integrals -/

private theorem sin_endpoint {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    Real.sin (ω * (a + T)) = Real.sin (ω * a) := by
  rw [mul_add, hT, Real.sin_add_two_pi]

private theorem cos_endpoint {ω a T : ℝ} (hT : ω * T = 2 * Real.pi) :
    Real.cos (ω * (a + T)) = Real.cos (ω * a) := by
  rw [mul_add, hT, Real.cos_add_two_pi]

private theorem integral_cos_sq_period {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.cos (ω * t) ^ 2 = T / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 2) hω, integral_cos_sq,
    cos_endpoint hT, sin_endpoint hT, sub_self, zero_add, mul_add, add_sub_cancel_left, smul_eq_mul]
  field_simp

private theorem integral_sin_sq_period {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.sin (ω * t) ^ 2 = T / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) hω, integral_sin_sq,
    cos_endpoint hT, sin_endpoint hT, sub_self, zero_add, mul_add, add_sub_cancel_left, smul_eq_mul]
  field_simp

private theorem integral_sin_mul_cos_period {ω a T : ℝ} (hω : ω ≠ 0)
    (hT : ω * T = 2 * Real.pi) :
    ∫ t in a..(a + T), Real.sin (ω * t) * Real.cos (ω * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x * Real.cos x) hω,
    integral_sin_mul_cos₁, sin_endpoint hT, sub_self, zero_div, smul_zero]

/-- For real `ω ≠ 0` and `T` with `ω T = 2π`, and any real `a`, `p`, `q`, `r`, the average of
`p sin²(ωt) + q cos²(ωt) + r sin(ωt) cos(ωt)` over `t` from `a` to `a + T` is `(p + q) / 2`. -/
private theorem average_quadratic_period {ω a T : ℝ} (hω : ω ≠ 0) (hT : ω * T = 2 * Real.pi)
    (p q r : ℝ) :
    ⨍ t in a..(a + T), (p * Real.sin (ω * t) ^ 2 + q * Real.cos (ω * t) ^ 2 +
      r * (Real.sin (ω * t) * Real.cos (ω * t))) = (p + q) / 2 := by
  have hT0 : T ≠ 0 := right_ne_zero_of_mul (hT.trans_ne Real.two_pi_pos.ne')
  rw [interval_average_eq_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq_period hω hT,
    integral_cos_sq_period hω hT, integral_sin_mul_cos_period hω hT, add_sub_cancel_left]
  · field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ## C. Complex response and oscillator equation -/

/-- For real `F₀`, `m`, `ω₀`, `γ`, `ω` with `m ≠ 0` and `D = (ω₀² - ω²)² + (2(γ/2)ω)² ≠ 0`, the
complex response `F₀ / (m * (ω₀² - ω² + iγω))` equals `A - B * i` with
`A = (F₀/m) * (ω₀² - ω²) / D` and `B = (F₀/m) * (2(γ/2)ω) / D`. -/
private lemma xhat_eq {F₀ m ω₀ γ ω : ℝ} (hm : m ≠ 0)
    (hD : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0) :
    (F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ)))
      = (((F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
          ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) : ℝ) : ℂ) -
        (((F₀ / m) * (2 * (γ / 2) * ω) /
          ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hsplit {F m a g z : ℂ} (hm : m ≠ 0) (hz : z ≠ 0) (hz' : a - g * Complex.I ≠ 0) :
      F / (m * z) = F / m * a / (z * (a - g * Complex.I)) -
        F / m * g / (z * (a - g * Complex.I)) * Complex.I := by
    field_simp
  have hprod : ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ)) *
      (((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) - ((2 * (γ / 2) * ω : ℝ) : ℂ) * Complex.I) =
      (((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(γ : ℂ) ^ 2 * (ω : ℂ) ^ 2) * Complex.I_sq
  have hD' := hprod.trans_ne (Complex.ofReal_ne_zero.mpr hD)
  rw [hsplit (Complex.ofReal_ne_zero.mpr hm) (left_ne_zero_of_mul hD')
    (right_ne_zero_of_mul hD'), hprod]
  push_cast
  rfl

private theorem x_eq_harmonic {F₀ m ω₀ γ ω t : ℝ} (hm : m ≠ 0)
    (hD : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0) :
    (((F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
      Complex.I * (γ : ℂ) * (ω : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).re
      = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) *
        Real.cos (ω * t) +
      (F₀ / m) * (2 * (γ / 2) * ω) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) *
        Real.sin (ω * t) := by
  rw [xhat_eq hm hD, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem denom_ne_zero {ω₀ γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2 ≠ 0 := by
  positivity

private theorem ode_holds {F₀ m ω₀ γ ω : ℝ} (x : ℝ → ℝ)
    (hm : 0 < m) (hγ : 0 < γ) (hω : 0 < ω)
    (hx : ∀ t, x t = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.cos (ω * t) +
      (F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.sin (ω * t)) :
    ∀ t, m * deriv (deriv x) t + m * γ * deriv x t + m * ω₀ ^ 2 * x t =
      F₀ * Real.cos (ω * t) := by
  have hD := denom_ne_zero (ω₀ := ω₀) hγ hω
  obtain rfl := funext hx
  intro t
  have hode := EarthScience.damped_oscillator_ode (F := F₀ / m) (γ := γ / 2)
    (ω₀ := ω₀) (ω := ω) _ t hD (hx t) (hasDerivAt_harmonic _ _ _ _).deriv
    (deriv_deriv_harmonic _ _ _ _)
  have hF : m * ((F₀ / m) * Real.cos (ω * t)) = F₀ * Real.cos (ω * t) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']
  linear_combination m * hode + hF

/-! ## D. Power formula, maximum, half-power frequencies and width -/

private theorem average_power_input {F₀ ω a T A B : ℝ} (hω : ω ≠ 0) (hT : ω * T = 2 * Real.pi) :
    ⨍ t in a..(a + T), F₀ * Real.cos (ω * t) *
        deriv (fun t => A * Real.cos (ω * t) + B * Real.sin (ω * t)) t = F₀ * B * ω / 2 := by
  rw [← zero_add (F₀ * B * ω), ← average_quadratic_period (a := a) hω hT _ _ (-F₀ * A * ω)]
  congr 1
  funext t
  rw [(hasDerivAt_harmonic _ _ _ _).deriv]
  ring

private theorem average_power_diss {ω a T A B : ℝ} (hω : ω ≠ 0) (hT : ω * T = 2 * Real.pi) :
    ⨍ t in a..(a + T), (deriv (fun t => A * Real.cos (ω * t) + B * Real.sin (ω * t)) t) ^ 2 =
      (A ^ 2 + B ^ 2) * ω ^ 2 / 2 := by
  rw [add_mul, ← average_quadratic_period (a := a) hω hT _ _ (-2 * A * B * ω ^ 2)]
  congr 1
  funext t
  rw [(hasDerivAt_harmonic _ _ _ _).deriv]
  ring

private theorem partA {m ω₀ γ F₀ ω : ℝ} (x : ℝ → ℝ)
    (hm : 0 < m) (hγ : 0 < γ) (hω : 0 < ω)
    (hx : ∀ t, x t = (F₀ / m) * (ω₀ ^ 2 - ω ^ 2) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.cos (ω * t) +
      (F₀ / m) * (2 * (γ / 2) * ω) /
        ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * (γ / 2) * ω) ^ 2) * Real.sin (ω * t)) :
    (∀ t : ℝ, m * deriv (deriv x) t + m * γ * deriv x t + m * ω₀ ^ 2 * x t =
      F₀ * Real.cos (ω * t)) ∧
    (∀ a : ℝ,
      (⨍ t in a..(a + 2 * Real.pi / ω), F₀ * Real.cos (ω * t) * deriv x t) =
        m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv x t) ^ 2) ∧
      m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv x t) ^ 2) =
        F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) /
          ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) := by
  have hT : ω * (2 * Real.pi / ω) = 2 * Real.pi := mul_div_cancel₀ _ hω.ne'
  refine ⟨ode_holds x hm hγ hω hx, fun a => ?_⟩
  obtain rfl := funext hx
  have hAB := congrArg (· ^ 2) (EarthScience.damped_oscillator_amplitude (F := F₀ / m)
    (γ := γ / 2) (ω₀ := ω₀) (ω := ω) (by positivity))
  simp only [div_pow _ (Real.sqrt _), sq_abs] at hAB
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hAB
  rw [average_power_input hω.ne' hT, average_power_diss hω.ne' hT, hAB]
  constructor <;> field_simp

private theorem partB {F₀ m ω₀ γ : ℝ} (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ) :
    F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) / ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2) =
      F₀ ^ 2 / (2 * m * γ) := by
  rw [sub_self, zero_pow two_ne_zero, zero_add]
  field_simp

private theorem partC {F₀ m ω₀ γ ω : ℝ} (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hF₀ : F₀ ≠ 0) (hω : 0 < ω) :
    F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ≤
        F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) /
          ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2) ∧
      (F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) /
          ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2) ↔ ω = ω₀) := by
  rw [partB hm hω₀ hγ]
  have key : F₀ ^ 2 / (2 * m * γ) -
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        F₀ ^ 2 * (ω₀ ^ 2 - ω ^ 2) ^ 2 /
          (2 * m * γ * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) := by
    field_simp
    ring
  constructor
  · rw [← sub_nonneg, key]
    positivity
  · have hne : 2 * m * γ * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ≠ 0 := by positivity
    rw [eq_comm, ← sub_eq_zero, key, div_eq_zero_iff, or_iff_left hne, mul_eq_zero,
      or_iff_right (pow_ne_zero 2 hF₀), sq_eq_zero_iff, sub_eq_zero, sq_eq_sq₀ hω₀.le hω.le,
      eq_comm]

private theorem partD1 {ω₀ γ : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) :
    0 < (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 :=
  half_pos (sub_pos.2 ((Real.lt_sqrt hγ.le).2 (lt_add_of_pos_right _ (by positivity))))

private theorem partD2 {ω₀ γ : ℝ} (hγ : 0 < γ) :
    (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 <
      (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2 := by
  linarith

private theorem partF {ω₀ γ : ℝ} :
    (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2 -
        (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 = γ := by
  ring

private theorem partG {ω₀ γ : ℝ} :
    ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) *
        ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2) = ω₀ ^ 2 := by
  have hS2 : (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2)) ^ 2 = γ ^ 2 + 4 * ω₀ ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination hS2 / 4

private theorem partH {ω₀ γ : ℝ} :
    (((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) -
        ((Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2)) / ω₀
      = 1 / (ω₀ / γ) := by
  rw [partF, one_div_div]

private theorem partE {F₀ m ω₀ γ ω : ℝ} (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hF₀ : F₀ ≠ 0) (hω : 0 < ω) :
    (F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        (F₀ ^ 2 / (2 * m) * (γ * ω₀ ^ 2) /
          ((ω₀ ^ 2 - ω₀ ^ 2) ^ 2 + γ ^ 2 * ω₀ ^ 2)) / 2 ↔
      ω = (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 ∨
        ω = (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2) := by
  have hr := partD1 hω₀ hγ
  have hr' := hr.trans (partD2 hγ)
  have hF := partF (ω₀ := ω₀) (γ := γ)
  have hG := partG (ω₀ := ω₀) (γ := γ)
  rw [partB hm hω₀ hγ]
  generalize (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2 = r at *
  generalize (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2 = s at *
  have hN : (ω - r) * (ω - s) * ((ω + s) * (ω + r)) = (ω₀ ^ 2 - ω ^ 2) ^ 2 - γ ^ 2 * ω ^ 2 := by
    rw [← hF, ← hG]
    ring
  have key : F₀ ^ 2 / (2 * m * γ) / 2 -
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
        F₀ ^ 2 * ((ω - r) * (ω - s) * ((ω + s) * (ω + r))) /
          (4 * m * γ * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) := by
    rw [hN]
    field_simp
    ring
  have hne : 4 * m * γ * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ≠ 0 := by positivity
  have hne' : (ω + s) * (ω + r) ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, key, div_eq_zero_iff, or_iff_left hne, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hF₀), mul_eq_zero, or_iff_left hne', mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- For positive mass `m`, natural frequency `ω₀`, and damping rate `γ`, and nonzero real
forcing amplitude `F₀`, the complex response
`xhat ω = F₀ / (m * (ω₀² - ω² + iγω))` gives the steady-state solution of
`m x'' + mγ x' + mω₀² x = F₀ cos(ωt)` at every positive driving frequency.
Its mean input power over any full period equals its mean dissipated power and equals
`P ω = F₀² / (2m) * γω² / ((ω₀² - ω²)² + γ²ω²)`.

The power has a unique maximum on positive frequencies at `ω₀`, of value `F₀² / (2mγ)`.
Its positive half-power frequencies are exactly
`ωMinus = (√(γ² + 4ω₀²) - γ) / 2` and `ωPlus = (√(γ² + 4ω₀²) + γ) / 2`.
Their difference is `γ`, their product is `ω₀²`, and their relative full width is `1 / Q`
for `Q = ω₀ / γ`.

The displacement-amplitude prerequisite `EarthScience.damped_oscillator_amplitude` uses
the normalized forcing `F = F₀ / m` and damping parameter `γ / 2` for this convention.
Time averages here use Mathlib's interval average over one period `2π / ω`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 23-2, 23-4, 24-1 and 24-2,
online edition by the California Institute of Technology:
https://www.feynmanlectures.caltech.edu/I_23.html and
https://www.feynmanlectures.caltech.edu/I_24.html. Equations (23.8), (23.11) and (24.3)–(24.4)
give the forced response and the mean-power formula; the exact half-power frequencies here
follow by solving that formula. -/
public theorem dampedOscillator_absorbedPower (m ω₀ γ F₀ : ℝ)
    (hm : 0 < m) (hω₀ : 0 < ω₀) (hγ : 0 < γ) (hF₀ : F₀ ≠ 0) :
    let xhat : ℝ → ℂ := fun ω =>
      (F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
        Complex.I * (γ : ℂ) * (ω : ℂ)))
    let x : ℝ → ℝ → ℝ := fun ω t =>
      (xhat ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re
    let P : ℝ → ℝ := fun ω =>
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)
    let ωMinus := (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) - γ) / 2
    let ωPlus := (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) + γ) / 2
    let Q := ω₀ / γ
    (∀ ω : ℝ, 0 < ω →
      (∀ t : ℝ, m * deriv (deriv (x ω)) t + m * γ * deriv (x ω) t +
        m * ω₀ ^ 2 * x ω t = F₀ * Real.cos (ω * t)) ∧
      (∀ a : ℝ,
        (⨍ t in a..(a + 2 * Real.pi / ω), F₀ * Real.cos (ω * t) * deriv (x ω) t) =
          m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) ∧
        m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) = P ω)) ∧
    P ω₀ = F₀ ^ 2 / (2 * m * γ) ∧
    (∀ ω : ℝ, 0 < ω → P ω ≤ P ω₀ ∧ (P ω = P ω₀ ↔ ω = ω₀)) ∧
    0 < ωMinus ∧ ωMinus < ωPlus ∧
    (∀ ω : ℝ, 0 < ω → (P ω = P ω₀ / 2 ↔ ω = ωMinus ∨ ω = ωPlus)) ∧
    ωPlus - ωMinus = γ ∧
    ωPlus * ωMinus = ω₀ ^ 2 ∧
    (ωPlus - ωMinus) / ω₀ = 1 / Q :=
  ⟨fun _ hω => partA _ hm hγ hω fun _ => x_eq_harmonic hm.ne' (denom_ne_zero hγ hω),
    partB hm hω₀ hγ, fun _ hω => partC hm hω₀ hγ hF₀ hω, partD1 hω₀ hγ, partD2 hγ,
    fun _ hω => partE hm hω₀ hγ hF₀ hω, partF, partG, partH⟩

end PhyslibExt.Physics
