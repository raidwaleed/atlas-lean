/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import PhyslibExt.EarthScience.DampedOscillator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absorbed power and half-power width of a driven damped oscillator -/

namespace WantedExt.Physics

private lemma real_part_xhat_exp (m ω₀ γ F₀ ω t : ℝ)
    (hm : 0 < m) (hγ : 0 < γ) (hω : 0 < ω) :
    let D := (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2
    let A := F₀ * (ω₀ ^ 2 - ω ^ 2) / (m * D)
    let B := F₀ * (γ * ω) / (m * D)
    let xhat : ℂ :=
      (F₀ : ℂ) / ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 +
        Complex.I * (γ : ℂ) * (ω : ℂ)))
    (xhat * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re =
      A * Real.cos (ω * t) + B * Real.sin (ω * t) := by
  intro D A B xhat
  have hD : 0 < D := by positivity
  have hdenom_re :
      ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ))).re =
        m * (ω₀ ^ 2 - ω ^ 2) := by
    simp [Complex.mul_re, Complex.add_re, Complex.sub_re, sq]
  have hdenom_im :
      ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ))).im =
        m * (γ * ω) := by
    simp [Complex.mul_im, Complex.add_im, Complex.sub_im, sq]
  have hnormSq :
      Complex.normSq
        ((m : ℂ) * ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 + Complex.I * (γ : ℂ) * (ω : ℂ))) =
        m ^ 2 * D := by
    rw [Complex.normSq_apply, hdenom_re, hdenom_im]
    dsimp [D]
    ring
  have hxhat_re : xhat.re = A := by
    dsimp [xhat]
    rw [Complex.div_re, hdenom_re, hdenom_im, hnormSq]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    dsimp [A]
    field_simp [ne_of_gt hm, ne_of_gt hD]
    ring
  have hxhat_im : xhat.im = -B := by
    dsimp [xhat]
    rw [Complex.div_im, hdenom_re, hdenom_im, hnormSq]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    dsimp [B]
    field_simp [ne_of_gt hm, ne_of_gt hD]
    ring
  have hexp : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      Complex.cos ((ω * t : ℝ) : ℂ) + Complex.sin ((ω * t : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  rw [Complex.mul_re, hxhat_re, hxhat_im, hexp]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma hasDerivAt_harmonic (A B ω t : ℝ) :
    HasDerivAt (fun s => A * Real.cos (ω * s) + B * Real.sin (ω * s))
      (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s => A * Real.cos (ω * s)) (A * (-Real.sin (ω * t) * ω)) t :=
    (hlin.cos).const_mul A
  have h2 : HasDerivAt (fun s => B * Real.sin (ω * s)) (B * (Real.cos (ω * t) * ω)) t :=
    (hlin.sin).const_mul B
  convert h1.add h2 using 1
  ring

private lemma intervalIntegral_cos_sq_period (ω a : ℝ) (hω : 0 < ω) :
    (∫ t in a..(a + 2 * Real.pi / ω), (Real.cos (ω * t)) ^ 2) = Real.pi / ω := by
  let F : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * ω * t) / (4 * ω)
  have hF : ∀ t ∈ Set.uIcc a (a + 2 * Real.pi / ω),
      HasDerivAt F ((Real.cos (ω * t)) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s => 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have h3 : HasDerivAt (fun s => Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t :=
      (h2.sin).div_const (4 * ω)
    convert h1.add h3 using 1
    have hcos2 : Real.cos (2 * ω * t) = 2 * (Real.cos (ω * t)) ^ 2 - 1 := by
      rw [mul_assoc, Real.cos_two_mul]
    rw [hcos2]
    field_simp [ne_of_gt hω]
    ring
  have hcont : Continuous (fun t => (Real.cos (ω * t)) ^ 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hsin : Real.sin (2 * ω * (a + 2 * Real.pi / ω)) = Real.sin (2 * ω * a) := by
    have harg : 2 * ω * (a + 2 * Real.pi / ω) = 2 * ω * a + 2 * (2 * Real.pi) := by
      field_simp [ne_of_gt hω]
    rw [harg, show 2 * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) by norm_num,
      Real.sin_add_nat_mul_two_pi]
  rw [hsin]
  ring

private lemma intervalIntegral_sin_sq_period (ω a : ℝ) (hω : 0 < ω) :
    (∫ t in a..(a + 2 * Real.pi / ω), (Real.sin (ω * t)) ^ 2) = Real.pi / ω := by
  let F : ℝ → ℝ := fun t => t / 2 - Real.sin (2 * ω * t) / (4 * ω)
  have hF : ∀ t ∈ Set.uIcc a (a + 2 * Real.pi / ω),
      HasDerivAt F ((Real.sin (ω * t)) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s => 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have h3 : HasDerivAt (fun s => Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t :=
      (h2.sin).div_const (4 * ω)
    convert h1.sub h3 using 1
    have hcos2 : Real.cos (2 * ω * t) = 1 - 2 * (Real.sin (ω * t)) ^ 2 := by
      rw [mul_assoc, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [hcos2]
    field_simp [ne_of_gt hω]
    ring
  have hcont : Continuous (fun t => (Real.sin (ω * t)) ^ 2) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hsin : Real.sin (2 * ω * (a + 2 * Real.pi / ω)) = Real.sin (2 * ω * a) := by
    have harg : 2 * ω * (a + 2 * Real.pi / ω) = 2 * ω * a + 2 * (2 * Real.pi) := by
      field_simp [ne_of_gt hω]
    rw [harg, show 2 * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) by norm_num,
      Real.sin_add_nat_mul_two_pi]
  rw [hsin]
  ring

private lemma intervalIntegral_sin_mul_cos_period (ω a : ℝ) (hω : 0 < ω) :
    (∫ t in a..(a + 2 * Real.pi / ω), Real.sin (ω * t) * Real.cos (ω * t)) = 0 := by
  let F : ℝ → ℝ := fun t => (Real.sin (ω * t)) ^ 2 / (2 * ω)
  have hF : ∀ t ∈ Set.uIcc a (a + 2 * Real.pi / ω),
      HasDerivAt F (Real.sin (ω * t) * Real.cos (ω * t)) t := fun t _ => by
    have hlin : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsq : HasDerivAt (fun s => (Real.sin (ω * s)) ^ 2)
        (2 * (Real.sin (ω * t)) ^ 1 * (Real.cos (ω * t) * ω)) t :=
      (hlin.sin).pow 2
    convert hsq.div_const (2 * ω) using 1
    field_simp [ne_of_gt hω]
  have hcont : Continuous (fun t => Real.sin (ω * t) * Real.cos (ω * t)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hsin : Real.sin (ω * (a + 2 * Real.pi / ω)) = Real.sin (ω * a) := by
    have harg : ω * (a + 2 * Real.pi / ω) = ω * a + 2 * Real.pi := by
      field_simp [ne_of_gt hω]
    rw [harg, Real.sin_add_two_pi]
  rw [hsin, sub_self]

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
    (ωPlus - ωMinus) / ω₀ = 1 / Q := by
  intro xhat x P ωMinus ωPlus Q
  have hF0sq : 0 < F₀ ^ 2 := sq_pos_of_ne_zero hF₀
  have hPω₀ : P ω₀ = F₀ ^ 2 / (2 * m * γ) := by
    dsimp [P]
    field_simp [ne_of_gt hm, ne_of_gt hγ, ne_of_gt hω₀]
    ring
  have hrad_pos : 0 < γ ^ 2 + 4 * ω₀ ^ 2 := by positivity
  have hsqrt_sq : (Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2)) ^ 2 = γ ^ 2 + 4 * ω₀ ^ 2 :=
    Real.sq_sqrt (le_of_lt hrad_pos)
  have hγ_lt_sqrt : γ < Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) := by
    have h1 : γ ^ 2 < γ ^ 2 + 4 * ω₀ ^ 2 := by nlinarith
    calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq (le_of_lt hγ)).symm
      _ < Real.sqrt (γ ^ 2 + 4 * ω₀ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg γ) h1
  have hωMinus_pos : 0 < ωMinus := by dsimp [ωMinus]; linarith
  have hωMinus_lt_ωPlus : ωMinus < ωPlus := by dsimp [ωMinus, ωPlus]; linarith
  have hωPlus_pos : 0 < ωPlus := lt_trans hωMinus_pos hωMinus_lt_ωPlus
  have hdiff_ω : ωPlus - ωMinus = γ := by dsimp [ωMinus, ωPlus]; ring
  have hprod_ω : ωPlus * ωMinus = ω₀ ^ 2 := by
    dsimp [ωMinus, ωPlus]
    nlinarith [hsqrt_sq]
  refine ⟨?_, hPω₀, ?_, hωMinus_pos, hωMinus_lt_ωPlus, ?_, hdiff_ω, hprod_ω, ?_⟩
  · intro ω hω
    let D := (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2
    let A := F₀ * (ω₀ ^ 2 - ω ^ 2) / (m * D)
    let B := F₀ * (γ * ω) / (m * D)
    have hD : 0 < D := by positivity
    have hx_eq : x ω = fun t => A * Real.cos (ω * t) + B * Real.sin (ω * t) := by
      funext t
      exact real_part_xhat_exp m ω₀ γ F₀ ω t hm hγ hω
    have hdx_eq : deriv (x ω) = fun t =>
        -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t) := by
      funext t
      rw [hx_eq]
      exact (hasDerivAt_harmonic A B ω t).deriv
    have hddx_eq : deriv (deriv (x ω)) = fun t =>
        -A * ω ^ 2 * Real.cos (ω * t) - B * ω ^ 2 * Real.sin (ω * t) := by
      funext t
      rw [hdx_eq]
      have h := hasDerivAt_harmonic (B * ω) (-A * ω) ω t
      have heq : (fun s => -A * ω * Real.sin (ω * s) + B * ω * Real.cos (ω * s)) =
          fun s => (B * ω) * Real.cos (ω * s) + (-A * ω) * Real.sin (ω * s) := by
        funext s; ring
      rw [heq, h.deriv]
      ring
    constructor
    · intro t
      rw [hddx_eq, hdx_eq, hx_eq]
      dsimp [A, B, D]
      field_simp [ne_of_gt hm, ne_of_gt hD]
      ring
    · intro a
      have hT : 0 < 2 * Real.pi / ω := by positivity
      have hIcos := intervalIntegral_cos_sq_period ω a hω
      have hIsin := intervalIntegral_sin_sq_period ω a hω
      have hIsc := intervalIntegral_sin_mul_cos_period ω a hω
      have hCcos : IntervalIntegrable (fun t => (Real.cos (ω * t)) ^ 2)
          MeasureTheory.volume a (a + 2 * Real.pi / ω) :=
        ((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
      have hCsin : IntervalIntegrable (fun t => (Real.sin (ω * t)) ^ 2)
          MeasureTheory.volume a (a + 2 * Real.pi / ω) :=
        ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
      have hCsc : IntervalIntegrable (fun t => Real.sin (ω * t) * Real.cos (ω * t))
          MeasureTheory.volume a (a + 2 * Real.pi / ω) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hInput :
          (⨍ t in a..(a + 2 * Real.pi / ω), F₀ * Real.cos (ω * t) * deriv (x ω) t) = P ω := by
        rw [interval_average_eq_div, add_sub_cancel_left]
        have hfun : (fun t => F₀ * Real.cos (ω * t) * deriv (x ω) t) =
            fun t => (-(F₀ * A * ω)) * (Real.sin (ω * t) * Real.cos (ω * t)) +
              (F₀ * B * ω) * (Real.cos (ω * t)) ^ 2 := by
          funext t
          rw [hdx_eq]
          ring
        rw [hfun, intervalIntegral.integral_add (hCsc.const_mul _) (hCcos.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hIsc, hIcos]
        dsimp [B, P, D]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [ne_of_gt hm, ne_of_gt hD, ne_of_gt hω, hpi]
        ring
      have hDiss :
          m * γ * (⨍ t in a..(a + 2 * Real.pi / ω), (deriv (x ω) t) ^ 2) = P ω := by
        rw [interval_average_eq_div, add_sub_cancel_left]
        have hfun : (fun t => (deriv (x ω) t) ^ 2) =
            fun t => (A ^ 2 * ω ^ 2) * (Real.sin (ω * t)) ^ 2 +
              ((B ^ 2 * ω ^ 2) * (Real.cos (ω * t)) ^ 2 +
                (-2 * A * B * ω ^ 2) * (Real.sin (ω * t) * Real.cos (ω * t))) := by
          funext t
          rw [hdx_eq]
          ring
        rw [hfun, intervalIntegral.integral_add (hCsin.const_mul _)
            ((hCcos.const_mul _).add (hCsc.const_mul _)),
          intervalIntegral.integral_add (hCcos.const_mul _) (hCsc.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hIsin, hIcos, hIsc]
        dsimp [A, B, P, D]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [ne_of_gt hm, ne_of_gt hD, ne_of_gt hω, hpi]
        ring
      exact ⟨hInput.trans hDiss.symm, hDiss⟩
  · intro ω hω
    have hD : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 := by positivity
    have hsub : P ω₀ - P ω =
        F₀ ^ 2 * (ω₀ ^ 2 - ω ^ 2) ^ 2 /
          (2 * m * γ * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) := by
      rw [hPω₀]
      dsimp [P]
      field_simp [ne_of_gt hm, ne_of_gt hγ, ne_of_gt hD]
      ring
    constructor
    · have hnn : 0 ≤ P ω₀ - P ω := by rw [hsub]; positivity
      linarith
    · constructor
      · intro heq
        have h0 : P ω₀ - P ω = 0 := by linarith
        rw [hsub, div_eq_zero_iff] at h0
        have hden : 2 * m * γ * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) ≠ 0 := by positivity
        have hnum := h0.resolve_right hden
        have hsq0 : (ω₀ ^ 2 - ω ^ 2) ^ 2 = 0 :=
          (mul_eq_zero.mp hnum).resolve_left (ne_of_gt hF0sq)
        have hsq : ω ^ 2 = ω₀ ^ 2 := by nlinarith [sq_eq_zero_iff.mp hsq0]
        nlinarith
      · rintro rfl; rfl
  · intro ω hω
    have hD : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 := by positivity
    rw [hPω₀]
    dsimp [P]
    have hiff1 :
        F₀ ^ 2 / (2 * m) * (γ * ω ^ 2) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) =
          F₀ ^ 2 / (2 * m * γ) / 2 ↔
          (ω ^ 2 - γ * ω - ω₀ ^ 2) * (ω ^ 2 + γ * ω - ω₀ ^ 2) = 0 := by
      have hden1 : 2 * m ≠ 0 := by positivity
      have hden2 : 2 * m * γ ≠ 0 := by positivity
      have hden3 : (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 ≠ 0 := ne_of_gt hD
      constructor
      · intro h
        have hcross : 2 * (γ ^ 2 * ω ^ 2) = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 := by
          field_simp [hden1, hden2, hden3] at h
          nlinarith
        nlinarith
      · intro h
        have hcross : 2 * (γ ^ 2 * ω ^ 2) = (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 := by
          nlinarith
        field_simp [hden1, hden2, hden3]
        nlinarith
    rw [hiff1]
    have hfac1 : ω ^ 2 - γ * ω - ω₀ ^ 2 = (ω - ωPlus) * (ω + ωMinus) := by
      nlinarith [hdiff_ω, hprod_ω]
    have hfac2 : ω ^ 2 + γ * ω - ω₀ ^ 2 = (ω - ωMinus) * (ω + ωPlus) := by
      nlinarith [hdiff_ω, hprod_ω]
    rw [hfac1, hfac2, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    have hne1 : ω + ωMinus ≠ 0 := by linarith
    have hne2 : ω + ωPlus ≠ 0 := by linarith
    simp only [hne1, hne2, or_false, sub_eq_zero]
    tauto
  · rw [hdiff_ω]
    dsimp [Q]
    field_simp [ne_of_gt hω₀, ne_of_gt hγ]

end WantedExt.Physics
