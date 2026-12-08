/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ForcedHarmonicOscillatorVacuumComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.ForcedHarmonicOscillatorVacuumComplete

open MeasureTheory Complex WantedExt.Physics

/-- Positive nonzero test (`ω = 1, t₀ = 0, t₁ = π`, continuous compactly supported force
`γ(t) = sin t` on `[0, π]` and `0` outside): verifies that `γ̂(1) = -i π / 2` has nonzero
modulus `‖γ̂(1)‖² = π² / 4`, giving exact survival probability `‖amplitude‖² = exp(-π² / 8)` and
strictly sub-unit vacuum persistence modulus `‖vacuum‖ = exp(-π² / 16) ≤ 1`. -/
theorem test_forced_harmonic_oscillator_positive
    (φ₀ : SchwartzMap ℝ ℂ) (hNormalized : ‖φ₀.toLp 2 volume‖ = 1)
    (U : ℝ → ℝ → Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 volume)
    (hIdentity : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ), U s s ψ = ψ)
    (hComposition : ∀ r s t : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      U t s (U s r ψ) = U t r ψ)
    (hStrongContinuous : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      Continuous (fun t : ℝ => U t s ψ)) :
    let γ : ℝ → ℝ := fun t => if t ∈ Set.Icc (0 : ℝ) Real.pi then Real.sin t else 0
    let q : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
    let D := SchwartzMap.derivCLM ℂ ℂ
    let a := ((Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) • (((1 : ℝ) : ℂ) • q + D)
    let ad := ((Real.sqrt (2 * (1 : ℝ)) : ℂ)⁻¹) • (((1 : ℝ) : ℂ) • q - D)
    let H₀ := ((1 : ℝ) : ℂ) • (ad ∘L a + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _)
    let H := fun t : ℝ => H₀ - (γ t : ℂ) • q
    a φ₀ = 0 →
    (∀ s t : ℝ, ∀ f : SchwartzMap ℝ ℂ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      HasDerivAt (fun τ : ℝ => inner ℂ (f.toLp 2 volume) (U τ s ψ))
        (-I * inner ℂ ((H t f).toLp 2 volume) (U t s ψ)) t) →
    let amplitude := inner ℂ (φ₀.toLp 2 volume) (U Real.pi 0 (φ₀.toLp 2 volume))
    let vacuum := Complex.exp (I * ((1 : ℝ) * (Real.pi - 0) / 2 : ℝ)) * amplitude
    ‖vacuum‖ = Real.exp (-(Real.pi ^ 2) / 16) ∧
    ‖amplitude‖ ^ 2 = Real.exp (-(Real.pi ^ 2) / 8) := by
  intro γ q D a ad H₀ H hGround hEvolution amplitude vacuum
  have hγ_cont : Continuous γ := by
    have hEq : γ = fun t : ℝ => Real.sin (max 0 (min Real.pi t)) := by
      funext t
      simp only [γ, Set.mem_Icc]
      split_ifs with h
      · rw [min_eq_right h.2, max_eq_right h.1]
      · rcases lt_or_ge t 0 with hlt | hge
        · rw [min_eq_right (hlt.le.trans Real.pi_pos.le), max_eq_left hlt.le, Real.sin_zero]
        · have hgt : Real.pi < t := lt_of_not_ge fun hle => h ⟨hge, hle⟩
          rw [min_eq_left hgt.le, max_eq_right Real.pi_pos.le, Real.sin_pi]
    rw [hEq]
    exact Real.continuous_sin.comp (continuous_const.max (continuous_const.min continuous_id))
  have hγ_supp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) Real.pi → γ t = 0 := fun t ht => by
    simp only [γ, ht, ↓reduceIte]
  have hmain := forced_harmonic_oscillator_vacuum_persistence 1 0 Real.pi one_pos Real.pi_pos.le
    γ hγ_cont hγ_supp φ₀ hNormalized U hIdentity hComposition hStrongContinuous hGround hEvolution
  have hγhat : (∫ t : ℝ, Complex.exp (-I * ((1 : ℝ) * t : ℝ)) * (γ t : ℂ)) =
      -I * ((Real.pi / 2 : ℝ) : ℂ) := by
    have hsupp : (∫ t : ℝ, Complex.exp (-I * ((1 : ℝ) * t : ℝ)) * (γ t : ℂ)) =
        ∫ t in (0 : ℝ)..Real.pi, Complex.exp (-I * (t : ℂ)) * (Real.sin t : ℂ) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Set.Icc (0 : ℝ) Real.pi
      · rw [Set.indicator_of_mem ht]; simp only [γ, ht, ↓reduceIte, one_mul]
      · rw [Set.indicator_of_notMem ht]
        simp only [γ, ht, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    rw [hsupp]
    have hde : (fun t : ℝ => Complex.exp (-I * (t : ℂ)) * (Real.sin t : ℂ)) =
        fun t => ((Real.cos t * Real.sin t : ℝ) : ℂ) - I * ((Real.sin t ^ 2 : ℝ) : ℂ) := by
      funext t
      have harg : -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hde]
    have h1 : (∫ t in (0 : ℝ)..Real.pi, Real.cos t * Real.sin t) = 0 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun s => Real.sin s ^ 2 / 2) (Real.cos t * Real.sin t) t := by
        intro t _
        have h := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).div_const 2
        convert h using 1
        · funext s; simp [sq]
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
      simp
    have h2 : (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2) = Real.pi / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun s => s / 2 - Real.sin (2 * s) / 4) (Real.sin t ^ 2) t := by
        intro t _
        have hs : HasDerivAt (fun s => Real.sin (2 * s)) (2 * Real.cos (2 * t)) t := by
          have hm : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
          convert hm.sin using 1; ring
        have h := ((hasDerivAt_id t).div_const 2).sub (hs.div_const 4)
        convert h using 1
        · funext s; rfl
        · rw [Real.cos_two_mul']
          linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
      simp [Real.sin_two_mul]
    have hi1 : IntervalIntegrable (fun t : ℝ => ((Real.cos t * Real.sin t : ℝ) : ℂ))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => I * ((Real.sin t ^ 2 : ℝ) : ℂ))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, h1, h2]
    simp
  have hnorm_sq : ‖∫ t : ℝ, Complex.exp (-I * ((1 : ℝ) * t : ℝ)) * (γ t : ℂ)‖ ^ 2 =
      Real.pi ^ 2 / 4 := by
    rw [hγhat, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring
  refine ⟨?_, ?_⟩
  · rw [hmain.2.1, hnorm_sq]
    congr 1; ring
  · rw [hmain.2.2.2, hnorm_sq]
    congr 1; ring

/-- Genuine negative boundary test: dropping ONLY `hNormalized : ‖φ₀.toLp 2 volume‖ = 1` by
scaling `φ₀` to `2 • φ₀` (with `ω = 1 > 0, t₀ = t₁ = 0, γ = 0`, and `U s t = id`) gives
`‖vacuum‖ = ‖inner ℂ ((2 • φ₀).toLp 2 volume) ((2 • φ₀).toLp 2 volume)‖ = 4 > 1`, refuting
`‖vacuum‖ ≤ 1`. -/
theorem test_unnormalized_ground_state_violates_unit_bound
    (φ₀ : SchwartzMap ℝ ℂ) (hNormalized : ‖φ₀.toLp 2 volume‖ = 1) :
    let ψ₀ := (2 : ℂ) • φ₀
    let amplitude := inner ℂ (ψ₀.toLp 2 volume) (ψ₀.toLp 2 volume)
    let vacuum := Complex.exp (I * ((1 : ℝ) * (0 - 0) / 2 : ℝ)) * amplitude
    ¬ (‖vacuum‖ ≤ 1) := by
  intro ψ₀ amplitude vacuum
  have hnorm : ‖ψ₀.toLp 2 volume‖ = 2 := by
    have hsmul : ψ₀.toLp 2 volume = (2 : ℂ) • φ₀.toLp 2 volume := by
      ext1
      filter_upwards [ψ₀.coeFn_toLp 2 volume, Lp.coeFn_smul (2 : ℂ) (φ₀.toLp 2 volume),
        φ₀.coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      rfl
    rw [hsmul, norm_smul, hNormalized]
    norm_num
  have hvac : ‖vacuum‖ = 4 := by
    simp only [vacuum, amplitude, sub_self, mul_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  rw [hvac]
  norm_num

end DomainsTest.Physics.ForcedHarmonicOscillatorVacuumComplete
