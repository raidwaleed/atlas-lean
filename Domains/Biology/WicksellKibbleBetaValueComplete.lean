/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GammaLIntegral
public import MathlibExt.Probability.Distributions.WicksellKibble
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Beta-value density under the Wicksell–Kibble bivariate gamma law -/

@[expose] public section

namespace WantedExt.Biology.WicksellKibbleBetaValueWanted

open MeasureTheory ProbabilityTheory Set Real
open ProbabilityTheory.WicksellKibble (jointPDF ratioPDFReal ratioPDFReal_eq_rates
  ratioDiscriminant_pos)
open scoped ENNReal BigOperators

section Helpers

/-- Negative binomial weight `w_k = (1 - ρ)^α * Γ(k + α) / (k! * Γ(α)) * ρ^k`. -/
private noncomputable def nbWeight (α ρ : ℝ) (k : ℕ) : ℝ :=
  (1 - ρ) ^ α * (Gamma ((k : ℝ) + α) / ((k.factorial : ℝ) * Gamma α)) * ρ ^ k

private lemma nbWeight_nonneg {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    0 ≤ nbWeight α ρ k := by
  unfold nbWeight
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hG1 : 0 < Gamma α := Gamma_pos_of_pos hα
  have hG2 : 0 < Gamma ((k : ℝ) + α) := Gamma_pos_of_pos (by positivity)
  positivity

/-- Lower bound `α * Γ(α) ≤ Γ(k + α)` for all `k ≥ 1`, used for Bessel series summability. -/
private lemma mul_gamma_le_gamma_add {α : ℝ} (hα : 0 < α) :
    ∀ k : ℕ, 1 ≤ k → α * Gamma α ≤ Gamma ((k : ℝ) + α) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · rw [Nat.zero_add, Nat.cast_one, add_comm (1 : ℝ) α, Gamma_add_one hα.ne']
    · have hk1 : 1 ≤ k := hkpos
      have hprev := ih hk1
      have hpos : (k : ℝ) + α ≠ 0 := by positivity
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + α := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hstep : Gamma (((k + 1 : ℕ) : ℝ) + α) = ((k : ℝ) + α) * Gamma ((k : ℝ) + α) := by
        push_cast
        rw [show (k : ℝ) + 1 + α = ((k : ℝ) + α) + 1 by ring, Gamma_add_one hpos]
      rw [hstep]
      have hGpos : 0 < Gamma ((k : ℝ) + α) := Gamma_pos_of_pos (by positivity)
      nlinarith

private lemma ae_ne_zero_volume : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- Negative binomial series in `ℝ≥0∞`: for `c > 0` and `0 ≤ x < 1`,
`∑' k, Γ(k + c) / (k! * Γ(c)) * x^k = (1 - x)^(-c)`. Proved by Tonelli against `gammaPDF c 1`. -/
private lemma tsum_gamma_div_factorial_mul_pow {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' k : ℕ, ENNReal.ofReal (Gamma ((k : ℝ) + c) / ((k.factorial : ℝ) * Gamma c) * x ^ k) =
      ENNReal.ofReal ((1 - x) ^ (-c)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hGc : 0 < Gamma c := Gamma_pos_of_pos hc
  have hLHS : ∫⁻ y, gammaPDF c 1 y * ENNReal.ofReal (exp (x * y)) =
      ∑' k : ℕ, ENNReal.ofReal (Gamma ((k : ℝ) + c) / ((k.factorial : ℝ) * Gamma c) * x ^ k) := by
    have hexp : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal (exp (x * y)) =
        ∑' k : ℕ, ENNReal.ofReal (x ^ k / (k.factorial : ℝ) * y ^ k) := by
      intro y hy
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hterm : ∀ k : ℕ, (x * y) ^ k / (k.factorial : ℝ) =
          x ^ k / (k.factorial : ℝ) * y ^ k := fun k => by rw [mul_pow]; ring
      simp_rw [hterm]
      have hsumm : Summable fun k : ℕ => x ^ k / (k.factorial : ℝ) * y ^ k :=
        (Real.summable_pow_div_factorial (x * y)).congr hterm
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm
    have hcongr : ∀ y : ℝ, gammaPDF c 1 y * ENNReal.ofReal (exp (x * y)) =
        ∑' k : ℕ, ENNReal.ofReal (x ^ k / (k.factorial : ℝ)) *
          (gammaPDF c 1 y * ENNReal.ofReal (y ^ (k : ℝ))) := by
      intro y
      by_cases hy : 0 ≤ y
      · rw [hexp y hy, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [ENNReal.ofReal_mul (by positivity), rpow_natCast]
        ring
      · push Not at hy
        rw [gammaPDF_of_neg hy, zero_mul]
        simp
    simp_rw [hcongr]
    rw [lintegral_tsum (f := fun (k : ℕ) (y : ℝ) => ENNReal.ofReal (x ^ k / (k.factorial : ℝ)) *
      (gammaPDF c 1 y * ENNReal.ofReal (y ^ (k : ℝ)))) (fun k =>
      ((measurable_gammaPDF c 1).mul (ENNReal.measurable_ofReal.comp
        (measurable_id.pow_const _))).const_mul _ |>.aemeasurable)]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gammaPDF_mul_rpow hc (by positivity) zero_lt_one,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_rpow, mul_one, add_comm c (k : ℝ)]
    ring
  have hRHS : ∫⁻ y, gammaPDF c 1 y * ENNReal.ofReal (exp (x * y)) =
      ENNReal.ofReal ((1 - x) ^ (-c)) := by
    have hae : (fun y : ℝ => gammaPDF c 1 y * ENNReal.ofReal (exp (x * y))) =ᵐ[volume]
        fun y => ENNReal.ofReal (1 / Gamma c) *
          ENNReal.ofReal (if 0 < y then y ^ (c - 1) * exp (-((1 - x) * y)) else 0) := by
      filter_upwards [ae_ne_zero_volume] with y hy0
      by_cases hy : 0 < y
      · simp only [hy, ↓reduceIte]
        rw [gammaPDF_of_nonneg hy.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [one_rpow, one_mul]
        rw [show 1 / Gamma c * y ^ (c - 1) * exp (-y) * exp (x * y) =
            1 / Gamma c * (y ^ (c - 1) * (exp (-y) * exp (x * y))) by ring, ← Real.exp_add]
        congr 3
        ring
      · have hneg : y < 0 := lt_of_le_of_ne (not_lt.mp hy) hy0
        simp only [hy, ↓reduceIte, ENNReal.ofReal_zero, mul_zero, gammaPDF_of_neg hneg, zero_mul]
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_mul_exp_neg_mul_Ioi hc h1x, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [rpow_neg h1x.le]
    field_simp [hGc.ne', (rpow_pos_of_pos h1x c).ne']
  rw [← hLHS, hRHS]

/-- Summability and unit total mass of `nbWeight α ρ`. -/
private lemma summable_nbWeight {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (nbWeight α ρ) ∧ ∑' k : ℕ, nbWeight α ρ k = 1 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have htsum := tsum_gamma_div_factorial_mul_pow hα hρ hρ₁
  have hmul : ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) = ENNReal.ofReal 1 := by
    have hcongr : ∀ k : ℕ, ENNReal.ofReal (nbWeight α ρ k) =
        ENNReal.ofReal ((1 - ρ) ^ α) *
          ENNReal.ofReal (Gamma ((k : ℝ) + α) / ((k.factorial : ℝ) * Gamma α) * ρ ^ k) := by
      intro k
      rw [← ENNReal.ofReal_mul (by positivity)]
      unfold nbWeight
      ring_nf
    simp_rw [hcongr]
    rw [ENNReal.tsum_mul_left, htsum, ← ENNReal.ofReal_mul (by positivity),
      ← rpow_add h1ρ, add_neg_cancel, rpow_zero]
  have hne : ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) ≠ ∞ := by
    rw [hmul]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable (nbWeight α ρ) :=
    ENNReal.summable_toReal hne |>.congr fun k =>
      ENNReal.toReal_ofReal (nbWeight_nonneg hα hρ hρ₁ k)
  refine ⟨hsumm, ?_⟩
  have h1 := ENNReal.ofReal_tsum_of_nonneg (nbWeight_nonneg hα hρ hρ₁) hsumm
  rw [← h1] at hmul
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (nbWeight_nonneg hα hρ hρ₁))
    zero_le_one).mp hmul

/-- First and second shifted moments of the negative binomial weights:
`∑' k, (k + α)^2 * nbWeight α ρ k = α * (α + ρ) / (1 - ρ)^2`. -/
private lemma tsum_nbWeight_mul_sq {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + α) ^ 2 * nbWeight α ρ k) =
      ENNReal.ofReal (α * (α + ρ) / (1 - ρ) ^ 2) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hGα : 0 < Gamma α := Gamma_pos_of_pos hα
  have hGα1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have h1 : ∀ k : ℕ, ((k : ℝ) + α) * nbWeight α ρ k = α / (1 - ρ) * nbWeight (α + 1) ρ k := by
    intro k
    have hGk : Gamma ((k : ℝ) + (α + 1)) = ((k : ℝ) + α) * Gamma ((k : ℝ) + α) := by
      rw [show (k : ℝ) + (α + 1) = ((k : ℝ) + α) + 1 by ring, Gamma_add_one (by positivity)]
    have hGa : Gamma (α + 1) = α * Gamma α := Gamma_add_one hα.ne'
    have h1ρ_pow : (1 - ρ) ^ (α + 1) = (1 - ρ) ^ α * (1 - ρ) := by
      rw [rpow_add h1ρ, rpow_one]
    unfold nbWeight
    rw [hGk, hGa, h1ρ_pow]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [h1ρ.ne', hα.ne', hGα.ne', hkf]
  have h2 : ∀ k : ℕ, ((k : ℝ) + α) * ((k : ℝ) + α + 1) * nbWeight α ρ k =
      α * (α + 1) / (1 - ρ) ^ 2 * nbWeight (α + 2) ρ k := by
    intro k
    have hstep1 := h1 k
    have hstep2 : ((k : ℝ) + (α + 1)) * nbWeight (α + 1) ρ k =
        (α + 1) / (1 - ρ) * nbWeight (α + 1 + 1) ρ k := by
      have hGk : Gamma ((k : ℝ) + (α + 1 + 1)) =
          ((k : ℝ) + (α + 1)) * Gamma ((k : ℝ) + (α + 1)) := by
        rw [show (k : ℝ) + (α + 1 + 1) = ((k : ℝ) + (α + 1)) + 1 by ring,
          Gamma_add_one (by positivity)]
      have hGa : Gamma (α + 1 + 1) = (α + 1) * Gamma (α + 1) := Gamma_add_one (by linarith)
      have h1ρ_pow : (1 - ρ) ^ (α + 1 + 1) = (1 - ρ) ^ (α + 1) * (1 - ρ) := by
        rw [rpow_add h1ρ, rpow_one]
      unfold nbWeight
      rw [hGk, hGa, h1ρ_pow]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [h1ρ.ne', (show α + 1 ≠ 0 by linarith), hGα1.ne', hkf]
    have h2' : α + 1 + 1 = α + 2 := by ring
    rw [h2'] at hstep2
    calc
      ((k : ℝ) + α) * ((k : ℝ) + α + 1) * nbWeight α ρ k
          = ((k : ℝ) + (α + 1)) * (((k : ℝ) + α) * nbWeight α ρ k) := by ring
      _ = ((k : ℝ) + (α + 1)) * (α / (1 - ρ) * nbWeight (α + 1) ρ k) := by rw [hstep1]
      _ = α / (1 - ρ) * (((k : ℝ) + (α + 1)) * nbWeight (α + 1) ρ k) := by ring
      _ = α / (1 - ρ) * ((α + 1) / (1 - ρ) * nbWeight (α + 2) ρ k) := by rw [hstep2]
      _ = α * (α + 1) / (1 - ρ) ^ 2 * nbWeight (α + 2) ρ k := by field_simp [h1ρ.ne']
  obtain ⟨hs1, hsum1⟩ := summable_nbWeight (by linarith : 0 < α + 1) hρ hρ₁
  obtain ⟨hs2, hsum2⟩ := summable_nbWeight (by linarith : 0 < α + 2) hρ hρ₁
  have hsq : ∀ k : ℕ, ((k : ℝ) + α) ^ 2 * nbWeight α ρ k =
      α * (α + 1) / (1 - ρ) ^ 2 * nbWeight (α + 2) ρ k -
      α / (1 - ρ) * nbWeight (α + 1) ρ k := by
    intro k
    rw [← h2 k, ← h1 k]
    ring
  have hsumm : Summable fun k : ℕ => ((k : ℝ) + α) ^ 2 * nbWeight α ρ k :=
    ((hs2.mul_left _).sub (hs1.mul_left _)).congr (fun k => (hsq k).symm)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _)
    (nbWeight_nonneg hα hρ hρ₁ k)) hsumm]
  congr 1
  simp_rw [hsq]
  rw [Summable.tsum_sub (hs2.mul_left _) (hs1.mul_left _), tsum_mul_left, tsum_mul_left,
    hsum2, hsum1, mul_one, mul_one]
  field_simp [h1ρ.ne']
  ring

/-- Exact mixture decomposition of `jointPDF α p q ρ` on the positive quadrant. -/
private lemma jointPDF_eq_tsum_of_pos {α p q ρ : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    jointPDF α p q ρ (m, u) =
      ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) *
        gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
        gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) u := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hp' : 0 < p / (1 - ρ) := div_pos hp h1ρ
  have hq' : 0 < q / (1 - ρ) := div_pos hq h1ρ
  have hGα : 0 < Gamma α := Gamma_pos_of_pos hα
  rw [jointPDF]
  simp only [hm, hu, and_self, ↓reduceIte]
  set z := √(ρ * p * q * m * u) / (1 - ρ)
  set C := (p * q) ^ α / ((1 - ρ) * Gamma α) *
    (m * u / (ρ * p * q)) ^ ((α - 1) / 2) * exp (-(p * m + q * u) / (1 - ρ))
  have hz_pos : 0 < z := by positivity
  have hterm : ∀ k : ℕ,
      C * (z ^ (2 * (k : ℝ) + α - 1) / ((k.factorial : ℝ) * Gamma ((k : ℝ) + α))) =
        nbWeight α ρ k * gammaPDFReal ((k : ℝ) + α) (p / (1 - ρ)) m *
          gammaPDFReal ((k : ℝ) + α) (q / (1 - ρ)) u := by
    intro k
    have hGk : 0 < Gamma ((k : ℝ) + α) := Gamma_pos_of_pos (by positivity)
    have harg_pos : 0 < ρ * p * q * m * u := by positivity
    have hsqrt_pow : √(ρ * p * q * m * u) ^ (2 * (k : ℝ) + α - 1) =
        (ρ * p * q * m * u) ^ ((k : ℝ) + (α - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← rpow_mul harg_pos.le]
      congr 1; ring
    have hz_pow : z ^ (2 * (k : ℝ) + α - 1) =
        (ρ * p * q) ^ (k : ℝ) * (ρ * p * q) ^ ((α - 1) / 2) *
        (m * u) ^ (k : ℝ) * (m * u) ^ ((α - 1) / 2) / (1 - ρ) ^ (2 * (k : ℝ) + α - 1) := by
      rw [div_rpow (Real.sqrt_nonneg _) h1ρ.le, hsqrt_pow,
        show ρ * p * q * m * u = (ρ * p * q) * (m * u) by ring,
        mul_rpow (by positivity) (by positivity),
        rpow_add (by positivity), rpow_add (by positivity)]
      ring
    have hmu_div : (m * u / (ρ * p * q)) ^ ((α - 1) / 2) =
        (m * u) ^ ((α - 1) / 2) / (ρ * p * q) ^ ((α - 1) / 2) :=
      div_rpow (mul_nonneg hm.le hu.le) (by positivity) ((α - 1) / 2)
    have hLHS_simp : C * (z ^ (2 * (k : ℝ) + α - 1) / ((k.factorial : ℝ) * Gamma ((k : ℝ) + α))) =
        (p * q) ^ ((k : ℝ) + α) * ρ ^ k * (m * u) ^ ((k : ℝ) + α - 1) *
          exp (-(p * m + q * u) / (1 - ρ)) /
          ((1 - ρ) ^ (2 * (k : ℝ) + α) * Gamma α * (k.factorial : ℝ) * Gamma ((k : ℝ) + α)) := by
      simp only [C, hz_pow, hmu_div]
      have h1 : ((m * u) ^ ((α - 1) / 2)) ^ 2 = (m * u) ^ (α - 1) := by
        rw [sq, ← rpow_add (by positivity)]; congr 1; ring
      have h2 : (m * u) ^ (k : ℝ) * (m * u) ^ (α - 1) = (m * u) ^ ((k : ℝ) + α - 1) := by
        rw [← rpow_add (by positivity)]; congr 1; ring
      have h3 : (p * q * ρ) ^ (k : ℝ) = ρ ^ k * (p * q) ^ (k : ℝ) := by
        rw [mul_rpow (by positivity) hρ.le, rpow_natCast ρ k]; ring
      have h4 : (p * q) ^ α * (p * q) ^ (k : ℝ) = (p * q) ^ ((k : ℝ) + α) := by
        rw [← rpow_add (by positivity)]; congr 1; ring
      have h5 : (1 - ρ) * (1 - ρ) ^ (2 * (k : ℝ) + α - 1) = (1 - ρ) ^ (2 * (k : ℝ) + α) := by
        calc
          (1 - ρ) * (1 - ρ) ^ (2 * (k : ℝ) + α - 1)
              = (1 - ρ) ^ (1 : ℝ) * (1 - ρ) ^ (2 * (k : ℝ) + α - 1) := by rw [rpow_one]
          _ = (1 - ρ) ^ (2 * (k : ℝ) + α) := by rw [← rpow_add h1ρ]; congr 1; ring
      have hne_rpq : (ρ * p * q) ^ ((α - 1) / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
      have hne_1ρ : (1 - ρ) ^ (2 * (k : ℝ) + α - 1) ≠ 0 := (rpow_pos_of_pos h1ρ _).ne'
      have hne_1ρ2 : (1 - ρ) ^ (2 * (k : ℝ) + α) ≠ 0 := (rpow_pos_of_pos h1ρ _).ne'
      have hne_kf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hne_rpq, hne_1ρ, hne_1ρ2, hne_kf, h1ρ.ne', hGα.ne', hGk.ne']
      rw [h1, h3, ← h5]
      calc
        (p * q) ^ α * (m * u) ^ (α - 1) * (ρ ^ k * (p * q) ^ (k : ℝ)) * (m * u) ^ (k : ℝ) *
            ((1 - ρ) * (1 - ρ) ^ (2 * (k : ℝ) + α - 1))
          = (1 - ρ) * (1 - ρ) ^ (2 * (k : ℝ) + α - 1) * ((p * q) ^ α * (p * q) ^ (k : ℝ)) *
            ρ ^ k * ((m * u) ^ (k : ℝ) * (m * u) ^ (α - 1)) := by ring
        _ = (1 - ρ) * (1 - ρ) ^ (2 * (k : ℝ) + α - 1) * (p * q) ^ ((k : ℝ) + α) *
            ρ ^ k * (m * u) ^ ((k : ℝ) + α - 1) := by rw [h4, h2]
    rw [hLHS_simp]
    simp only [nbWeight, gammaPDFReal, hm.le, hu.le, ↓reduceIte]
    have hexp_eq : exp (-(p / (1 - ρ) * m)) * exp (-(q / (1 - ρ) * u)) =
        exp (-(p * m + q * u) / (1 - ρ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpq_pow : (p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) =
        (p * q) ^ ((k : ℝ) + α) / (1 - ρ) ^ (2 * (k : ℝ) + 2 * α) := by
      rw [div_rpow hp.le h1ρ.le, div_rpow hq.le h1ρ.le, ← mul_div_mul_comm,
        ← mul_rpow hp.le hq.le, ← rpow_add h1ρ]
      congr 2; ring
    have hmu_pow : m ^ ((k : ℝ) + α - 1) * u ^ ((k : ℝ) + α - 1) =
        (m * u) ^ ((k : ℝ) + α - 1) := (mul_rpow hm.le hu.le).symm
    have h1ρ_cancel : (1 - ρ) ^ α / (1 - ρ) ^ (2 * (k : ℝ) + 2 * α) =
        1 / (1 - ρ) ^ (2 * (k : ℝ) + α) := by
      have h : (1 - ρ) ^ (2 * (k : ℝ) + 2 * α) = (1 - ρ) ^ α * (1 - ρ) ^ (2 * (k : ℝ) + α) := by
        rw [← rpow_add h1ρ]; congr 1; ring
      rw [h, div_mul_eq_div_div, div_self (rpow_pos_of_pos h1ρ _).ne']
    have hne_1ρ2 : (1 - ρ) ^ (2 * (k : ℝ) + 2 * α) ≠ 0 := (rpow_pos_of_pos h1ρ _).ne'
    have hne_kf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc
      (p * q) ^ ((k : ℝ) + α) * ρ ^ k * (m * u) ^ ((k : ℝ) + α - 1) *
          exp (-(p * m + q * u) / (1 - ρ)) /
          ((1 - ρ) ^ (2 * (k : ℝ) + α) * Gamma α * (k.factorial : ℝ) * Gamma ((k : ℝ) + α))
        = (1 / (1 - ρ) ^ (2 * (k : ℝ) + α)) * (p * q) ^ ((k : ℝ) + α) * ρ ^ k *
          (m * u) ^ ((k : ℝ) + α - 1) * exp (-(p * m + q * u) / (1 - ρ)) /
          (Gamma α * (k.factorial : ℝ) * Gamma ((k : ℝ) + α)) := by ring
      _ = ((1 - ρ) ^ α / (1 - ρ) ^ (2 * (k : ℝ) + 2 * α)) * (p * q) ^ ((k : ℝ) + α) * ρ ^ k *
          (m ^ ((k : ℝ) + α - 1) * u ^ ((k : ℝ) + α - 1)) *
          (exp (-(p / (1 - ρ) * m)) * exp (-(q / (1 - ρ) * u))) /
          (Gamma α * (k.factorial : ℝ) * Gamma ((k : ℝ) + α)) := by
            rw [h1ρ_cancel, hmu_pow, hexp_eq]
      _ = (1 - ρ) ^ α * (Gamma ((k : ℝ) + α) / ((k.factorial : ℝ) * Gamma α)) * ρ ^ k *
          ((p / (1 - ρ)) ^ ((k : ℝ) + α) / Gamma ((k : ℝ) + α) * m ^ ((k : ℝ) + α - 1) *
            exp (-(p / (1 - ρ) * m))) *
          ((q / (1 - ρ)) ^ ((k : ℝ) + α) / Gamma ((k : ℝ) + α) * u ^ ((k : ℝ) + α - 1) *
            exp (-(q / (1 - ρ) * u))) := by
            have hprod : ((p / (1 - ρ)) ^ ((k : ℝ) + α) / Gamma ((k : ℝ) + α) *
                m ^ ((k : ℝ) + α - 1) * exp (-(p / (1 - ρ) * m))) *
              ((q / (1 - ρ)) ^ ((k : ℝ) + α) / Gamma ((k : ℝ) + α) *
                u ^ ((k : ℝ) + α - 1) * exp (-(q / (1 - ρ) * u))) =
              ((p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α)) /
                Gamma ((k : ℝ) + α) ^ 2 *
                (m ^ ((k : ℝ) + α - 1) * u ^ ((k : ℝ) + α - 1)) *
                (exp (-(p / (1 - ρ) * m)) * exp (-(q / (1 - ρ) * u))) := by ring
            rw [mul_assoc _ ((p / (1 - ρ)) ^ ((k : ℝ) + α) / _ * _ * _), hprod, hpq_pow]
            field_simp [hne_1ρ2, hne_kf, hGα.ne', hGk.ne']
  have hsumm_z : Summable fun k : ℕ =>
      z ^ (2 * (k : ℝ) + α - 1) / ((k.factorial : ℝ) * Gamma ((k : ℝ) + α)) := by
    have hdom : Summable fun k : ℕ =>
        (z ^ (α - 1) / (α * Gamma α)) * ((z ^ 2) ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (z ^ 2)).mul_left _
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by
      have : 0 < Gamma (((k + 1 : ℕ) : ℝ) + α) := Gamma_pos_of_pos (by positivity)
      positivity) (fun k => ?_) ((summable_nat_add_iff 1).mpr hdom)
    have hpow : z ^ (2 * ((k + 1 : ℕ) : ℝ) + α - 1) = z ^ (α - 1) * (z ^ 2) ^ (k + 1) := by
      rw [← rpow_natCast (z ^ 2), ← rpow_natCast z 2, ← rpow_mul hz_pos.le,
        ← rpow_add hz_pos]
      congr 1; push_cast; ring
    rw [hpow]
    have hGle : α * Gamma α ≤ Gamma (((k + 1 : ℕ) : ℝ) + α) :=
      mul_gamma_le_gamma_add hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hkf : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    rw [show z ^ (α - 1) / (α * Gamma α) * ((z ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        z ^ (α - 1) * (z ^ 2) ^ (k + 1) / (((k + 1).factorial : ℝ) * (α * Gamma α)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hGle hkf.le)
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (mul_nonneg
    (nbWeight_nonneg hα hρ.le hρ₁ k) (gammaPDFReal_nonneg (by positivity) hp' m))
    (gammaPDFReal_nonneg (by positivity) hq' u)) (hsumm_z.mul_left C |>.congr hterm)]
  refine tsum_congr fun k => ?_
  change ENNReal.ofReal (nbWeight α ρ k * gammaPDFReal ((k : ℝ) + α) (p / (1 - ρ)) m *
      gammaPDFReal ((k : ℝ) + α) (q / (1 - ρ)) u) =
    ENNReal.ofReal (nbWeight α ρ k) *
      ENNReal.ofReal (gammaPDFReal ((k : ℝ) + α) (p / (1 - ρ)) m) *
      ENNReal.ofReal (gammaPDFReal ((k : ℝ) + α) (q / (1 - ρ)) u)
  rw [ENNReal.ofReal_mul (mul_nonneg (nbWeight_nonneg hα hρ.le hρ₁ k)
      (gammaPDFReal_nonneg (by positivity) hp' m)),
    ENNReal.ofReal_mul (nbWeight_nonneg hα hρ.le hρ₁ k)]

private lemma measurable_jointPDF {α p q ρ : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) : Measurable (jointPDF α p q ρ) := by
  have heq : jointPDF α p q ρ = fun x : ℝ × ℝ =>
      if 0 < x.1 ∧ 0 < x.2 then
        ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) *
          gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) x.1 *
          gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) x.2
      else 0 := by
    funext ⟨m, u⟩
    by_cases hmu : 0 < m ∧ 0 < u
    · simp only [hmu.1, hmu.2, and_self, ↓reduceIte]
      exact jointPDF_eq_tsum_of_pos hα hp hq hρ hρ₁ hmu.1 hmu.2
    · rw [jointPDF]
      simp only [hmu, ↓reduceIte]
  rw [heq]
  refine Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
    (measurableSet_Ioi.preimage measurable_snd)) ?_ measurable_const
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
    (measurable_const.mul ((measurable_gammaPDF _ _).comp measurable_fst)).mul
      ((measurable_gammaPDF _ _).comp measurable_snd)

/-- Integrating `jointPDF α p q ρ (m, u)` over `u` yields `gammaPDF α p m` for `m > 0`. -/
private lemma lintegral_jointPDF_snd {α p q ρ : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {m : ℝ} (hm : 0 < m) :
    ∫⁻ u, jointPDF α p q ρ (m, u) = gammaPDF α p m := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hp' : 0 < p / (1 - ρ) := div_pos hp h1ρ
  have hq' : 0 < q / (1 - ρ) := div_pos hq h1ρ
  have hGα : 0 < Gamma α := Gamma_pos_of_pos hα
  have hae : (fun u : ℝ => jointPDF α p q ρ (m, u)) =ᵐ[volume]
      fun u => ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) *
        gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
        gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) u := by
    filter_upwards [ae_ne_zero_volume] with u hu0
    by_cases hu : 0 < u
    · exact jointPDF_eq_tsum_of_pos hα hp hq hρ hρ₁ hm hu
    · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu0
      rw [jointPDF]
      simp only [hu, and_false, ↓reduceIte]
      symm
      simp [gammaPDF_of_neg hneg]
  rw [lintegral_congr_ae hae, lintegral_tsum fun k =>
    ((measurable_gammaPDF _ _).const_mul _).aemeasurable]
  have hterm : ∀ k : ℕ,
      ∫⁻ u, ENNReal.ofReal (nbWeight α ρ k) *
          gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
          gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) u =
        ENNReal.ofReal (p ^ α / Gamma α * m ^ (α - 1) * exp (-(p / (1 - ρ) * m)) *
          ((ρ * (p / (1 - ρ)) * m) ^ k / (k.factorial : ℝ))) := by
    intro k
    rw [lintegral_const_mul _ (measurable_gammaPDF _ _),
      lintegral_gammaPDF_eq_one (by positivity) hq', mul_one,
      gammaPDF_of_nonneg hm.le, ← ENNReal.ofReal_mul (nbWeight_nonneg hα hρ.le hρ₁ k)]
    congr 1
    simp only [nbWeight]
    have hGk : 0 < Gamma ((k : ℝ) + α) := Gamma_pos_of_pos (by positivity)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hp_pow : (p / (1 - ρ)) ^ ((k : ℝ) + α) =
        (p / (1 - ρ)) ^ k * (p ^ α / (1 - ρ) ^ α) := by
      rw [rpow_add hp', rpow_natCast, div_rpow hp.le h1ρ.le]
    have hm_pow : m ^ ((k : ℝ) + α - 1) = m ^ k * m ^ (α - 1) := by
      rw [show (k : ℝ) + α - 1 = (k : ℝ) + (α - 1) by ring, rpow_add hm, rpow_natCast]
    rw [hp_pow, hm_pow, mul_pow, mul_pow]
    field_simp [hGk.ne', hGα.ne', hkf, (rpow_pos_of_pos h1ρ α).ne']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((Real.summable_pow_div_factorial (ρ * (p / (1 - ρ)) * m)).mul_left _),
    gammaPDF_of_nonneg hm.le]
  congr 1
  rw [tsum_mul_left, ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _, ← Real.exp_eq_exp_ℝ]
  rw [mul_assoc (p ^ α / Gamma α * m ^ (α - 1)), ← Real.exp_add]
  congr 2
  field_simp [h1ρ.ne']
  ring

/-- Symmetry of `jointPDF`: swapping coordinates swaps rates `p` and `q`. -/
private lemma jointPDF_swap (α p q ρ m u : ℝ) :
    jointPDF α p q ρ (m, u) = jointPDF α q p ρ (u, m) := by
  dsimp only [jointPDF]
  split_ifs with h1 h2 h3
  · congr 1
    have h1' : ρ * p * q * m * u = ρ * q * p * u * m := by ring
    have h2' : p * q = q * p := by ring
    have h3' : m * u = u * m := by ring
    have h4' : p * m + q * u = q * u + p * m := by ring
    have h5' : ρ * p * q = ρ * q * p := by ring
    rw [h1', h2', h3', h4', h5']
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h3.2, h3.1⟩ h1
  · rfl

/-- Gamma duplication ratio by induction on `k`:
`Γ(2k + 2α) / Γ(k + α) = (Γ(2α) / Γ(α)) * 4^k * (Γ(k + α + 1/2) / Γ(α + 1/2))`. -/
private lemma gamma_duplication_ratio {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Gamma (2 * (k : ℝ) + 2 * α) / Gamma ((k : ℝ) + α) =
      Gamma (2 * α) / Gamma α * 4 ^ k *
        (Gamma ((k : ℝ) + α + 1 / 2) / Gamma (α + 1 / 2)) := by
  induction k with
  | zero =>
    have hG : Gamma (α + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [Nat.cast_zero, mul_zero, zero_add, zero_add, pow_zero, mul_one, div_self hG, mul_one]
  | succ k ih =>
    have h1 : 2 * ((k + 1 : ℕ) : ℝ) + 2 * α = (2 * (k : ℝ) + 2 * α + 1) + 1 := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℝ) + α = ((k : ℝ) + α) + 1 := by push_cast; ring
    have h3 : ((k + 1 : ℕ) : ℝ) + α + 1 / 2 = ((k : ℝ) + α + 1 / 2) + 1 := by push_cast; ring
    rw [h1, Gamma_add_one (by positivity : (2 * (k : ℝ) + 2 * α + 1) ≠ 0),
      Gamma_add_one (by positivity : (2 * (k : ℝ) + 2 * α) ≠ 0),
      h3, Gamma_add_one (by positivity : ((k : ℝ) + α + 1 / 2) ≠ 0),
      h2, Gamma_add_one (by positivity : ((k : ℝ) + α) ≠ 0)]
    have hne1 : (k : ℝ) + α ≠ 0 := by positivity
    have hne2 : Gamma ((k : ℝ) + α) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hne3 : Gamma (α + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    calc
      (2 * (k : ℝ) + 2 * α + 1) * ((2 * (k : ℝ) + 2 * α) * Gamma (2 * (k : ℝ) + 2 * α)) /
          (((k : ℝ) + α) * Gamma ((k : ℝ) + α))
        = 4 * ((k : ℝ) + α + 1 / 2) * (Gamma (2 * (k : ℝ) + 2 * α) / Gamma ((k : ℝ) + α)) := by
            field_simp [hne1, hne2]
            ring
      _ = 4 * ((k : ℝ) + α + 1 / 2) *
          (Gamma (2 * α) / Gamma α * 4 ^ k *
            (Gamma ((k : ℝ) + α + 1 / 2) / Gamma (α + 1 / 2))) := by rw [ih]
      _ = Gamma (2 * α) / Gamma α * 4 ^ (k + 1) *
          (((k : ℝ) + α + 1 / 2) * Gamma ((k : ℝ) + α + 1 / 2) / Gamma (α + 1 / 2)) := by
            rw [pow_succ]; ring

/-- Inner `m`-integral for the ratio `r = u / m > 0`:
`∫⁻ m, ofReal m * jointPDF α p q ρ (m, m * r)` in closed form. -/
private lemma lintegral_mul_jointPDF_ratio {α p q ρ r : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hr : 0 < r) :
    ∫⁻ m, ENNReal.ofReal m * jointPDF α p q ρ (m, m * r) =
      ENNReal.ofReal (Gamma (2 * α) / Gamma α ^ 2 * (p * q) ^ α * (1 - ρ) ^ α *
        r ^ (α - 1) * (p + q * r) /
        ((p + q * r) ^ 2 - 4 * ρ * p * q * r) ^ (α + 1 / 2)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hp' : 0 < p / (1 - ρ) := div_pos hp h1ρ
  have hq' : 0 < q / (1 - ρ) := div_pos hq h1ρ
  have hGα : 0 < Gamma α := Gamma_pos_of_pos hα
  have hG2α : 0 < Gamma (2 * α) := Gamma_pos_of_pos (by linarith)
  have hL : 0 < p + q * r := by positivity
  have hdisc : 0 < (p + q * r) ^ 2 - 4 * ρ * p * q * r := by
    have hsq : 0 ≤ (p - q * r) ^ 2 := sq_nonneg _
    have hpos : 0 < 4 * (1 - ρ) * p * q * r := by positivity
    nlinarith
  have hae : (fun m : ℝ => ENNReal.ofReal m * jointPDF α p q ρ (m, m * r)) =ᵐ[volume]
      fun m => ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) *
        (ENNReal.ofReal (if 0 < m then m else 0) *
          gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
          gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) (m * r)) := by
    filter_upwards [ae_ne_zero_volume] with m hm0
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceIte]
      rw [jointPDF_eq_tsum_of_pos hα hp hq hρ hρ₁ hm (mul_pos hm hr), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => by ring
    · simp only [hm, ↓reduceIte, jointPDF, false_and, mul_zero, ENNReal.ofReal_zero, zero_mul]
      simp
  rw [lintegral_congr_ae hae, lintegral_tsum (f := fun k m => ENNReal.ofReal (nbWeight α ρ k) *
    (ENNReal.ofReal (if 0 < m then m else 0) *
      gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
      gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) (m * r))) (fun k => ((((ENNReal.measurable_ofReal.comp
    (measurable_id.ite measurableSet_Ioi measurable_const)).mul
    (measurable_gammaPDF _ _)).mul
    ((measurable_gammaPDF _ _).comp (measurable_id.mul_const r))).const_mul _).aemeasurable)]
  have hterm : ∀ k : ℕ,
      ∫⁻ m, ENNReal.ofReal (nbWeight α ρ k) *
          (ENNReal.ofReal (if 0 < m then m else 0) *
            gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
            gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) (m * r)) =
        ENNReal.ofReal (Gamma (2 * α) / Gamma α ^ 2 * (p * q) ^ α * (1 - ρ) ^ α *
          r ^ (α - 1) / (p + q * r) ^ (2 * α)) *
        ENNReal.ofReal (Gamma ((k : ℝ) + (α + 1 / 2)) /
          ((k.factorial : ℝ) * Gamma (α + 1 / 2)) *
          (4 * ρ * p * q * r / (p + q * r) ^ 2) ^ k) := by
    intro k
    have hGk : 0 < Gamma ((k : ℝ) + α) := Gamma_pos_of_pos (by positivity)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrate : 0 < (p + q * r) / (1 - ρ) := div_pos hL h1ρ
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner : ∫⁻ m, ENNReal.ofReal (if 0 < m then m else 0) *
        gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
        gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) (m * r) =
        ENNReal.ofReal ((p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) /
          Gamma ((k : ℝ) + α) ^ 2 * r ^ ((k : ℝ) + α - 1) *
          (Gamma (2 * (k : ℝ) + 2 * α) / ((p + q * r) / (1 - ρ)) ^ (2 * (k : ℝ) + 2 * α))) := by
      have hf : ∀ m : ℝ, ENNReal.ofReal (if 0 < m then m else 0) *
          gammaPDF ((k : ℝ) + α) (p / (1 - ρ)) m *
          gammaPDF ((k : ℝ) + α) (q / (1 - ρ)) (m * r) =
          ENNReal.ofReal ((p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) /
            Gamma ((k : ℝ) + α) ^ 2 * r ^ ((k : ℝ) + α - 1)) *
          ENNReal.ofReal (if 0 < m then
            m ^ ((2 * (k : ℝ) + 2 * α) - 1) * exp (-((p + q * r) / (1 - ρ) * m)) else 0) := by
        intro m
        by_cases hm : 0 < m
        · have hmr : 0 < m * r := mul_pos hm hr
          simp only [hm, ↓reduceIte]
          change ENNReal.ofReal m *
              ENNReal.ofReal (gammaPDFReal ((k : ℝ) + α) (p / (1 - ρ)) m) *
              ENNReal.ofReal (gammaPDFReal ((k : ℝ) + α) (q / (1 - ρ)) (m * r)) = _
          rw [← ENNReal.ofReal_mul hm.le,
            ← ENNReal.ofReal_mul (mul_nonneg hm.le (gammaPDFReal_nonneg (by positivity) hp' m)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [gammaPDFReal, hm.le, hmr.le, ↓reduceIte]
          have hpow : m * m ^ ((k : ℝ) + α - 1) * (m * r) ^ ((k : ℝ) + α - 1) =
              r ^ ((k : ℝ) + α - 1) * m ^ (2 * (k : ℝ) + 2 * α - 1) := by
            rw [mul_rpow hm.le hr.le]
            have h1 : m * m ^ ((k : ℝ) + α - 1) * m ^ ((k : ℝ) + α - 1) =
                m ^ (2 * (k : ℝ) + 2 * α - 1) := by
              calc
                m * m ^ ((k : ℝ) + α - 1) * m ^ ((k : ℝ) + α - 1)
                    = m ^ (1 : ℝ) * m ^ ((k : ℝ) + α - 1) * m ^ ((k : ℝ) + α - 1) := by
                      rw [rpow_one]
                _ = m ^ (2 * (k : ℝ) + 2 * α - 1) := by
                      rw [← rpow_add hm, ← rpow_add hm]; congr 1; ring
            calc
              m * m ^ ((k : ℝ) + α - 1) * (m ^ ((k : ℝ) + α - 1) * r ^ ((k : ℝ) + α - 1))
                = r ^ ((k : ℝ) + α - 1) *
                    (m * m ^ ((k : ℝ) + α - 1) * m ^ ((k : ℝ) + α - 1)) := by ring
              _ = r ^ ((k : ℝ) + α - 1) * m ^ (2 * (k : ℝ) + 2 * α - 1) := by rw [h1]
          have hexp : exp (-(p / (1 - ρ) * m)) * exp (-(q / (1 - ρ) * (m * r))) =
              exp (-((p + q * r) / (1 - ρ) * m)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            m * ((p / (1 - ρ)) ^ ((k : ℝ) + α) / Gamma ((k : ℝ) + α) * m ^ ((k : ℝ) + α - 1) *
                exp (-(p / (1 - ρ) * m))) *
              ((q / (1 - ρ)) ^ ((k : ℝ) + α) / Gamma ((k : ℝ) + α) * (m * r) ^ ((k : ℝ) + α - 1) *
                exp (-(q / (1 - ρ) * (m * r))))
              = (p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) /
                  Gamma ((k : ℝ) + α) ^ 2 *
                  (m * m ^ ((k : ℝ) + α - 1) * (m * r) ^ ((k : ℝ) + α - 1)) *
                  (exp (-(p / (1 - ρ) * m)) * exp (-(q / (1 - ρ) * (m * r)))) := by ring
            _ = _ := by rw [hpow, hexp]; ring
        · simp only [hm, ↓reduceIte, ENNReal.ofReal_zero, zero_mul, mul_zero]
      simp_rw [hf]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_mul_exp_neg_mul_Ioi (by positivity) hrate,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hinner, ← ENNReal.ofReal_mul (nbWeight_nonneg hα hρ.le hρ₁ k),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpq : (p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) /
        ((p + q * r) / (1 - ρ)) ^ (2 * (k : ℝ) + 2 * α) =
        (p * q) ^ ((k : ℝ) + α) / (p + q * r) ^ (2 * (k : ℝ) + 2 * α) := by
      rw [div_rpow hp.le h1ρ.le, div_rpow hq.le h1ρ.le, div_rpow hL.le h1ρ.le,
        ← mul_div_mul_comm, ← mul_rpow hp.le hq.le, ← rpow_add h1ρ,
        show ((k : ℝ) + α) + ((k : ℝ) + α) = 2 * (k : ℝ) + 2 * α by ring]
      field_simp [(rpow_pos_of_pos h1ρ _).ne', (rpow_pos_of_pos hL _).ne']
    have hpq_split : (p * q) ^ ((k : ℝ) + α) = (p * q) ^ α * (p * q) ^ k := by
      rw [add_comm, rpow_add (by positivity), rpow_natCast]
    have hr_split : r ^ ((k : ℝ) + α - 1) = r ^ (α - 1) * r ^ k := by
      rw [show (k : ℝ) + α - 1 = (α - 1) + (k : ℝ) by ring, rpow_add hr, rpow_natCast]
    have hL_split : (p + q * r) ^ (2 * (k : ℝ) + 2 * α) =
        (p + q * r) ^ (2 * α) * ((p + q * r) ^ 2) ^ k := by
      rw [add_comm (2 * (k : ℝ)) (2 * α), rpow_add hL, ← rpow_natCast ((p + q * r) ^ 2),
        ← rpow_natCast (p + q * r) 2, ← rpow_mul hL.le]
      congr 2
    have hdup := gamma_duplication_ratio hα k
    unfold nbWeight
    have hGα12 : 0 < Gamma (α + 1 / 2) := Gamma_pos_of_pos (by linarith)
    calc
      (1 - ρ) ^ α * (Gamma ((k : ℝ) + α) / ((k.factorial : ℝ) * Gamma α)) * ρ ^ k *
          ((p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) /
            Gamma ((k : ℝ) + α) ^ 2 * r ^ ((k : ℝ) + α - 1) *
            (Gamma (2 * (k : ℝ) + 2 * α) / ((p + q * r) / (1 - ρ)) ^ (2 * (k : ℝ) + 2 * α)))
        = (1 - ρ) ^ α / ((k.factorial : ℝ) * Gamma α) * ρ ^ k * r ^ ((k : ℝ) + α - 1) *
          (Gamma (2 * (k : ℝ) + 2 * α) / Gamma ((k : ℝ) + α)) *
          ((p / (1 - ρ)) ^ ((k : ℝ) + α) * (q / (1 - ρ)) ^ ((k : ℝ) + α) /
            ((p + q * r) / (1 - ρ)) ^ (2 * (k : ℝ) + 2 * α)) := by
            field_simp [hGk.ne', hGα.ne', hkf, (rpow_pos_of_pos hrate _).ne']
      _ = (1 - ρ) ^ α / ((k.factorial : ℝ) * Gamma α) * ρ ^ k * (r ^ (α - 1) * r ^ k) *
          (Gamma (2 * α) / Gamma α * 4 ^ k *
            (Gamma ((k : ℝ) + α + 1 / 2) / Gamma (α + 1 / 2))) *
          ((p * q) ^ α * (p * q) ^ k / ((p + q * r) ^ (2 * α) * ((p + q * r) ^ 2) ^ k)) := by
            rw [hpq, hpq_split, hr_split, hL_split, hdup]
      _ = Gamma (2 * α) / Gamma α ^ 2 * (p * q) ^ α * (1 - ρ) ^ α * r ^ (α - 1) /
            (p + q * r) ^ (2 * α) *
          (Gamma ((k : ℝ) + (α + 1 / 2)) / ((k.factorial : ℝ) * Gamma (α + 1 / 2)) *
            (4 * ρ * p * q * r / (p + q * r) ^ 2) ^ k) := by
            rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, show (k : ℝ) + α + 1 / 2 =
              (k : ℝ) + (α + 1 / 2) by ring]
            field_simp [hGα.ne', hGα12.ne', hkf, (rpow_pos_of_pos hL _).ne',
              (pow_pos (pow_pos hL 2) k).ne']
            ring
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hx0 : 0 ≤ 4 * ρ * p * q * r / (p + q * r) ^ 2 := by positivity
  have hx1 : 4 * ρ * p * q * r / (p + q * r) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hL)]
    linarith
  rw [tsum_gamma_div_factorial_mul_pow (by linarith : 0 < α + 1 / 2) hx0 hx1,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1x : 1 - 4 * ρ * p * q * r / (p + q * r) ^ 2 =
      ((p + q * r) ^ 2 - 4 * ρ * p * q * r) / (p + q * r) ^ 2 := by
    field_simp [(sq_pos_of_pos hL).ne']
  rw [h1x, rpow_neg (div_nonneg hdisc.le (sq_nonneg _)),
    div_rpow hdisc.le (sq_nonneg _), inv_div,
    ← rpow_natCast (p + q * r) 2, ← rpow_mul hL.le]
  push_cast
  rw [show (2 : ℝ) * (α + 1 / 2) = 2 * α + 1 by ring, rpow_add hL, rpow_one]
  field_simp [(rpow_pos_of_pos hL (2 * α)).ne', (rpow_pos_of_pos hdisc _).ne']

end Helpers

/-- For methylated and unmethylated intensities with the Wicksell–Kibble bivariate
gamma law `ProbabilityTheory.WicksellKibble.jointPDF` with common shape `α`, rates
`rateM, rateU` and correlation parameter `ρ`, `b = M / (M + U)` lies in `(0, 1)` almost surely
and has Lebesgue density `ratioPDFReal α θ ρ` with `θ = rateM / rateU`. The marginals have gamma
shape `α` and rates `rateM, rateU`, their Pearson correlation is `ρ`, and `θ = E[U] / E[M]`. In
terms of the rates this density is the source's Eq. (9) (`ratioPDFReal_eq_rates`).

`HasLaw` includes almost-everywhere measurability and equality of the pushforward
measure. Positivity of the intensities follows almost surely from the joint support.
The gamma moment prerequisite is `ProbabilityTheory.lintegral_gammaPDF_mul_rpow`.

Boundary context from the source: as `ρ → 0`, the density recovers the ratio law of
independent gammas with common shape; when their rates are also equal, this is
`ProbabilityTheory.betaMeasure α α`. These limiting remarks are not additional
conclusions of this wanted statement, whose correlation parameter is strictly positive.

Source: L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid,
"A statistical model for the analysis of beta values in DNA methylation studies",
BMC Bioinformatics 17 (2016), 480, Propositions 1–2, Equations (6)–(10),
https://doi.org/10.1186/s12859-016-1347-4. -/
public theorem betaValue_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M U : Ω → ℝ)
    (α rateM rateU ρ : ℝ) (hα : 0 < α) (hrateM : 0 < rateM) (hrateU : 0 < rateU)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hMU : HasLaw (fun ω => (M ω, U ω)) (volume.withDensity (jointPDF α rateM rateU ρ)) P) :
    (∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω ∧
      0 < M ω / (M ω + U ω) ∧ M ω / (M ω + U ω) < 1) ∧
    HasLaw M (gammaMeasure α rateM) P ∧
    HasLaw U (gammaMeasure α rateU) P ∧
    covariance M U P / Real.sqrt (variance M P * variance U P) = ρ ∧
    HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b)) P ∧
    rateM / rateU = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P) := by
  set ν : Measure (ℝ × ℝ) := volume.withDensity (jointPDF α rateM rateU ρ)
  have hmeas_j : Measurable (jointPDF α rateM rateU ρ) :=
    measurable_jointPDF hα hrateM hrateU hρ hρ₁
  have hM_aem : AEMeasurable M P := measurable_fst.comp_aemeasurable hMU.aemeasurable
  have hU_aem : AEMeasurable U P := measurable_snd.comp_aemeasurable hMU.aemeasurable
  -- 1. Almost-sure positivity and `(0, 1)` support of `M / (M + U)`
  have hae_ν : ∀ᵐ x : ℝ × ℝ ∂ν, 0 < x.1 ∧ 0 < x.2 := by
    rw [ae_iff, withDensity_apply _ (by measurability)]
    have hzero : ∀ x ∈ {x : ℝ × ℝ | ¬ (0 < x.1 ∧ 0 < x.2)}, jointPDF α rateM rateU ρ x = 0 := by
      intro x hx
      have hx' : ¬ (0 < x.1 ∧ 0 < x.2) := hx
      dsimp only [jointPDF]
      simp only [hx', ↓reduceIte]
    rw [setLIntegral_congr_fun (by measurability) hzero]
    simp
  have hae_pos : ∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω ∧
      0 < M ω / (M ω + U ω) ∧ M ω / (M ω + U ω) < 1 := by
    have hpre : P {ω | ¬ (0 < M ω ∧ 0 < U ω)} = 0 := by
      have hset : {ω | ¬ (0 < M ω ∧ 0 < U ω)} =
          (fun ω => (M ω, U ω)) ⁻¹' {x : ℝ × ℝ | ¬ (0 < x.1 ∧ 0 < x.2)} := rfl
      rw [hset, ← Measure.map_apply_of_aemeasurable hMU.aemeasurable (by measurability),
        hMU.map_eq]
      exact ae_iff.mp hae_ν
    filter_upwards [ae_iff.mpr hpre] with ω ⟨hMω, hUω⟩
    exact ⟨hMω, hUω, div_pos hMω (add_pos hMω hUω),
      (div_lt_one (add_pos hMω hUω)).mpr (by linarith)⟩
  -- 2. Marginal law of `M`
  have hLawM : HasLaw M (gammaMeasure α rateM) P := by
    refine ⟨hM_aem, ?_⟩
    have hmap : P.map M = ν.map Prod.fst := by
      rw [← hMU.map_eq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hMU.aemeasurable]
      rfl
    rw [hmap]
    ext s hs
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      gammaMeasure, withDensity_apply _ hs]
    have hind : ∫⁻ x in Prod.fst ⁻¹' s, jointPDF α rateM rateU ρ x =
        ∫⁻ m, s.indicator (fun m => ∫⁻ u, jointPDF α rateM rateU ρ (m, u)) m := by
      rw [← lintegral_indicator (measurable_fst hs), Measure.volume_eq_prod,
        lintegral_prod _ (hmeas_j.indicator (measurable_fst hs)).aemeasurable]
      refine lintegral_congr fun m => ?_
      by_cases hm : m ∈ s <;> simp [hm]
    rw [hind, lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_volume] with m hm0
    by_cases hm : 0 < m
    · exact lintegral_jointPDF_snd hα hrateM hrateU hρ hρ₁ hm
    · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hm) hm0
      rw [gammaPDF_of_neg hneg]
      have h0 : ∀ u : ℝ, jointPDF α rateM rateU ρ (m, u) = 0 := fun u => by
        rw [jointPDF]; simp only [hm, false_and, ↓reduceIte]
      simp [h0]
  -- 3. Marginal law of `U`
  have hLawU : HasLaw U (gammaMeasure α rateU) P := by
    refine ⟨hU_aem, ?_⟩
    have hmap : P.map U = ν.map Prod.snd := by
      rw [← hMU.map_eq, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        hMU.aemeasurable]
      rfl
    rw [hmap]
    ext s hs
    rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
      gammaMeasure, withDensity_apply _ hs]
    have hind : ∫⁻ x in Prod.snd ⁻¹' s, jointPDF α rateM rateU ρ x =
        ∫⁻ u, s.indicator (fun u => ∫⁻ m, jointPDF α rateM rateU ρ (m, u)) u := by
      rw [← lintegral_indicator (measurable_snd hs), Measure.volume_eq_prod,
        lintegral_prod_symm _ (hmeas_j.indicator (measurable_snd hs)).aemeasurable]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ s <;> simp [hu]
    rw [hind, lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_volume] with u hu0
    by_cases hu : 0 < u
    · simp_rw [jointPDF_swap α rateM rateU ρ _ u]
      exact lintegral_jointPDF_snd hα hrateU hrateM hρ hρ₁ hu
    · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu0
      rw [gammaPDF_of_neg hneg]
      have h0 : ∀ m : ℝ, jointPDF α rateM rateU ρ (m, u) = 0 := fun m => by
        rw [jointPDF]; simp only [hu, and_false, ↓reduceIte]
      simp [h0]
  -- 4. Means, variances, and Pearson correlation = `ρ`
  have hmeanM : (∫ ω, M ω ∂P) = α / rateM := by
    have h := hLawM.integral_comp (f := id) (by fun_prop)
    simpa only [Function.comp_def, id_eq] using h.trans (integral_id_gammaMeasure hα hrateM)
  have hmeanU : (∫ ω, U ω ∂P) = α / rateU := by
    have h := hLawU.integral_comp (f := id) (by fun_prop)
    simpa only [Function.comp_def, id_eq] using h.trans (integral_id_gammaMeasure hα hrateU)
  have hvarM : variance M P = α / rateM ^ 2 := by
    rw [hLawM.variance_eq, variance_id_gammaMeasure hα hrateM]
  have hvarU : variance U P = α / rateU ^ 2 := by
    rw [hLawU.variance_eq, variance_id_gammaMeasure hα hrateU]
  have hMemM : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_aem).mp
      (hLawM.map_eq ▸ memLp_id_gammaMeasure hα hrateM)
  have hMemU : MemLp U 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hU_aem).mp
      (hLawU.map_eq ▸ memLp_id_gammaMeasure hα hrateU)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hp' : 0 < rateM / (1 - ρ) := div_pos hrateM h1ρ
  have hq' : 0 < rateU / (1 - ρ) := div_pos hrateU h1ρ
  have hlint_MU : ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (x.1 * x.2) ∂ν =
      ENNReal.ofReal ((α ^ 2 + α * ρ) / (rateM * rateU)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_j (by fun_prop)]
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas_j.mul (by fun_prop)).aemeasurable]
    have hae_m : (fun m : ℝ => ∫⁻ u, jointPDF α rateM rateU ρ (m, u) * ENNReal.ofReal (m * u))
        =ᵐ[volume] fun m =>
          ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) *
            (gammaPDF ((k : ℝ) + α) (rateM / (1 - ρ)) m * ENNReal.ofReal m) *
            ENNReal.ofReal (((k : ℝ) + α) / (rateU / (1 - ρ))) := by
      filter_upwards [ae_ne_zero_volume] with m hm0
      by_cases hm : 0 < m
      · have hae_u : (fun u : ℝ => jointPDF α rateM rateU ρ (m, u) * ENNReal.ofReal (m * u))
            =ᵐ[volume] fun u =>
              ∑' k : ℕ, ENNReal.ofReal (nbWeight α ρ k) *
                (gammaPDF ((k : ℝ) + α) (rateM / (1 - ρ)) m * ENNReal.ofReal m) *
                (gammaPDF ((k : ℝ) + α) (rateU / (1 - ρ)) u * ENNReal.ofReal u) := by
          filter_upwards [ae_ne_zero_volume] with u hu0
          by_cases hu : 0 < u
          · rw [jointPDF_eq_tsum_of_pos hα hrateM hrateU hρ hρ₁ hm hu, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun k => ?_
            rw [ENNReal.ofReal_mul hm.le]
            ring
          · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu0
            rw [jointPDF]
            simp only [hu, and_false, ↓reduceIte, zero_mul, gammaPDF_of_neg hneg, mul_zero]
            simp
        rw [lintegral_congr_ae hae_u, lintegral_tsum (f := fun k u =>
          ENNReal.ofReal (nbWeight α ρ k) *
            (gammaPDF ((k : ℝ) + α) (rateM / (1 - ρ)) m * ENNReal.ofReal m) *
            (gammaPDF ((k : ℝ) + α) (rateU / (1 - ρ)) u * ENNReal.ofReal u)) (fun k =>
          (((measurable_gammaPDF _ _).mul ENNReal.measurable_ofReal).const_mul _).aemeasurable)]
        refine tsum_congr fun k => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (gammaPDF_lt_top _ _ _).ne ENNReal.ofReal_ne_top))]
        congr 1
        have h1 := lintegral_gammaPDF_mul_rpow (a := (k : ℝ) + α) (b := 1) (r := rateU / (1 - ρ))
          (by positivity) (by positivity) hq'
        simp only [rpow_one] at h1
        rw [h1, Gamma_add_one (by positivity)]
        congr 1
        field_simp [(Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + α)).ne', hq'.ne']
      · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hm) hm0
        have h0 : ∀ u : ℝ, jointPDF α rateM rateU ρ (m, u) * ENNReal.ofReal (m * u) = 0 :=
          fun u => by rw [jointPDF]; simp only [hm, false_and, ↓reduceIte, zero_mul]
        simp [h0, gammaPDF_of_neg hneg]
    simp only [Pi.mul_apply]
    rw [lintegral_congr_ae hae_m, lintegral_tsum (f := fun k m =>
      ENNReal.ofReal (nbWeight α ρ k) *
        (gammaPDF ((k : ℝ) + α) (rateM / (1 - ρ)) m * ENNReal.ofReal m) *
        ENNReal.ofReal (((k : ℝ) + α) / (rateU / (1 - ρ)))) (fun k =>
      ((((measurable_gammaPDF _ _).mul ENNReal.measurable_ofReal).const_mul _).mul_const
        _).aemeasurable)]
    have hterm : ∀ k : ℕ,
        ∫⁻ m, ENNReal.ofReal (nbWeight α ρ k) *
            (gammaPDF ((k : ℝ) + α) (rateM / (1 - ρ)) m * ENNReal.ofReal m) *
            ENNReal.ofReal (((k : ℝ) + α) / (rateU / (1 - ρ))) =
          ENNReal.ofReal ((1 - ρ) ^ 2 / (rateM * rateU)) *
            ENNReal.ofReal (((k : ℝ) + α) ^ 2 * nbWeight α ρ k) := by
      intro k
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h1 := lintegral_gammaPDF_mul_rpow (a := (k : ℝ) + α) (b := 1) (r := rateM / (1 - ρ))
        (by positivity) (by positivity) hp'
      simp only [rpow_one] at h1
      rw [h1, Gamma_add_one (by positivity),
        ← ENNReal.ofReal_mul (nbWeight_nonneg hα hρ.le hρ₁ k),
        ← ENNReal.ofReal_mul (mul_nonneg (nbWeight_nonneg hα hρ.le hρ₁ k) (by positivity)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [(Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + α)).ne',
        h1ρ.ne', hrateM.ne', hrateU.ne']
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, tsum_nbWeight_mul_sq hα hρ.le hρ₁,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [h1ρ.ne', hrateM.ne', hrateU.ne']
  have hint_MU : (∫ ω, M ω * U ω ∂P) = (α ^ 2 + α * ρ) / (rateM * rateU) := by
    have hcomp := hMU.integral_comp (f := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop)
    rw [show (∫ ω, M ω * U ω ∂P) = ∫ x : ℝ × ℝ, x.1 * x.2 ∂ν from hcomp]
    have hnn : 0 ≤ᵐ[ν] fun x : ℝ × ℝ => x.1 * x.2 := by
      filter_upwards [hae_ν] with x hx using mul_nonneg hx.1.le hx.2.le
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (measurable_fst.mul measurable_snd).aestronglyMeasurable, hlint_MU,
      ENNReal.toReal_ofReal (div_nonneg (add_nonneg (sq_nonneg α) (mul_nonneg hα.le hρ.le))
        (mul_nonneg hrateM.le hrateU.le))]
  have hcorr : covariance M U P / Real.sqrt (variance M P * variance U P) = ρ := by
    rw [covariance_eq_sub hMemM hMemU]
    have hmul_eq : (∫ x, (M * U) x ∂P) = (α ^ 2 + α * ρ) / (rateM * rateU) := hint_MU
    rw [hmul_eq, hmeanM, hmeanU, hvarM, hvarU]
    have hsq : Real.sqrt (α / rateM ^ 2 * (α / rateU ^ 2)) = α / (rateM * rateU) := by
      rw [show α / rateM ^ 2 * (α / rateU ^ 2) = (α / (rateM * rateU)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq]
    field_simp [hα.ne', hrateM.ne', hrateU.ne']
    ring
  -- 5. Law of the beta-value ratio `M / (M + U)`
  have hLawRatio : HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b)) P := by
    refine ⟨hM_aem.div (hM_aem.add hU_aem), ?_⟩
    have hmeas_ratio : Measurable (fun x : ℝ × ℝ => x.1 / (x.1 + x.2)) := by fun_prop
    have hmap : P.map (fun ω => M ω / (M ω + U ω)) =
        ν.map (fun x : ℝ × ℝ => x.1 / (x.1 + x.2)) := by
      rw [← hMU.map_eq, AEMeasurable.map_map_of_aemeasurable hmeas_ratio.aemeasurable
        hMU.aemeasurable]
      rfl
    rw [hmap]
    ext s hs
    have hpre_meas : MeasurableSet ((fun x : ℝ × ℝ => x.1 / (x.1 + x.2)) ⁻¹' s) :=
      hmeas_ratio hs
    rw [Measure.map_apply hmeas_ratio hs, withDensity_apply _ hpre_meas, withDensity_apply _ hs]
    -- Step 5a: Fubini + linear substitution `u = m * r`
    have hsub1 : ∫⁻ x in (fun x : ℝ × ℝ => x.1 / (x.1 + x.2)) ⁻¹' s,
        jointPDF α rateM rateU ρ x =
        ∫⁻ r in (fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0,
          ∫⁻ m, ENNReal.ofReal m * jointPDF α rateM rateU ρ (m, m * r) := by
      rw [← lintegral_indicator hpre_meas, Measure.volume_eq_prod,
        lintegral_prod _ (hmeas_j.indicator hpre_meas).aemeasurable]
      have hinner_m : ∀ m : ℝ,
          (∫⁻ u, ((fun x : ℝ × ℝ => x.1 / (x.1 + x.2)) ⁻¹' s).indicator
            (jointPDF α rateM rateU ρ) (m, u)) =
          ∫⁻ r, ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0).indicator
            (fun r => ENNReal.ofReal m * jointPDF α rateM rateU ρ (m, m * r)) r := by
        intro m
        by_cases hm : 0 < m
        · rw [lintegral_comp_mul_left_of_pos hm, ← lintegral_const_mul _ (by measurability)]
          refine lintegral_congr fun r => ?_
          by_cases hr : 0 < r
          · have hratio : m / (m + m * r) = 1 / (1 + r) := by
              have h1r : 1 + r ≠ 0 := by positivity
              field_simp [hm.ne', h1r]
            by_cases hrs : 1 / (1 + r) ∈ s
            · dsimp only [Set.indicator]
              simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
                hr, hratio, hrs, and_true, ↓reduceIte]
            · dsimp only [Set.indicator]
              simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
                hr, hratio, hrs, false_and, ↓reduceIte, mul_zero]
          · have hnot : ¬ (0 < m ∧ 0 < m * r) := fun h => hr (pos_of_mul_pos_right h.2 hm.le)
            dsimp only [Set.indicator, jointPDF]
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
              hr, and_false, ↓reduceIte, hnot]
            split_ifs <;> simp
        · have h0L : ∀ u : ℝ, ((fun x : ℝ × ℝ => x.1 / (x.1 + x.2)) ⁻¹' s).indicator
              (jointPDF α rateM rateU ρ) (m, u) = 0 := fun u => by
            dsimp only [Set.indicator, jointPDF]
            simp only [hm, false_and, ↓reduceIte, ite_self]
          have h0R : ∀ r : ℝ, ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0).indicator
              (fun r => ENNReal.ofReal m * jointPDF α rateM rateU ρ (m, m * r)) r = 0 := fun r => by
            dsimp only [Set.indicator, jointPDF]
            simp only [hm, false_and, ↓reduceIte, mul_zero, ite_self]
          simp only [h0L, h0R, lintegral_zero]
      simp_rw [hinner_m]
      have hmeas_inv : Measurable (fun r : ℝ => 1 / (1 + r)) := by fun_prop
      have hmeas_set : MeasurableSet ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0) :=
        (hmeas_inv hs).inter measurableSet_Ioi
      have hmeas_F : Measurable (fun p : ℝ × ℝ =>
          ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0).indicator
            (fun r => ENNReal.ofReal p.1 * jointPDF α rateM rateU ρ (p.1, p.1 * r)) p.2) := by
        have hEq : (fun p : ℝ × ℝ =>
            ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0).indicator
              (fun r => ENNReal.ofReal p.1 * jointPDF α rateM rateU ρ (p.1, p.1 * r)) p.2) =
            (Prod.snd ⁻¹' ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0)).indicator
              (fun p : ℝ × ℝ =>
                ENNReal.ofReal p.1 * jointPDF α rateM rateU ρ (p.1, p.1 * p.2)) := by
          funext ⟨m, r⟩
          by_cases hr : r ∈ (fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0
          · have hr' : (m, r) ∈ Prod.snd ⁻¹' ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0) := hr
            rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr']
          · have hr' : (m, r) ∉ Prod.snd ⁻¹' ((fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0) := hr
            rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr']
        rw [hEq]
        exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (hmeas_j.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))).indicator
          (hmeas_set.preimage measurable_snd)
      rw [lintegral_lintegral_swap hmeas_F.aemeasurable, ← lintegral_indicator hmeas_set]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ (fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0
      · simp only [Set.indicator_of_mem hr]
      · simp only [Set.indicator_of_notMem hr, lintegral_zero]
    rw [hsub1]
    -- Step 5b: 1D change of variables `r = (1 - b) / b` on `s ∩ Ioo 0 1`
    let φ : ℝ → ℝ := fun b => (1 - b) / b
    have hpre_s : MeasurableSet (s ∩ Ioo 0 1) := hs.inter measurableSet_Ioo
    have himg : φ '' (s ∩ Ioo 0 1) = (fun r : ℝ => 1 / (1 + r)) ⁻¹' s ∩ Ioi 0 := by
      ext r
      simp only [mem_image, mem_inter_iff, mem_Ioo, mem_preimage, mem_Ioi, φ]
      constructor
      · rintro ⟨b, ⟨hbs, hb0, hb1⟩, rfl⟩
        have h1 : 1 / (1 + (1 - b) / b) = b := by field_simp [hb0.ne']; ring
        exact ⟨by rw [h1]; exact hbs, div_pos (sub_pos.mpr hb1) hb0⟩
      · rintro ⟨hrs, hr0⟩
        refine ⟨1 / (1 + r), ⟨hrs, div_pos zero_lt_one (by positivity),
          (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
        field_simp [(show 0 < 1 + r by positivity).ne']
        ring
    have hderiv : ∀ b ∈ s ∩ Ioo 0 1, HasDerivWithinAt φ (-(b ^ 2)⁻¹) (s ∩ Ioo 0 1) b := by
      intro b ⟨_, hb0, _⟩
      have h1 : HasDerivAt (fun x : ℝ => (1 - x) / x) (((0 - 1) * b - (1 - b) * 1) / b ^ 2) b :=
        ((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).div (hasDerivAt_id b) hb0.ne'
      have hsimp : ((0 - 1) * b - (1 - b) * 1) / b ^ 2 = -(b ^ 2)⁻¹ := by
        field_simp [hb0.ne']; ring
      rw [hsimp] at h1
      exact h1.hasDerivWithinAt
    have hinj : InjOn φ (s ∩ Ioo 0 1) := by
      intro b₁ ⟨_, hb₁, _⟩ b₂ ⟨_, hb₂, _⟩ hEq
      simp only [φ] at hEq
      have : (1 - b₁) * b₂ = (1 - b₂) * b₁ := (div_eq_div_iff hb₁.ne' hb₂.ne').mp hEq
      linarith
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hpre_s hderiv hinj
      (fun r => ∫⁻ m, ENNReal.ofReal m * jointPDF α rateM rateU ρ (m, m * r))
    rw [himg] at hcov
    rw [hcov]
    have hzero : ∫⁻ b in s \ Ioo 0 1, ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b) = 0 := by
      rw [setLIntegral_congr_fun (hs.diff measurableSet_Ioo) (g := fun _ => 0)
        (fun b hb => by
          dsimp only [ratioPDFReal]
          have hnot : ¬ (0 < b ∧ b < 1) := hb.2
          simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero])]
      simp
    have hsplit : ∫⁻ b in s, ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b) =
        ∫⁻ b in s ∩ Ioo 0 1, ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b) := by
      rw [← lintegral_inter_add_sdiff (μ := volume) _ s measurableSet_Ioo, hzero, add_zero]
    rw [hsplit]
    refine setLIntegral_congr_fun hpre_s fun b ⟨_, hb0, hb1⟩ => ?_
    have hr : 0 < φ b := div_pos (sub_pos.mpr hb1) hb0
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hb0)),
      lintegral_mul_jointPDF_ratio hα hrateM hrateU hρ hρ₁ hr,
      ← ENNReal.ofReal_mul (by positivity), ratioPDFReal_eq_rates hrateM hrateU hρ₁ ⟨hb0, hb1⟩]
    congr 1
    dsimp only
    set l := rateM * b + rateU * (1 - b)
    set w := b * (1 - b)
    have hl : 0 < l := by positivity
    have hdisc_b : 0 < l ^ 2 - 4 * ρ * rateM * rateU * w := by
      have hsq : 0 ≤ (rateM * b - rateU * (1 - b)) ^ 2 := sq_nonneg _
      have hpos : 0 < 4 * (1 - ρ) * rateM * rateU * w := by positivity
      nlinarith
    have hL_eq : rateM + rateU * φ b = l / b := by
      simp only [φ, l]; field_simp [hb0.ne']
    have hdisc_eq : (rateM + rateU * φ b) ^ 2 - 4 * ρ * rateM * rateU * φ b =
        (l ^ 2 - 4 * ρ * rateM * rateU * w) / b ^ 2 := by
      rw [hL_eq]; simp only [φ, w]; field_simp [hb0.ne']
    have hr_pow : φ b ^ (α - 1) = (1 - b) ^ (α - 1) / b ^ (α - 1) :=
      div_rpow (sub_nonneg.mpr hb1.le) hb0.le (α - 1)
    have hdisc_pow : ((l ^ 2 - 4 * ρ * rateM * rateU * w) / b ^ 2) ^ (α + 1 / 2) =
        (l ^ 2 - 4 * ρ * rateM * rateU * w) ^ (α + 1 / 2) / b ^ (2 * α + 1) := by
      rw [div_rpow hdisc_b.le (sq_nonneg b), ← rpow_natCast b 2, ← rpow_mul hb0.le]
      congr 2; ring
    have hb_cancel : (b ^ 2)⁻¹ * (1 / b ^ (α - 1)) * (1 / b) * b ^ (2 * α + 1) = b ^ (α - 1) := by
      have h1 : b ^ (2 * α + 1) = b ^ (α - 1) * (b ^ 2 * b ^ (α - 1) * b) := by
        rw [show b ^ 2 * b ^ (α - 1) * b = b ^ (2 : ℝ) * b ^ (α - 1) * b ^ (1 : ℝ) by
          rw [rpow_two, rpow_one], ← rpow_add hb0, ← rpow_add hb0, ← rpow_add hb0]
        congr 1; ring
      rw [h1]
      field_simp [hb0.ne', (rpow_pos_of_pos hb0 (α - 1)).ne']
    rw [hdisc_eq, hL_eq, hr_pow, hdisc_pow,
      show (b * (1 - b)) ^ (α - 1) = b ^ (α - 1) * (1 - b) ^ (α - 1) from
        mul_rpow hb0.le (sub_nonneg.mpr hb1.le)]
    calc
      (b ^ 2)⁻¹ * (Gamma (2 * α) / Gamma α ^ 2 * (rateM * rateU) ^ α * (1 - ρ) ^ α *
          ((1 - b) ^ (α - 1) / b ^ (α - 1)) * (l / b) /
          ((l ^ 2 - 4 * ρ * rateM * rateU * w) ^ (α + 1 / 2) / b ^ (2 * α + 1)))
        = Gamma (2 * α) / Gamma α ^ 2 * (rateM * rateU) ^ α * (1 - ρ) ^ α *
          ((b ^ 2)⁻¹ * (1 / b ^ (α - 1)) * (1 / b) * b ^ (2 * α + 1)) *
          (1 - b) ^ (α - 1) * l / (l ^ 2 - 4 * ρ * rateM * rateU * w) ^ (α + 1 / 2) := by
            field_simp [hb0.ne', (rpow_pos_of_pos hb0 (α - 1)).ne',
              (rpow_pos_of_pos hb0 (2 * α + 1)).ne', (rpow_pos_of_pos hdisc_b _).ne']
      _ = _ := by rw [hb_cancel]; ring
  -- 6. Rate ratio `rateM / rateU = E[U] / E[M]`
  have hrateRatio : rateM / rateU = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P) := by
    rw [hmeanU, hmeanM]
    field_simp [hα.ne', hrateM.ne', hrateU.ne']
  exact ⟨hae_pos, hLawM, hLawU, hcorr, hLawRatio, hrateRatio⟩

end WantedExt.Biology.WicksellKibbleBetaValueWanted
