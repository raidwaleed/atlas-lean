/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fraunhofer diffraction by two finite-width slits -/

open Filter MeasureTheory
open scoped Topology

namespace WantedExt.Physics

private lemma intervalIntegral_cexp_neg_I_mul (c x₀ a : ℝ) :
    ∫ y in (x₀ - a / 2)..(x₀ + a / 2), Complex.exp (-Complex.I * ((c * y : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((c * x₀ : ℝ) : ℂ)) * ((a * Real.sinc (c * a / 2) : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, zero_div, Real.sinc_zero,
      one_mul]
    push_cast
    ring
  · let F : ℝ → ℂ := fun y =>
      (Complex.I / (c : ℂ)) * Complex.exp (-Complex.I * ((c * y : ℝ) : ℂ))
    have hderiv : ∀ y : ℝ, HasDerivAt F (Complex.exp (-Complex.I * ((c * y : ℝ) : ℂ))) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => -Complex.I * ((c * t : ℝ) : ℂ))
          (-Complex.I * (c : ℂ)) y := by
        have hlin : HasDerivAt (fun t : ℝ => ((c * t : ℝ) : ℂ)) (c : ℂ) y := by
          simpa using (((hasDerivAt_id y).const_mul c).ofReal_comp)
        simpa using hlin.const_mul (-Complex.I)
      have hexp := h1.cexp
      have hmul := hexp.const_mul (Complex.I / (c : ℂ))
      convert hmul using 1
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      field_simp [hcC]
      simp [Complex.I_sq]
    have hint : IntervalIntegrable
        (fun y : ℝ => Complex.exp (-Complex.I * ((c * y : ℝ) : ℂ))) volume
        (x₀ - a / 2) (x₀ + a / 2) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) hint]
    simp only [F]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hsplit1 : -Complex.I * ((c * (x₀ + a / 2) : ℝ) : ℂ) =
        -Complex.I * ((c * x₀ : ℝ) : ℂ) + (-Complex.I * ((c * a / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    have hsplit2 : -Complex.I * ((c * (x₀ - a / 2) : ℝ) : ℂ) =
        -Complex.I * ((c * x₀ : ℝ) : ℂ) + (Complex.I * ((c * a / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hsplit1, hsplit2, Complex.exp_add, Complex.exp_add]
    have hsin : Complex.exp (-Complex.I * ((c * a / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((c * a / 2 : ℝ) : ℂ)) =
        -2 * Complex.I * (Real.sin (c * a / 2) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : ((c * a / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((c * a / 2 : ℝ) : ℂ) := by ring
      have h2 : -((c * a / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((c * a / 2 : ℝ) : ℂ) := by ring
      rw [h1, h2]
      field_simp [Complex.I_ne_zero]
      simp [Complex.I_sq]
    calc
      Complex.I / ↑c * (Complex.exp (-Complex.I * ↑(c * x₀)) *
            Complex.exp (-Complex.I * ↑(c * a / 2))) -
          Complex.I / ↑c * (Complex.exp (-Complex.I * ↑(c * x₀)) *
            Complex.exp (Complex.I * ↑(c * a / 2)))
          = Complex.exp (-Complex.I * ↑(c * x₀)) *
              (Complex.I / ↑c * (Complex.exp (-Complex.I * ↑(c * a / 2)) -
                Complex.exp (Complex.I * ↑(c * a / 2)))) := by ring
      _ = Complex.exp (-Complex.I * ↑(c * x₀)) *
            (Complex.I / ↑c * (-2 * Complex.I * (Real.sin (c * a / 2) : ℂ))) := by rw [hsin]
      _ = Complex.exp (-Complex.I * ↑(c * x₀)) * ((a * Real.sinc (c * a / 2) : ℝ) : ℂ) := by
            congr 1
            by_cases ha : a = 0
            · subst ha
              simp
            · have hca0 : c * a / 2 ≠ 0 := by
                intro h0
                have : c * a = 0 := by linarith
                exact ha ((mul_eq_zero.mp this).resolve_left hc)
              rw [Real.sinc_of_ne_zero hca0]
              have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
              push_cast
              field_simp [hcC, haC]
              simp [Complex.I_sq]

private lemma sinc_eq_zero_iff (x : ℝ) :
    Real.sinc x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ x = (n : ℝ) * Real.pi := by
  by_cases hx : x = 0
  · subst hx
    simp only [Real.sinc_zero, one_ne_zero, false_iff, not_exists, not_and]
    intro n hn h0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have : (n : ℝ) = 0 := (mul_eq_zero.mp h0.symm).resolve_right hpi
    exact hn (Int.cast_eq_zero.mp this)
  · rw [Real.sinc_of_ne_zero hx, div_eq_zero_iff, or_iff_left hx, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_, rfl⟩
      intro hn
      subst hn
      simp at hx
    · rintro ⟨n, _, rfl⟩
      exact ⟨n, rfl⟩

private lemma cos_sq_eq_one_iff (x : ℝ) :
    Real.cos x ^ 2 = 1 ↔ ∃ m : ℤ, x = (m : ℝ) * Real.pi := by
  have h : Real.cos x ^ 2 = 1 ↔ Real.sin x = 0 := by
    constructor
    · intro hc
      have hsq : Real.sin x ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq x]
      exact sq_eq_zero_iff.mp hsq
    · intro hs
      linarith [Real.sin_sq_add_cos_sq x, show Real.sin x ^ 2 = 0 by simp [hs]]
  rw [h, Real.sin_eq_zero_iff]
  exact exists_congr fun _ => eq_comm

private lemma hasDerivAt_sinc_of_ne_zero {x : ℝ} (hx0 : x ≠ 0) :
    HasDerivAt Real.sinc ((x * Real.cos x - Real.sin x) / x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin t / t)
      ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0
  have hev : (fun t : ℝ => Real.sin t / t) =ᶠ[𝓝 x] Real.sinc := by
    filter_upwards [eventually_ne_nhds hx0] with t ht
    exact (Real.sinc_of_ne_zero ht).symm
  have h2 := h1.congr_of_eventuallyEq hev.symm
  convert h2 using 1
  ring

private lemma mul_deriv_sinc_sq_neg {x : ℝ} (hx0 : x ≠ 0) (hxpi : |x| < Real.pi) :
    x * deriv (fun t : ℝ => Real.sinc t ^ 2) x < 0 := by
  have hsinc_d := hasDerivAt_sinc_of_ne_zero hx0
  have hsq_d : HasDerivAt (fun t : ℝ => Real.sinc t ^ 2)
      (2 * Real.sinc x * ((x * Real.cos x - Real.sin x) / x ^ 2)) x := by
    have hp := hsinc_d.pow 2
    change HasDerivAt (fun t : ℝ => Real.sinc t ^ 2) _ x at hp
    simpa [pow_one] using hp
  rw [hsq_d.deriv]
  have hg : ∀ t : ℝ, 0 < t → t < Real.pi → t * Real.cos t < Real.sin t := by
    intro t ht0 htpi
    let g : ℝ → ℝ := fun u => Real.sin u - u * Real.cos u
    have hgderiv : ∀ u : ℝ, HasDerivAt g (u * Real.sin u) u := by
      intro u
      have h1 := Real.hasDerivAt_sin u
      have h2 := (hasDerivAt_id u).mul (Real.hasDerivAt_cos u)
      have hsub := h1.sub h2
      change HasDerivAt g _ u at hsub
      convert hsub using 1
      simp only [id]
      ring
    have hmono : StrictMonoOn g (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u _ => (hgderiv u).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hgderiv u).deriv]
        exact mul_pos hu.1 (Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans htpi))
    have hgt : g 0 < g t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
    simp only [g, Real.sin_zero, zero_mul, sub_zero] at hgt
    linarith
  have hpos_sinc : 0 < Real.sinc x := by
    rw [Real.sinc_of_ne_zero hx0]
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have h1 : 0 < -x := by linarith
      have h2 : -x < Real.pi := by linarith [abs_lt.mp hxpi]
      have hsin : Real.sin x < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi h1 h2
        rw [Real.sin_neg] at this
        linarith
      exact div_pos_of_neg_of_neg hsin hneg
    · exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hxpi).2) hpos
  have hnum : x * (x * Real.cos x - Real.sin x) < 0 := by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have h1 : 0 < -x := by linarith
      have h2 : -x < Real.pi := by linarith [abs_lt.mp hxpi]
      have hlt := hg (-x) h1 h2
      rw [Real.cos_neg, Real.sin_neg] at hlt
      nlinarith
    · have hlt := hg x hpos (abs_lt.mp hxpi).2
      nlinarith
  have hring : x * (2 * Real.sinc x * ((x * Real.cos x - Real.sin x) / x ^ 2)) =
      (2 * Real.sinc x / x ^ 2) * (x * (x * Real.cos x - Real.sin x)) := by
    field_simp [hx0]
  rw [hring]
  exact mul_neg_of_pos_of_neg (by positivity) hnum

/-- In the scalar Fraunhofer model, two slits of width `a > 0`, centred at `±d/2` with
`d ≥ a`, are illuminated uniformly, coherently and normally at wavelength `λ > 0`.
The aperture integral has amplitude `2a sinc(β) cos(δ/2)`, with
`β = π a sin θ / λ` and `δ = 2π d sin θ / λ`. Its normalised squared norm is the
single-slit envelope times the two-source fringe factor, including at the origin.

The conclusions record the zeros, fringe orders and their intensities, accessible and missing
orders, and the finite central-lobe order count. Angular extrema are stated on
`(-π/2, π/2)`: grazing incidence is excluded because `cos θ = 0` there. At every noncentral
fringe maximum inside the central envelope lobe, the envelope derivative is nonzero and points
toward the centre; a larger local maximum exists in the inward half of that fringe. Outside
the central lobe, a coincident envelope critical point is also a critical point of the intensity.

For a screen at distance `L > 0`, `sin(arctan(y/L)) / (y/L) → 1` as `y → 0`, and the
paraxial fringe orders have spacing `λ L / d`. This limit specifies the small-angle substitution;
the spacing equality concerns the substituted model. No numerical tolerance is assigned to the
source's qualitative small-angle or far-field estimates.

The aperture model neglects polarisation, edge fields and the obliquity factor. Its physical
use requires the Fraunhofer regime `L ≫ (d+a)^2/λ`; neglecting edge fields is appropriate for
`a ≫ λ`, and omitting obliquity is appropriate at small angles. These are modelling limitations,
not a deduction from Maxwell's equations. Finite incoherent sources or limited temporal coherence
can reduce contrast; the integral here assumes ideal coherence.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
New Millennium Edition (Basic Books, 2010), Vol. I, §§30-1, 30-6 and 29-5,
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_29.html; T. Young, *Experiments and calculations
relative to physical optics*, Philosophical Transactions 94 (1804), 1–16,
doi:10.1098/rstl.1804.0001. -/
public theorem twoSlit_fraunhofer_pattern {lam a d : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hd : a ≤ d) :
    let k := PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber lam
    let apertures : Set ℝ :=
      Set.Icc (-d / 2 - a / 2) (-d / 2 + a / 2) ∪
        Set.Icc (d / 2 - a / 2) (d / 2 + a / 2)
    let A : ℝ → ℂ := fun θ =>
      ∫ y in apertures, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))
    let β : ℝ → ℝ := fun θ => Real.pi * a * Real.sin θ / lam
    let δ : ℝ → ℝ := fun θ => 2 * Real.pi * d * Real.sin θ / lam
    let E : ℝ → ℝ := fun θ => Real.sinc (β θ) ^ 2
    let G : ℝ → ℝ := fun θ => Real.cos (δ θ / 2) ^ 2
    let F : ℝ → ℝ := fun θ => ‖A θ‖ ^ 2 / (2 * a) ^ 2
    let angles := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
    let interior := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let centralOrders : Set ℤ := {m | ∃ θ ∈ angles,
      d * Real.sin θ = (m : ℝ) * lam ∧ |a * Real.sin θ| < lam}
    (∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ)))
      apertures) ∧
    (∀ θ : ℝ, A θ = ((2 * a * Real.sinc (β θ) * Real.cos (δ θ / 2) : ℝ) : ℂ)) ∧
    (∀ θ : ℝ, F θ = E θ * G θ) ∧
    F 0 = 1 ∧
    (∀ θ : ℝ, 0 ≤ F θ ∧ F θ ≤ F 0) ∧
    (∀ θ : ℝ, F θ = 0 ↔
      (∃ n : ℤ, n ≠ 0 ∧ a * Real.sin θ = (n : ℝ) * lam) ∨
      (∃ m : ℤ, d * Real.sin θ = ((m : ℝ) + 1 / 2) * lam)) ∧
    (∀ θ : ℝ, G θ = 1 ↔ ∃ m : ℤ, d * Real.sin θ = (m : ℝ) * lam) ∧
    (∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam →
      F θ = Real.sinc (Real.pi * (m : ℝ) * a / d) ^ 2) ∧
    (∀ m : ℤ, (∃ θ ∈ angles, d * Real.sin θ = (m : ℝ) * lam) ↔
      |(m : ℝ)| * lam ≤ d) ∧
    (∀ (θ : ℝ) (m : ℤ), m ≠ 0 → d * Real.sin θ = (m : ℝ) * lam →
      (F θ = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ (m : ℝ) * a / d = (n : ℝ))) ∧
    (∀ m : ℤ, m ∈ centralOrders ↔ |(m : ℝ)| < d / a ∧ |(m : ℝ)| * lam ≤ d) ∧
    centralOrders.Finite ∧
    (lam ≤ a →
      (∀ m : ℤ, |(m : ℝ)| < d / a → |(m : ℝ)| * lam ≤ d) ∧
      (centralOrders.ncard : ℤ) = 2 * ⌈d / a⌉ - 1) ∧
    IsLocalMax F 0 ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      |a * Real.sin θ| < lam → (IsLocalMax F θ ↔ m = 0)) ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → m ≠ 0 →
      d * Real.sin θ = (m : ℝ) * lam → |a * Real.sin θ| < lam →
      deriv F θ = deriv E θ ∧ θ * deriv E θ < 0 ∧
      ∃ φ ∈ interior, θ * φ > 0 ∧ |φ| < |θ| ∧
        |Real.sin φ - Real.sin θ| < lam / (2 * d) ∧
        IsLocalMax F φ ∧ F θ < F φ) ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      lam ≤ |a * Real.sin θ| → deriv E θ = 0 → deriv F θ = 0) ∧
    ∀ L : ℝ, 0 < L →
      Tendsto (fun y : ℝ => Real.sin (Real.arctan (y / L)) / (y / L))
        (𝓝[≠] 0) (𝓝 1) ∧
      (∀ m : ℤ,
        d * (((m : ℝ) * lam * L / d) / L) = (m : ℝ) * lam ∧
        ((m + 1 : ℤ) : ℝ) * lam * L / d - (m : ℝ) * lam * L / d = lam * L / d) ∧
      (∀ y : ℝ, Real.cos (Real.pi * d * (y / L) / lam) ^ 2 = 1 ↔
        ∃ m : ℤ, y = (m : ℝ) * lam * L / d) := by
  intro k apertures A β δ E G F angles interior centralOrders
  have hd_pos : 0 < d := ha.trans_le hd
  have hk_eq : k = 2 * Real.pi / lam := rfl
  let I₁ : Set ℝ := Set.Icc (-d / 2 - a / 2) (-d / 2 + a / 2)
  let I₂ : Set ℝ := Set.Icc (d / 2 - a / 2) (d / 2 + a / 2)
  have hcont_integrand : ∀ θ : ℝ,
      Continuous (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) :=
    fun θ => Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)))
  have hint_I₁ : ∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) I₁ :=
    fun θ => (hcont_integrand θ).continuousOn.integrableOn_Icc
  have hint_I₂ : ∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) I₂ :=
    fun θ => (hcont_integrand θ).continuousOn.integrableOn_Icc
  have hint_ap : ∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) apertures :=
    fun θ => (hint_I₁ θ).union (hint_I₂ θ)
  have hA : ∀ θ : ℝ, A θ = ((2 * a * Real.sinc (β θ) * Real.cos (δ θ / 2) : ℝ) : ℂ) := by
    intro θ
    let J₁ : Set ℝ := Set.Ioo (-d / 2 - a / 2) (-d / 2 + a / 2)
    let J₂ : Set ℝ := Set.Ioo (d / 2 - a / 2) (d / 2 + a / 2)
    have hdisj : Disjoint J₁ J₂ := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      simp only [Set.mem_Ioo, J₁, J₂] at hy1 hy2
      linarith
    have hae1 : (J₁ : Set ℝ) =ᵐ[volume] I₁ := MeasureTheory.Ioo_ae_eq_Icc
    have hae2 : (J₂ : Set ℝ) =ᵐ[volume] I₂ := MeasureTheory.Ioo_ae_eq_Icc
    have hae_u : (J₁ ∪ J₂ : Set ℝ) =ᵐ[volume] apertures := hae1.union hae2
    have hunion : A θ =
        (∫ y in I₁, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) +
        (∫ y in I₂, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) := by
      have h1 : A θ = ∫ y in J₁ ∪ J₂,
          Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ)) :=
        (MeasureTheory.setIntegral_congr_set hae_u).symm
      rw [h1, MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
        ((hint_I₁ θ).congr_set_ae hae1) ((hint_I₂ θ).congr_set_ae hae2),
        MeasureTheory.setIntegral_congr_set hae1, MeasureTheory.setIntegral_congr_set hae2]
    rw [hunion]
    have hfun : (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) =
        fun y : ℝ => Complex.exp (-Complex.I * (((k * Real.sin θ) * y : ℝ) : ℂ)) := by
      funext y; congr 3; ring
    rw [hfun,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -d / 2 - a / 2 ≤ -d / 2 + a / 2),
      ← intervalIntegral.integral_of_le (by linarith : d / 2 - a / 2 ≤ d / 2 + a / 2),
      intervalIntegral_cexp_neg_I_mul, intervalIntegral_cexp_neg_I_mul]
    have hβ_eq : k * Real.sin θ * a / 2 = β θ := by
      simp only [hk_eq, β]; field_simp [hlam.ne']
    have hδ_eq : k * Real.sin θ * (d / 2) = δ θ / 2 := by
      simp only [hk_eq, δ]; field_simp [hlam.ne']
    have hδ_neg : k * Real.sin θ * (-d / 2) = -(δ θ / 2) := by
      rw [← hδ_eq]; ring
    rw [hβ_eq, hδ_eq, hδ_neg]
    have hcos : Complex.exp (-Complex.I * ((-(δ θ / 2) : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((δ θ / 2 : ℝ) : ℂ)) =
        2 * (Real.cos (δ θ / 2) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : ((δ θ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((-(δ θ / 2) : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : -((δ θ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((δ θ / 2 : ℝ) : ℂ) := by
        ring
      rw [h1, h2]
      ring
    calc
      Complex.exp (-Complex.I * ↑(-(δ θ / 2))) * ↑(a * Real.sinc (β θ)) +
          Complex.exp (-Complex.I * ↑(δ θ / 2)) * ↑(a * Real.sinc (β θ))
          = (Complex.exp (-Complex.I * ↑(-(δ θ / 2))) +
              Complex.exp (-Complex.I * ↑(δ θ / 2))) * ↑(a * Real.sinc (β θ)) := by ring
      _ = 2 * (Real.cos (δ θ / 2) : ℂ) * ↑(a * Real.sinc (β θ)) := by rw [hcos]
      _ = ((2 * a * Real.sinc (β θ) * Real.cos (δ θ / 2) : ℝ) : ℂ) := by push_cast; ring
  have hF_eq : ∀ θ : ℝ, F θ = E θ * G θ := by
    intro θ
    simp only [F, hA θ, Complex.norm_real, Real.norm_eq_abs, sq_abs, E, G]
    have h2a : (2 * a) ^ 2 ≠ 0 := by positivity
    field_simp [h2a]
  have hF0 : F 0 = 1 := by
    simp [hF_eq, E, G, β, δ]
  have hF_bounds : ∀ θ : ℝ, 0 ≤ F θ ∧ F θ ≤ F 0 := by
    intro θ
    rw [hF_eq, hF0]
    refine ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    have hE1 : E θ ≤ 1 := by
      have h1 : |Real.sinc (β θ)| ≤ 1 := Real.abs_sinc_le_one (β θ)
      have h2 : Real.sinc (β θ) ^ 2 ≤ 1 ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      simpa [E] using h2
    have hG1 : G θ ≤ 1 := Real.cos_sq_le_one (δ θ / 2)
    nlinarith [sq_nonneg (Real.sinc (β θ)), sq_nonneg (Real.cos (δ θ / 2))]
  have hF_zero : ∀ θ : ℝ, F θ = 0 ↔
      (∃ n : ℤ, n ≠ 0 ∧ a * Real.sin θ = (n : ℝ) * lam) ∨
      (∃ m : ℤ, d * Real.sin θ = ((m : ℝ) + 1 / 2) * lam) := by
    intro θ
    rw [hF_eq, mul_eq_zero]
    simp only [E, G, sq_eq_zero_iff, sinc_eq_zero_iff, Real.cos_eq_zero_iff]
    constructor
    · rintro (⟨n, hn, hβn⟩ | ⟨m, hδm⟩)
      · left
        refine ⟨n, hn, ?_⟩
        simp only [β] at hβn
        have := congrArg (fun t => t * lam / Real.pi) hβn
        field_simp [hlam.ne', Real.pi_ne_zero] at this
        linarith
      · right
        refine ⟨m, ?_⟩
        simp only [δ] at hδm
        have := congrArg (fun t => t * lam / Real.pi) hδm
        field_simp [hlam.ne', Real.pi_ne_zero] at this
        linarith
    · rintro (⟨n, hn, han⟩ | ⟨m, hdm⟩)
      · left
        refine ⟨n, hn, ?_⟩
        simp only [β]
        rw [show Real.pi * a * Real.sin θ = Real.pi * (a * Real.sin θ) by ring, han]
        field_simp [hlam.ne']
      · right
        refine ⟨m, ?_⟩
        simp only [δ]
        rw [show 2 * Real.pi * d * Real.sin θ = 2 * Real.pi * (d * Real.sin θ) by ring, hdm]
        field_simp [hlam.ne']
  have hG_one : ∀ θ : ℝ, G θ = 1 ↔ ∃ m : ℤ, d * Real.sin θ = (m : ℝ) * lam := by
    intro θ
    simp only [G, cos_sq_eq_one_iff, δ]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have := congrArg (fun t => t * lam / Real.pi) hm
      field_simp [hlam.ne', Real.pi_ne_zero] at this
      linarith
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [show 2 * Real.pi * d * Real.sin θ = 2 * Real.pi * (d * Real.sin θ) by ring, hm]
      field_simp [hlam.ne']
  have hF_order : ∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam →
      F θ = Real.sinc (Real.pi * (m : ℝ) * a / d) ^ 2 := by
    intro θ m hm
    have hG1 : G θ = 1 := (hG_one θ).mpr ⟨m, hm⟩
    have hsin : Real.sin θ = (m : ℝ) * lam / d := by
      rw [eq_div_iff hd_pos.ne']
      linarith
    rw [hF_eq, hG1, mul_one]
    simp only [E, β, hsin]
    congr 2
    field_simp [hlam.ne', hd_pos.ne']
  have hacc : ∀ m : ℤ, (∃ θ ∈ angles, d * Real.sin θ = (m : ℝ) * lam) ↔
      |(m : ℝ)| * lam ≤ d := by
    intro m
    constructor
    · rintro ⟨θ, _, hm⟩
      have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have h2 : |d * Real.sin θ| = |(m : ℝ) * lam| := congrArg abs hm
      rw [abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos hlam] at h2
      nlinarith
    · intro hle
      have habs : |(m : ℝ) * lam / d| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hd_pos, div_le_one hd_pos]
        exact hle
      refine ⟨Real.arcsin ((m : ℝ) * lam / d),
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, ?_⟩
      rw [Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2]
      field_simp [hd_pos.ne']
  have hmiss : ∀ (θ : ℝ) (m : ℤ), m ≠ 0 → d * Real.sin θ = (m : ℝ) * lam →
      (F θ = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ (m : ℝ) * a / d = (n : ℝ)) := by
    intro θ m _ hm
    rw [hF_order θ m hm, sq_eq_zero_iff, sinc_eq_zero_iff]
    constructor
    · rintro ⟨n, hn, hEq⟩
      refine ⟨n, hn, ?_⟩
      have := congrArg (fun t => t / Real.pi) hEq
      field_simp [Real.pi_ne_zero, hd_pos.ne'] at this ⊢
      linarith
    · rintro ⟨n, hn, hEq⟩
      refine ⟨n, hn, ?_⟩
      rw [show Real.pi * (m : ℝ) * a / d = Real.pi * ((m : ℝ) * a / d) by ring, hEq]
      ring
  have hcentral_mem : ∀ m : ℤ, m ∈ centralOrders ↔ |(m : ℝ)| < d / a ∧ |(m : ℝ)| * lam ≤ d := by
    intro m
    simp only [centralOrders, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨θ, hθ, hm, ha_lt⟩
      have hle : |(m : ℝ)| * lam ≤ d := (hacc m).mp ⟨θ, hθ, hm⟩
      have hsin : Real.sin θ = (m : ℝ) * lam / d := by
        rw [eq_div_iff hd_pos.ne']; linarith
      rw [hsin, abs_mul, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hlam,
        abs_of_pos hd_pos] at ha_lt
      have hlt : |(m : ℝ)| < d / a := by
        rw [lt_div_iff₀ ha]
        rw [mul_div_assoc', div_lt_iff₀ hd_pos] at ha_lt
        nlinarith
      exact ⟨hlt, hle⟩
    · rintro ⟨hlt, hle⟩
      obtain ⟨θ, hθ, hm⟩ := (hacc m).mpr hle
      refine ⟨θ, hθ, hm, ?_⟩
      have hsin : Real.sin θ = (m : ℝ) * lam / d := by
        rw [eq_div_iff hd_pos.ne']; linarith
      rw [hsin, abs_mul, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hlam, abs_of_pos hd_pos]
      rw [lt_div_iff₀ ha] at hlt
      rw [mul_div_assoc', div_lt_iff₀ hd_pos]
      nlinarith
  have hcentral_fin : centralOrders.Finite := by
    refine (Set.finite_Icc (-(⌈d / a⌉ : ℤ)) ⌈d / a⌉).subset fun m hm => ?_
    have hlt := ((hcentral_mem m).mp hm).1
    have h1 : (m : ℝ) < (⌈d / a⌉ : ℝ) := (le_abs_self _).trans_lt (hlt.trans_le (Int.le_ceil _))
    have h2 : -(⌈d / a⌉ : ℝ) < (m : ℝ) := by
      have : -(m : ℝ) < (⌈d / a⌉ : ℝ) :=
        (neg_le_abs _).trans_lt (hlt.trans_le (Int.le_ceil _))
      linarith
    exact ⟨le_of_lt (by exact_mod_cast h2), le_of_lt (by exact_mod_cast h1)⟩
  have hcentral_card : lam ≤ a →
      (∀ m : ℤ, |(m : ℝ)| < d / a → |(m : ℝ)| * lam ≤ d) ∧
      (centralOrders.ncard : ℤ) = 2 * ⌈d / a⌉ - 1 := by
    intro hlam_le
    have hdom : ∀ m : ℤ, |(m : ℝ)| < d / a → |(m : ℝ)| * lam ≤ d := by
      intro m hlt
      have h1 : |(m : ℝ)| * a < d := (lt_div_iff₀ ha).mp hlt
      have h2 : |(m : ℝ)| * lam ≤ |(m : ℝ)| * a :=
        mul_le_mul_of_nonneg_left hlam_le (abs_nonneg _)
      linarith
    refine ⟨hdom, ?_⟩
    let K : ℤ := ⌈d / a⌉ - 1
    have hK0 : 0 ≤ K := by
      have h1 : (1 : ℝ) ≤ d / a := (one_le_div ha).mpr hd
      have h2 : (1 : ℤ) ≤ ⌈d / a⌉ := Int.le_ceil_iff.mpr (by norm_num; linarith)
      omega
    have hset : centralOrders = (Finset.Icc (-K) K : Set ℤ) := by
      ext m
      rw [hcentral_mem]
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · rintro ⟨hlt, _⟩
        have hlt1 : (m : ℝ) < d / a := (le_abs_self _).trans_lt hlt
        have hlt2 : -(m : ℝ) < d / a := (neg_le_abs _).trans_lt hlt
        have hm1 : m < ⌈d / a⌉ := Int.lt_ceil.mpr hlt1
        have hm2 : -m < ⌈d / a⌉ := Int.lt_ceil.mpr (by exact_mod_cast hlt2)
        omega
      · rintro ⟨h1, h2⟩
        have hm1 : m < ⌈d / a⌉ := by omega
        have hm2 : -m < ⌈d / a⌉ := by omega
        have hlt1 : (m : ℝ) < d / a := Int.lt_ceil.mp hm1
        have hlt2 : -(m : ℝ) < d / a := by exact_mod_cast Int.lt_ceil.mp hm2
        have habs : |(m : ℝ)| < d / a := abs_lt.mpr ⟨by linarith, hlt1⟩
        exact ⟨habs, hdom m habs⟩
    rw [hset, Set.ncard_coe_finset, Int.card_Icc]
    have hnn : 0 ≤ K + 1 - -K := by omega
    rw [Int.toNat_of_nonneg hnn]
    omega
  have hmax0 : IsLocalMax F 0 :=
    Filter.Eventually.of_forall fun θ => (hF_bounds θ).2
  have hderiv_G_zero : ∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam →
      HasDerivAt G 0 θ := by
    intro θ m hm
    have hδ_d : HasDerivAt (fun t => δ t / 2) (Real.pi * d * Real.cos θ / lam) θ := by
      have h1 : HasDerivAt (fun t => 2 * Real.pi * d * Real.sin t / lam / 2)
          (2 * Real.pi * d * Real.cos θ / lam / 2) θ :=
        (((Real.hasDerivAt_sin θ).const_mul (2 * Real.pi * d)).div_const lam).div_const 2
      convert h1 using 1
      ring
    have hcos_d := (Real.hasDerivAt_cos (δ θ / 2)).comp θ hδ_d
    have hsq_d := hcos_d.pow 2
    have hsin0 : Real.sin (δ θ / 2) = 0 := by
      have hδm : δ θ / 2 = (m : ℝ) * Real.pi := by
        simp only [δ]
        rw [show 2 * Real.pi * d * Real.sin θ = 2 * Real.pi * (d * Real.sin θ) by ring, hm]
        field_simp [hlam.ne']
      rw [hδm, Real.sin_int_mul_pi]
    have hsq_d : HasDerivAt G 0 θ := by
      have hp := hcos_d.pow 2
      change HasDerivAt G _ θ at hp
      convert hp using 1
      simp [hsin0]
    exact hsq_d
  have hdiff_E : ∀ θ : ℝ, β θ ≠ 0 → DifferentiableAt ℝ E θ := by
    intro θ hβne
    have hβ_d : DifferentiableAt ℝ β θ :=
      ((Real.differentiableAt_sin).const_mul (Real.pi * a)).div_const lam
    have hsq : DifferentiableAt ℝ (fun t : ℝ => Real.sinc t ^ 2) (β θ) :=
      (hasDerivAt_sinc_of_ne_zero hβne).differentiableAt.pow 2
    exact hsq.comp θ hβ_d
  have hderiv_F_eq : ∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam → β θ ≠ 0 →
      deriv F θ = deriv E θ := by
    intro θ m hm hβne
    have hF_fun : F = fun t => E t * G t := funext hF_eq
    rw [hF_fun]
    have hE_d : HasDerivAt E (deriv E θ) θ := (hdiff_E θ hβne).hasDerivAt
    have hG_d : HasDerivAt G 0 θ := hderiv_G_zero θ m hm
    have hG1 : G θ = 1 := (hG_one θ).mpr ⟨m, hm⟩
    have hmul := hE_d.mul hG_d
    change HasDerivAt (fun t => E t * G t) _ θ at hmul
    rw [hmul.deriv, hG1, mul_one, mul_zero, add_zero]
  have hnoncentral : ∀ (θ : ℝ) (m : ℤ), θ ∈ interior → m ≠ 0 →
      d * Real.sin θ = (m : ℝ) * lam → |a * Real.sin θ| < lam →
      deriv F θ = deriv E θ ∧ θ * deriv E θ < 0 ∧
      ∃ φ ∈ interior, θ * φ > 0 ∧ |φ| < |θ| ∧
        |Real.sin φ - Real.sin θ| < lam / (2 * d) ∧
        IsLocalMax F φ ∧ F θ < F φ := by
    intro θ m hθ hm0 hm hcent
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro hs
      rw [hs, mul_zero] at hm
      have : (m : ℝ) = 0 := (mul_eq_zero.mp hm.symm).resolve_right hlam.ne'
      exact hm0 (Int.cast_eq_zero.mp this)
    have hβ_ne : β θ ≠ 0 := by
      simp only [β]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne') hsin_ne) hlam.ne'
    have hderiv_eq : deriv F θ = deriv E θ := hderiv_F_eq θ m hm hβ_ne
    have hβ_pi : |β θ| < Real.pi := by
      simp only [β]
      rw [show Real.pi * a * Real.sin θ / lam = Real.pi * (a * Real.sin θ) / lam by ring,
        abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hlam, div_lt_iff₀ hlam]
      nlinarith [Real.pi_pos]
    have hβ_d : HasDerivAt β (Real.pi * a * Real.cos θ / lam) θ := by
      simpa [β] using ((Real.hasDerivAt_sin θ).const_mul (Real.pi * a)).div_const lam
    have hE_deriv : deriv E θ =
        deriv (fun t : ℝ => Real.sinc t ^ 2) (β θ) * (Real.pi * a * Real.cos θ / lam) := by
      have hsq : DifferentiableAt ℝ (fun t : ℝ => Real.sinc t ^ 2) (β θ) :=
        (hasDerivAt_sinc_of_ne_zero hβ_ne).differentiableAt.pow 2
      exact (hsq.hasDerivAt.comp θ hβ_d).deriv
    have hθ_sign : θ * Real.sin θ > 0 := by
      rcases lt_or_gt_of_ne (show θ ≠ 0 by intro h0; subst h0; simp at hsin_ne) with hneg | hpos
      · have hs : Real.sin θ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := -θ) (by linarith)
            (by linarith [hθ.1, Real.pi_pos])
          rw [Real.sin_neg] at this
          linarith
        nlinarith
      · exact mul_pos hpos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hθ.2, Real.pi_pos]))
    have hθ_deriv : θ * deriv E θ < 0 := by
      have hneg_sinc := mul_deriv_sinc_sq_neg hβ_ne hβ_pi
      have hβ_sign : θ * β θ > 0 := by
        simp only [β]
        rw [show θ * (Real.pi * a * Real.sin θ / lam) =
          (Real.pi * a / lam) * (θ * Real.sin θ) by ring]
        exact mul_pos (by positivity) hθ_sign
      have h1 : β θ * deriv E θ < 0 := by
        rw [hE_deriv, ← mul_assoc]
        exact mul_neg_of_neg_of_pos hneg_sinc (by positivity)
      have h2 : (θ * β θ) * (β θ * deriv E θ) < 0 := mul_neg_of_pos_of_neg hβ_sign h1
      have h3 : (θ * β θ) * (β θ * deriv E θ) = β θ ^ 2 * (θ * deriv E θ) := by ring
      rw [h3] at h2
      have hβsq : 0 < β θ ^ 2 := sq_pos_of_ne_zero hβ_ne
      nlinarith
    have hF_pos : 0 < F θ := by
      have hG1 : G θ = 1 := (hG_one θ).mpr ⟨m, hm⟩
      rw [hF_eq, hG1, mul_one]
      have hne : Real.sinc (β θ) ≠ 0 := by
        rw [ne_eq, sinc_eq_zero_iff]
        rintro ⟨n, hn, hEq⟩
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
          exact_mod_cast this
        have h2 : |β θ| = |(n : ℝ)| * Real.pi := by
          rw [hEq, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      exact sq_pos_of_ne_zero hne
    have hF_cont : Continuous F := by
      have hF_fun : F = fun t => E t * G t := funext hF_eq
      rw [hF_fun]
      have hE_c : Continuous E := (Real.continuous_sinc.comp
        (((Real.continuous_sin.const_mul (Real.pi * a)).div_const lam))).pow 2
      have hG_c : Continuous G := (Real.continuous_cos.comp
        ((((Real.continuous_sin.const_mul (2 * Real.pi * d)).div_const lam).div_const 2))).pow 2
      exact hE_c.mul hG_c
    have hF_diff : DifferentiableAt ℝ F θ := by
      have hF_fun : F = fun t => E t * G t := funext hF_eq
      rw [hF_fun]
      exact (hdiff_E θ hβ_ne).mul (hderiv_G_zero θ m hm).differentiableAt
    refine ⟨hderiv_eq, hθ_deriv, ?_⟩
    rcases lt_or_gt_of_ne (show θ ≠ 0 by intro h0; subst h0; simp at hsin_ne) with hθ_neg | hθ_pos
    · -- θ < 0, m ≤ -1, inward interval is [θ, θ₀] with sin θ₀ = (m + 1/2) * lam / d
      have hsin_neg : Real.sin θ < 0 := by nlinarith
      have hm_neg : (m : ℝ) < 0 := by nlinarith
      have hm_le : m ≤ -1 := by
        have : m < 0 := by exact_mod_cast hm_neg
        omega
      have hm_leR : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
      let s₀ : ℝ := ((m : ℝ) + 1 / 2) * lam / d
      have hsin_eq : Real.sin θ = (m : ℝ) * lam / d := by
        rw [eq_div_iff hd_pos.ne']; linarith
      have hs₀_gt : Real.sin θ < s₀ := by
        simp only [s₀, hsin_eq]
        rw [div_lt_div_iff_of_pos_right hd_pos]
        linarith
      have hs₀_neg : s₀ < 0 := by
        simp only [s₀]
        exact div_neg_of_neg_of_pos (by nlinarith) hd_pos
      have hs₀_ge : -1 ≤ s₀ := by
        have : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
        linarith
      let θ₀ : ℝ := Real.arcsin s₀
      have hsin_θ₀ : Real.sin θ₀ = s₀ := Real.sin_arcsin hs₀_ge (by linarith)
      have hθ₀_neg : θ₀ < 0 := by
        rw [← Real.arcsin_zero]
        exact Real.arcsin_lt_arcsin hs₀_ge hs₀_neg (by norm_num)
      have hθ_lt_θ₀ : θ < θ₀ := by
        have hθ_eq : θ = Real.arcsin (Real.sin θ) :=
          (Real.arcsin_sin hθ.1.le hθ.2.le).symm
        rw [hθ_eq]
        exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin θ) hs₀_gt (by linarith)
      have hF_θ₀ : F θ₀ = 0 := by
        rw [hF_zero]
        right
        refine ⟨m, ?_⟩
        rw [hsin_θ₀]
        simp only [s₀]
        field_simp [hd_pos.ne']
      have hderiv_pos : 0 < deriv F θ := by
        rw [hderiv_eq]
        nlinarith
      have hex_gt : ∃ t ∈ Set.Ioo θ θ₀, F θ < F t := by
        have hslope : Tendsto (fun t => (F t - F θ) / (t - θ)) (𝓝[>] θ) (𝓝 (deriv F θ)) := by
          have h1 := (hasDerivAt_iff_tendsto_slope.mp hF_diff.hasDerivAt).mono_left
            (nhdsWithin_mono θ (s := Set.Ioi θ) fun _ ht => ne_of_gt ht)
          refine h1.congr fun t => ?_
          simp [slope, div_eq_inv_mul]
        have hev1 : ∀ᶠ t in 𝓝[>] θ, 0 < (F t - F θ) / (t - θ) :=
          hslope.eventually (lt_mem_nhds hderiv_pos)
        have hev2 : ∀ᶠ t in 𝓝[>] θ, t ∈ Set.Ioo θ θ₀ :=
          Ioo_mem_nhdsGT hθ_lt_θ₀
        obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
        have hpos_den : 0 < t - θ := sub_pos.mpr ht2.1
        have hpos_num : 0 < F t - F θ := (div_pos_iff_of_pos_right hpos_den).mp ht1
        exact ⟨t, ht2, by linarith⟩
      obtain ⟨t, ht, hFt⟩ := hex_gt
      obtain ⟨φ, hφ_mem, hφ_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hθ_lt_θ₀.le) hF_cont.continuousOn
      have hF_gt : F θ < F φ := hFt.trans_le (hφ_max ⟨ht.1.le, ht.2.le⟩)
      have hφ_ne_θ : φ ≠ θ := fun h => by subst h; linarith
      have hφ_ne_θ₀ : φ ≠ θ₀ := fun h => by subst h; linarith
      have hφ_ioo : φ ∈ Set.Ioo θ θ₀ :=
        ⟨lt_of_le_of_ne hφ_mem.1 hφ_ne_θ.symm, lt_of_le_of_ne hφ_mem.2 hφ_ne_θ₀⟩
      refine ⟨φ, ⟨hθ.1.trans hφ_ioo.1, hφ_ioo.2.trans (hθ₀_neg.trans (by linarith [Real.pi_pos]))⟩,
        mul_pos_of_neg_of_neg hθ_neg (hφ_ioo.2.trans hθ₀_neg), ?_, ?_, ?_, hF_gt⟩
      · rw [abs_of_neg (hφ_ioo.2.trans hθ₀_neg), abs_of_neg hθ_neg]
        linarith [hφ_ioo.1]
      · have hφ_ang : φ ∈ angles :=
          ⟨(hθ.1.trans hφ_ioo.1).le,
            (hφ_ioo.2.trans (hθ₀_neg.trans (by linarith [Real.pi_pos]))).le⟩
        have hsin_φ_gt : Real.sin θ < Real.sin φ :=
          Real.strictMonoOn_sin ⟨hθ.1.le, hθ.2.le⟩ hφ_ang hφ_ioo.1
        have hsin_φ_lt : Real.sin φ < s₀ := by
          rw [← hsin_θ₀]
          exact Real.strictMonoOn_sin hφ_ang
            ⟨(hθ.1.trans hθ_lt_θ₀).le, (hθ₀_neg.trans (by linarith [Real.pi_pos])).le⟩
            hφ_ioo.2
        rw [abs_of_pos (sub_pos.mpr hsin_φ_gt)]
        have hdiff : s₀ - Real.sin θ = lam / (2 * d) := by
          simp only [s₀, hsin_eq]
          field_simp [hd_pos.ne']
          ring
        linarith
      · exact hφ_max.isLocalMax (Icc_mem_nhds hφ_ioo.1 hφ_ioo.2)
    · -- θ > 0, m ≥ 1, inward interval is [θ₀, θ] with sin θ₀ = (m - 1/2) * lam / d
      have hsin_pos : 0 < Real.sin θ := by nlinarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
      have hm_ge : 1 ≤ m := by
        have : 0 < m := by exact_mod_cast hm_pos
        omega
      have hm_geR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      let s₀ : ℝ := ((m : ℝ) - 1 / 2) * lam / d
      have hsin_eq : Real.sin θ = (m : ℝ) * lam / d := by
        rw [eq_div_iff hd_pos.ne']; linarith
      have hs₀_lt : s₀ < Real.sin θ := by
        simp only [s₀, hsin_eq]
        rw [div_lt_div_iff_of_pos_right hd_pos]
        linarith
      have hs₀_pos : 0 < s₀ := by
        simp only [s₀]
        exact div_pos (by nlinarith) hd_pos
      have hs₀_le : s₀ ≤ 1 := by
        have : Real.sin θ ≤ 1 := Real.sin_le_one θ
        linarith
      let θ₀ : ℝ := Real.arcsin s₀
      have hsin_θ₀ : Real.sin θ₀ = s₀ := Real.sin_arcsin (by linarith) hs₀_le
      have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr hs₀_pos
      have hθ₀_lt_θ : θ₀ < θ := by
        have hθ_eq : θ = Real.arcsin (Real.sin θ) :=
          (Real.arcsin_sin hθ.1.le hθ.2.le).symm
        rw [hθ_eq]
        exact Real.arcsin_lt_arcsin (by linarith) hs₀_lt (Real.sin_le_one θ)
      have hF_θ₀ : F θ₀ = 0 := by
        rw [hF_zero]
        right
        refine ⟨m - 1, ?_⟩
        rw [hsin_θ₀]
        simp only [s₀]
        push_cast
        field_simp [hd_pos.ne']
        ring
      have hderiv_neg : deriv F θ < 0 := by
        rw [hderiv_eq]
        nlinarith
      have hex_gt : ∃ t ∈ Set.Ioo θ₀ θ, F θ < F t := by
        have hslope : Tendsto (fun t => (F t - F θ) / (t - θ)) (𝓝[<] θ) (𝓝 (deriv F θ)) := by
          have h1 := (hasDerivAt_iff_tendsto_slope.mp hF_diff.hasDerivAt).mono_left
            (nhdsWithin_mono θ (s := Set.Iio θ) fun _ ht => ne_of_lt ht)
          refine h1.congr fun t => ?_
          simp [slope, div_eq_inv_mul]
        have hev1 : ∀ᶠ t in 𝓝[<] θ, (F t - F θ) / (t - θ) < 0 :=
          hslope.eventually (gt_mem_nhds hderiv_neg)
        have hev2 : ∀ᶠ t in 𝓝[<] θ, t ∈ Set.Ioo θ₀ θ :=
          Ioo_mem_nhdsLT hθ₀_lt_θ
        obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
        have hneg_den : t - θ < 0 := sub_neg.mpr ht2.2
        have hpos_num : 0 < F t - F θ := ((div_neg_iff.mp ht1).resolve_right
          (fun h => by linarith)).1
        exact ⟨t, ht2, by linarith⟩
      obtain ⟨t, ht, hFt⟩ := hex_gt
      obtain ⟨φ, hφ_mem, hφ_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hθ₀_lt_θ.le) hF_cont.continuousOn
      have hF_gt : F θ < F φ := hFt.trans_le (hφ_max ⟨ht.1.le, ht.2.le⟩)
      have hφ_ne_θ : φ ≠ θ := fun h => by subst h; linarith
      have hφ_ne_θ₀ : φ ≠ θ₀ := fun h => by subst h; linarith
      have hφ_ioo : φ ∈ Set.Ioo θ₀ θ :=
        ⟨lt_of_le_of_ne hφ_mem.1 hφ_ne_θ₀.symm, lt_of_le_of_ne hφ_mem.2 hφ_ne_θ⟩
      refine ⟨φ, ⟨(by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).trans (hθ₀_pos.trans hφ_ioo.1),
        hφ_ioo.2.trans hθ.2⟩,
        mul_pos hθ_pos (hθ₀_pos.trans hφ_ioo.1), ?_, ?_, ?_, hF_gt⟩
      · rw [abs_of_pos (hθ₀_pos.trans hφ_ioo.1), abs_of_pos hθ_pos]
        exact hφ_ioo.2
      · have hsin_φ_lt : Real.sin φ < Real.sin θ :=
          Real.strictMonoOn_sin
            ⟨((by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).trans (hθ₀_pos.trans hφ_ioo.1)).le,
              (hφ_ioo.2.trans hθ.2).le⟩
            ⟨hθ.1.le, hθ.2.le⟩
            hφ_ioo.2
        have hsin_φ_gt : s₀ < Real.sin φ := by
          rw [← hsin_θ₀]
          exact Real.strictMonoOn_sin
            ⟨((by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).trans hθ₀_pos).le,
              (hθ₀_lt_θ.trans hθ.2).le⟩
            ⟨((by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).trans (hθ₀_pos.trans hφ_ioo.1)).le,
              (hφ_ioo.2.trans hθ.2).le⟩
            hφ_ioo.1
        rw [abs_of_neg (sub_neg.mpr hsin_φ_lt)]
        have hdiff : Real.sin θ - s₀ = lam / (2 * d) := by
          simp only [s₀, hsin_eq]
          field_simp [hd_pos.ne']
          ring
        linarith
      · exact hφ_max.isLocalMax (Icc_mem_nhds hφ_ioo.1 hφ_ioo.2)
  have hcentral_max_iff : ∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      |a * Real.sin θ| < lam → (IsLocalMax F θ ↔ m = 0) := by
    intro θ m hθ hm hcent
    constructor
    · intro hmax
      by_contra hm0
      have ⟨hd1, hd2, _⟩ := hnoncentral θ m hθ hm0 hm hcent
      have h0 : deriv F θ = 0 := hmax.deriv_eq_zero
      rw [h0] at hd1
      rw [← hd1, mul_zero] at hd2
      exact lt_irrefl 0 hd2
    · rintro rfl
      have hsin0 : Real.sin θ = 0 := by
        simp only [Int.cast_zero, zero_mul] at hm
        exact (mul_eq_zero.mp hm).resolve_left hd_pos.ne'
      have hθ0 : θ = 0 := by
        have h1 : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin hθ.1.le hθ.2.le
        rw [hsin0, Real.arcsin_zero] at h1
        exact h1.symm
      rw [hθ0]
      exact hmax0
  have houter_crit : ∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      lam ≤ |a * Real.sin θ| → deriv E θ = 0 → deriv F θ = 0 := by
    intro θ m _ hm houter hE0
    have hβne : β θ ≠ 0 := by
      intro h0
      simp only [β] at h0
      have hasin : a * Real.sin θ = 0 := by
        have := congrArg (fun t => t * lam / Real.pi) h0
        field_simp [hlam.ne', Real.pi_ne_zero] at this
        nlinarith [Real.pi_pos]
      rw [hasin, abs_zero] at houter
      linarith
    rw [hderiv_F_eq θ m hm hβne, hE0]
  have hparaxial : ∀ L : ℝ, 0 < L →
      Tendsto (fun y : ℝ => Real.sin (Real.arctan (y / L)) / (y / L))
        (𝓝[≠] 0) (𝓝 1) ∧
      (∀ m : ℤ,
        d * (((m : ℝ) * lam * L / d) / L) = (m : ℝ) * lam ∧
        ((m + 1 : ℤ) : ℝ) * lam * L / d - (m : ℝ) * lam * L / d = lam * L / d) ∧
      (∀ y : ℝ, Real.cos (Real.pi * d * (y / L) / lam) ^ 2 = 1 ↔
        ∃ m : ℤ, y = (m : ℝ) * lam * L / d) := by
    intro L hL
    refine ⟨?_, ?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ => (Real.sqrt (1 + (y / L) ^ 2))⁻¹) :=
        (Real.continuous_sqrt.comp (continuous_const.add
          ((continuous_id.div_const L).pow 2))).inv₀
          (fun y => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (y / L) ^ 2)).ne')
      have hlim : Tendsto (fun y : ℝ => (Real.sqrt (1 + (y / L) ^ 2))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
        have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using h0
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy
      rw [Real.sin_arctan]
      field_simp [hy0, hL.ne']
    · intro m
      constructor
      · field_simp [hd_pos.ne', hL.ne']
      · push_cast
        field_simp [hd_pos.ne']
        ring
    · intro y
      rw [cos_sq_eq_one_iff]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have := congrArg (fun t => t * lam * L / (Real.pi * d)) hm
        field_simp [Real.pi_ne_zero, hd_pos.ne', hL.ne', hlam.ne'] at this ⊢
        linarith
      · rintro ⟨m, rfl⟩
        refine ⟨m, ?_⟩
        field_simp [hd_pos.ne', hL.ne', hlam.ne']
  exact ⟨hint_ap, hA, hF_eq, hF0, hF_bounds, hF_zero, hG_one, hF_order, hacc, hmiss,
    hcentral_mem, hcentral_fin, hcentral_card, hmax0, hcentral_max_iff, hnoncentral,
    houter_crit, hparaxial⟩

end WantedExt.Physics
