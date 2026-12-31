/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ZetaSubconvexityBoundsTwelfthMomentLog
import MathlibExt.NumberTheory.ZetaTwelfthMoment.Truncation
import MathlibExt.NumberTheory.ZetaTwelfthMoment.Transfer
import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.GcdSumMoments.High.PhaseBounds

/-!
# An eighth moment of the Riemann zeta function on the line `Re s = 5/8`

Write the smooth alternating polynomial at `σ = 5/8` as a weighted integral over `u` (with
weight `exp (-u / 8)`) of pieces whose coefficients carry the Gaussian weight
`exp (-(log n - u)²)`. Each piece is an oscillatory Gaussian integral (with phase `exp (-iξu)`)
of the polynomial at `σ = 1/2`, so the twelfth moment of `ζ` on the critical line bounds its
twelfth moment. The mean value theorem controls the fourth moment of a piece, and an integral
form of the Halász–Montgomery–Huxley large values argument controls the values in between.
-/

noncomputable section

namespace MetaMathlibExt

namespace EighthMoment

open Complex MeasureTheory Finset ZetaTwelfthMoment
open scoped ComplexConjugate Real

/-! ### A power mean inequality -/

private lemma bernoulli_tangent {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (p : ℕ) :
    A ^ p + p * A ^ (p - 1) * (x - A) ≤ x ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have h := one_add_mul_le_pow (a := x / A - 1) (by linarith [div_nonneg hx hA.le]) p
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos hA p)] at h
  have he : A ^ p = A * A ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hA0 : A ≠ 0 := hA.ne'
  calc A ^ p + p * A ^ (p - 1) * (x - A) = (1 + p * (x / A - 1)) * A ^ p := by
        rw [he]
        field_simp
    _ ≤ x ^ p := h

/-- For `1 ≤ p`, a nonnegative integrable weight `g`, and a nonnegative function `φ` with
`g * φ` and `g * φ ^ p` integrable, `(∫ g φ)^p ≤ (∫ g)^(p-1) ∫ g φ^p`. -/
private lemma pow_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g φ : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hφ : ∀ x, 0 ≤ φ x) {p : ℕ} (hp : 1 ≤ p)
    (hi : Integrable g μ) (hi₁ : Integrable (fun x => g x * φ x) μ)
    (hi₂ : Integrable (fun x => g x * φ x ^ p) μ) :
    (∫ x, g x * φ x ∂μ) ^ p ≤ (∫ x, g x ∂μ) ^ (p - 1) * ∫ x, g x * φ x ^ p ∂μ := by
  set S := ∫ x, g x ∂μ with hSdef
  set X := ∫ x, g x * φ x ∂μ with hXdef
  set Y := ∫ x, g x * φ x ^ p ∂μ with hYdef
  have hS : 0 ≤ S := integral_nonneg hg
  have hX : 0 ≤ X := integral_nonneg fun x => mul_nonneg (hg x) (hφ x)
  have hY : 0 ≤ Y := integral_nonneg fun x => mul_nonneg (hg x) (pow_nonneg (hφ x) p)
  rcases hX.eq_or_lt with hX0 | hXpos
  · rw [← hX0, zero_pow (by omega)]
    positivity
  rcases hS.eq_or_lt with hS0 | hSpos
  · exfalso
    have hg0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg hi).mp hS0.symm
    have : X = 0 := by
      rw [hXdef]
      apply integral_eq_zero_of_ae
      filter_upwards [hg0] with x hx
      simp [hx]
    linarith
  set A := X / S with hAdef
  have hA : 0 < A := div_pos hXpos hSpos
  let f₁ := fun x => (A ^ p - p * A ^ (p - 1) * A) * g x + (p * A ^ (p - 1)) * (g x * φ x)
  have hf₁ : Integrable f₁ μ := (hi.const_mul _).add (hi₁.const_mul _)
  have key : ∀ x, f₁ x ≤ g x * φ x ^ p := by
    intro x
    have h := mul_le_mul_of_nonneg_left (bernoulli_tangent (hφ x) hA p) (hg x)
    calc f₁ x = g x * (A ^ p + p * A ^ (p - 1) * (φ x - A)) := by
          simp only [f₁]
          ring
      _ ≤ _ := h
  have hint : ∫ x, f₁ x ∂μ = A ^ p * S + p * A ^ (p - 1) * (X - A * S) := by
    simp only [f₁]
    rw [integral_add (hi.const_mul _) (hi₁.const_mul _), integral_const_mul,
      integral_const_mul]
    ring
  have hle : A ^ p * S ≤ Y := by
    have h := integral_mono hf₁ hi₂ key
    rw [hint, show X - A * S = 0 by rw [hAdef]; field_simp; ring, mul_zero, add_zero] at h
    exact h
  have hXA : X = A * S := by rw [hAdef]; field_simp
  have hp' : S ^ p = S * S ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc X ^ p = A ^ p * S * S ^ (p - 1) := by rw [hXA, mul_pow, hp']; ring
    _ ≤ Y * S ^ (p - 1) := mul_le_mul_of_nonneg_right hle (pow_nonneg hS _)
    _ = _ := by ring

/-! ### Gaussian identities -/

private lemma integral_gauss_shift (c : ℝ) : ∫ u : ℝ, Real.exp (-(u - c) ^ 2) = √π := by
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  rw [← h]
  exact integral_sub_right_eq_self (fun u => Real.exp (-u ^ 2)) c

private lemma integrable_gauss_shift (c : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-(u - c) ^ 2)) := by
  have h := (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_sub_right c
  simpa [neg_mul, one_mul] using h

private lemma tilt_eq (y u : ℝ) :
    Real.exp (-u / 8) * Real.exp (-(y - u) ^ 2) =
      Real.exp (1 / 256 - y / 8) * Real.exp (-(u - (y - 1 / 16)) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_tilt (y : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-u / 8) * Real.exp (-(y - u) ^ 2)) := by
  simp_rw [tilt_eq y]
  exact (integrable_gauss_shift _).const_mul _

/-- `∫ exp(-u/8) exp(-(y - u)²) du = √π exp(1/256) exp(-y/8)`. -/
private lemma integral_tilt (y : ℝ) :
    ∫ u : ℝ, Real.exp (-u / 8) * Real.exp (-(y - u) ^ 2) =
      √π * Real.exp (1 / 256) * Real.exp (-y / 8) := by
  simp_rw [tilt_eq y]
  rw [integral_const_mul, integral_gauss_shift, show (1 : ℝ) / 256 - y / 8 = 1 / 256 + -y / 8
    by ring, Real.exp_add]
  ring

private lemma sqrt_four_pi : √(4 * π) = 2 * √π := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The Fourier transform of `exp(-ξ²/4)`:
`∫ exp(-ξ²/4) exp(i y ξ) dξ = 2 √π exp(-y²)`. -/
private lemma fourier_quarter (y : ℝ) :
    ∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(ξ * y) * I) =
      ((2 * √π * Real.exp (-y ^ 2) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (1 / 4 : ℂ)) (by norm_num) (y : ℂ)
  have hl : (fun ξ : ℝ => (Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(ξ * y) * I)) =
      fun ξ : ℝ => cexp (I * y * ξ) * cexp (-(1 / 4 : ℂ) * ξ ^ 2) := by
    ext ξ
    rw [Complex.ofReal_exp, mul_comm]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  rw [hl, h]
  have hc : (π / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √π : ℝ) : ℂ) := by
    rw [show (π / (1 / 4 : ℂ)) = ((4 * π : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, sqrt_four_pi]
  rw [hc]
  push_cast
  congr 1
  congr 1
  ring

/-! ### Gaussian pieces of the smooth alternating polynomial -/

/-- The unsigned coefficient magnitude of the piece at `u`: the unsigned coefficient of the
critical-line polynomial with the extra Gaussian weight `exp (-(log n - u)²)` (the alternating
sign `(-1)^n` is supplied by `pc` and `piece`). -/
private def coef (T u : ℝ) (n : ℕ) : ℝ :=
  cutoff (n / (32 * T)) * Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- The Gaussian piece at `u` of the smooth alternating polynomial of parameter `T`. -/
private def piece (T u t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊64 * T⌋₊, (-1 : ℂ) ^ n * (coef T u n : ℂ) * cexp (↑(t * Real.log n) * I)


private lemma coef_nonneg (T u : ℝ) (n : ℕ) : 0 ≤ coef T u n := by
  unfold coef
  have := cutoff.nonneg (x := (n : ℝ) / (32 * T))
  positivity

private lemma coef_le (T u : ℝ) (n : ℕ) :
    coef T u n ≤ Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold coef
  have h1 := cutoff.le_one (x := (n : ℝ) / (32 * T))
  have h2 : 0 ≤ Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc cutoff (n / (32 * T)) * Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      = cutoff (n / (32 * T)) * (Real.exp (-(Real.log n - u) ^ 2) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ 1 * (Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

private lemma gauss_wave_eq (y ξ : ℝ) : (Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(ξ * y) * I) =
    cexp (-(1 / 4 : ℂ) * ξ ^ 2 + (y * I) * ξ + 0) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integrable_gauss_wave (y : ℝ) : Integrable (fun ξ : ℝ =>
    (Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(ξ * y) * I)) := by
  simp_rw [gauss_wave_eq y]
  exact integrable_cexp_quadratic (by norm_num) _ _

/-- Each piece is a Gaussian integral of the critical-line polynomial with phase
`exp (-i ξ u)`. -/
private lemma piece_eq (T u t : ℝ) :
    piece T u t = (1 / (2 * √π) : ℂ) * ∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / 4) : ℂ) *
      cexp (↑(-(ξ * u)) * I) * polynomialAt (1 / 2) T (t + ξ) := by
  have hterm : ∀ ξ : ℝ, (Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(-(ξ * u)) * I) *
      polynomialAt (1 / 2) T (t + ξ) = ∑ n ∈ Icc 1 ⌊64 * T⌋₊,
        ((-1 : ℂ) ^ n * ↑(cutoff (n / (32 * T)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          cexp (↑(t * Real.log n) * I)) *
        ((Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(ξ * (Real.log n - u)) * I)) := by
    intro ξ
    rw [polynomialAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : cexp (↑(-(ξ * u)) * I) * cexp (↑((t + ξ) * Real.log n) * I) =
        cexp (↑(t * Real.log n) * I) * cexp (↑(ξ * (Real.log n - u)) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc _ = (Real.exp (-ξ ^ 2 / 4) : ℂ) * ((-1 : ℂ) ^ n *
          ↑(cutoff (n / (32 * T)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) *
          (cexp (↑(-(ξ * u)) * I) * cexp (↑((t + ξ) * Real.log n) * I)) := by ring
      _ = _ := by rw [he]; ring
  simp_rw [hterm]
  rw [integral_finsetSum _ (fun n _ => (integrable_gauss_wave _).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, fourier_quarter]
  unfold coef
  have hπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp

private lemma rpow_five_eighths {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.log n / 8) = (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add]
  congr 1
  ring

/-- The constant normalizing the average over `u`. -/
private def κ : ℝ := 1 / (√π * Real.exp (1 / 256))

private lemma κ_pos : 0 < κ := by
  unfold κ
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- The polynomial at `σ = 5/8` is an average of the pieces. -/
private lemma poly_eq (T t : ℝ) :
    polynomialAt (5 / 8) T t = (κ : ℂ) * ∫ u : ℝ, (Real.exp (-u / 8) : ℂ) * piece T u t := by
  have hterm : ∀ u : ℝ, (Real.exp (-u / 8) : ℂ) * piece T u t = ∑ n ∈ Icc 1 ⌊64 * T⌋₊,
      ((-1 : ℂ) ^ n * ↑(cutoff (n / (32 * T)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        cexp (↑(t * Real.log n) * I)) *
      ((Real.exp (-u / 8) * Real.exp (-(Real.log n - u) ^ 2) : ℝ) : ℂ) := by
    intro u
    rw [piece, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold coef
    simp only [Complex.ofReal_mul]
    ring
  simp_rw [hterm]
  rw [integral_finsetSum _ (fun n _ => (integrable_tilt _).ofReal.const_mul _),
    polynomialAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_const_mul, integral_complex_ofReal, integral_tilt, ← rpow_five_eighths
    (Finset.mem_Icc.mp hn).1]
  unfold κ
  have hπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he : (Real.exp (1 / 256) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  field_simp

/-! ### Pointwise bounds for the pieces -/

private lemma norm_piece_le (T u t : ℝ) : ‖piece T u t‖ ≤
    ∑ n ∈ Icc 1 ⌊64 * T⌋₊, Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold piece
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (coef_nonneg T u n), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact coef_le T u n

private lemma inv_sq_sum (N : ℕ) : ∑ n ∈ Icc 1 N, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have he : Icc 1 N = Ioo 0 (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioo]
    omega
  rw [he]
  simpa using h

/-- Pieces with `u ≤ 0` are uniformly small. -/
private lemma norm_piece_le_of_nonpos (T t : ℝ) {u : ℝ} (hu : u ≤ 0) :
    ‖piece T u t‖ ≤ 6 * Real.exp (-u ^ 2) := by
  refine (norm_piece_le T u t).trans ?_
  have hb : ∀ n ∈ Icc 1 ⌊64 * T⌋₊, Real.exp (-(Real.log n - u) ^ 2) *
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp 1 * Real.exp (-u ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hp : (0 : ℝ) < n := by linarith
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have h2 : Real.exp (-(Real.log n - u) ^ 2) ≤ Real.exp 1 * Real.exp (-u ^ 2) *
        ((n : ℝ) ^ 2)⁻¹ := by
      rw [show ((n : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * Real.log n)) by
        rw [Real.exp_neg, show 2 * Real.log n = Real.log (n ^ 2) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)],
        ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Real.log n - 1), mul_nonneg hl (neg_nonneg.mpr hu)]
    calc Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ Real.exp (-(Real.log n - u) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact h2
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hs := inv_sq_sum ⌊64 * T⌋₊
  have hs0 : 0 ≤ ∑ n ∈ Icc 1 ⌊64 * T⌋₊, ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_nonneg fun n _ => by positivity
  have hpos := Real.exp_pos (-u ^ 2)
  have hm : Real.exp 1 * ∑ n ∈ Icc 1 ⌊64 * T⌋₊, ((n : ℝ) ^ 2)⁻¹ ≤ 3 * 2 :=
    mul_le_mul he hs hs0 (by norm_num)
  calc Real.exp 1 * Real.exp (-u ^ 2) * ∑ n ∈ Icc 1 ⌊64 * T⌋₊, ((n : ℝ) ^ 2)⁻¹
      = (Real.exp 1 * ∑ n ∈ Icc 1 ⌊64 * T⌋₊, ((n : ℝ) ^ 2)⁻¹) * Real.exp (-u ^ 2) := by ring
    _ ≤ (3 * 2) * Real.exp (-u ^ 2) := mul_le_mul_of_nonneg_right hm hpos.le
    _ = _ := by ring

/-- Pieces with `u` beyond the length of the polynomial decay like a Gaussian. -/
private lemma norm_piece_le_of_large (T t : ℝ) {u : ℝ}
    (hu : Real.log ⌊64 * T⌋₊ ≤ u) :
    ‖piece T u t‖ ≤ ⌊64 * T⌋₊ * Real.exp (-(u - Real.log ⌊64 * T⌋₊) ^ 2) := by
  refine (norm_piece_le T u t).trans ?_
  have hb : ∀ n ∈ Icc 1 ⌊64 * T⌋₊, Real.exp (-(Real.log n - u) ^ 2) *
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(u - Real.log ⌊64 * T⌋₊) ^ 2) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ ⌊64 * T⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hl : Real.log n ≤ Real.log ⌊64 * T⌋₊ := Real.log_le_log (by linarith) hnN
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have h2 : Real.exp (-(Real.log n - u) ^ 2) ≤ Real.exp (-(u - Real.log ⌊64 * T⌋₊) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ Real.exp (-(Real.log n - u) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact h2
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

private lemma continuous_piece (T : ℝ) : Continuous (fun p : ℝ × ℝ => piece T p.1 p.2) := by
  unfold piece coef
  fun_prop


/-! ### The polynomials and the zeta function -/

private lemma norm_two_cpow (σ t : ℝ) :
    ‖(2 : ℂ) ^ (1 - ((σ : ℂ) + t * I))‖ = (2 : ℝ) ^ (1 - σ) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  congr 1
  simp

private lemma exists_poly_bound : ∃ K : ℝ, 0 < K ∧ ∀ σ T t : ℝ, 0 < σ → σ ≤ 1 → 1 ≤ T →
    T / 2 ≤ t → t ≤ 3 * T →
      ‖polynomialAt σ T t‖ ≤ 3 * ‖riemannZeta (σ + t * I)‖ + K ∧
      ((2 : ℝ) ^ (1 - σ) - 1) * ‖riemannZeta (σ + t * I)‖ ≤ ‖polynomialAt σ T t‖ + K := by
  obtain ⟨K, hK, h⟩ := smooth_truncation
  refine ⟨K, hK, fun σ T t hσ hσ1 hT h1 h2 => ?_⟩
  have hh := h σ T t hσ hT h1 h2
  dsimp only at hh
  have hTs : T ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
  have hKT : K * T ^ (-σ) ≤ K := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) (-σ)
    nlinarith
  set z := riemannZeta (σ + t * I)
  set P := polynomialAt σ T t
  have hc : ‖conj P‖ = ‖P‖ := RCLike.norm_conj P
  have h2s := norm_two_cpow σ t
  have hpow1 : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - σ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hup : ‖((2 : ℂ) ^ (1 - ((σ : ℂ) + t * I)) - 1) * z‖ ≤ 3 * ‖z‖ := by
    rw [norm_mul]
    have : ‖(2 : ℂ) ^ (1 - ((σ : ℂ) + t * I)) - 1‖ ≤ 3 := by
      calc _ ≤ ‖(2 : ℂ) ^ (1 - ((σ : ℂ) + t * I))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 3 := by rw [h2s, norm_one]; linarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hlow : ((2 : ℝ) ^ (1 - σ) - 1) * ‖z‖ ≤
      ‖((2 : ℂ) ^ (1 - ((σ : ℂ) + t * I)) - 1) * z‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have := norm_sub_norm_le ((2 : ℂ) ^ (1 - ((σ : ℂ) + t * I))) 1
    rw [h2s, norm_one] at this
    exact this
  constructor
  · have := norm_sub_norm_le (conj P) (((2 : ℂ) ^ (1 - ((σ : ℂ) + t * I)) - 1) * z)
    rw [norm_sub_rev, hc] at this
    linarith
  · have := norm_sub_norm_le (((2 : ℂ) ^ (1 - ((σ : ℂ) + t * I)) - 1) * z) (conj P)
    rw [hc] at this
    linarith

private lemma norm_poly_le (σ T t : ℝ) (hσ : 0 ≤ σ) : ‖polynomialAt σ T t‖ ≤ ⌊64 * T⌋₊ := by
  unfold polynomialAt
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ n ∈ Icc 1 ⌊64 * T⌋₊, ‖(-1 : ℂ) ^ n *
      ↑(cutoff (n / (32 * T)) * (n : ℝ) ^ (-σ)) * cexp (↑(t * Real.log n) * I)‖ ≤ 1 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := cutoff.le_one (x := (n : ℝ) / (32 * T))
    have h0 := cutoff.nonneg (x := (n : ℝ) / (32 * T))
    have h2 : (n : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have h3 : 0 ≤ (n : ℝ) ^ (-σ) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg h0 h3)]
    nlinarith
  refine (Finset.sum_le_sum hb).trans ?_
  simp

private lemma continuous_poly (σ T : ℝ) : Continuous (polynomialAt σ T) := by
  unfold polynomialAt
  fun_prop

/-! ### Twelfth moments of the pieces -/

/-- The Gaussian probability density `exp(-ξ²/4) / (2√π)`. -/
private def γ (ξ : ℝ) : ℝ := Real.exp (-ξ ^ 2 / 4) / (2 * √π)

private lemma γ_nonneg (ξ : ℝ) : 0 ≤ γ ξ := by
  unfold γ
  positivity

private lemma exp_quarter_eq : (fun ξ : ℝ => Real.exp (-ξ ^ 2 / 4)) =
    fun ξ => Real.exp (-(1 / 4) * ξ ^ 2) := by
  funext ξ
  congr 1
  ring

private lemma integrable_γ : Integrable γ := by
  have h := integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  rw [← exp_quarter_eq] at h
  exact h.div_const _

private lemma integral_γ : ∫ ξ, γ ξ = 1 := by
  unfold γ
  rw [integral_div, exp_quarter_eq, integral_gaussian, show π / (1 / 4) = 4 * π by ring,
    sqrt_four_pi]
  have := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

private lemma integrable_γ_mul {φ : ℝ → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    Integrable (fun ξ => γ ξ * φ ξ) :=
  integrable_γ.mul_bdd hφ.aestronglyMeasurable (c := B)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

private lemma norm_piece_le_avg (T u t : ℝ) :
    ‖piece T u t‖ ≤ ∫ ξ, γ ξ * ‖polynomialAt (1 / 2) T (t + ξ)‖ := by
  rw [piece_eq, norm_mul]
  have hc : (1 / (2 * √π) : ℂ) = ((1 / (2 * √π) : ℝ) : ℂ) := by push_cast; ring
  have hpos : 0 ≤ 1 / (2 * √π) := by positivity
  rw [hc, Complex.norm_real, Real.norm_of_nonneg hpos]
  calc 1 / (2 * √π) * ‖∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(-(ξ * u)) * I) *
        polynomialAt (1 / 2) T (t + ξ)‖
      ≤ 1 / (2 * √π) * ∫ ξ : ℝ, ‖(Real.exp (-ξ ^ 2 / 4) : ℂ) * cexp (↑(-(ξ * u)) * I) *
        polynomialAt (1 / 2) T (t + ξ)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hpos
    _ = ∫ ξ, γ ξ * ‖polynomialAt (1 / 2) T (t + ξ)‖ := by
        rw [← integral_const_mul]
        congr 1
        funext ξ
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        unfold γ
        ring

private lemma piece_pow_le (T u t : ℝ) :
    ‖piece T u t‖ ^ 12 ≤ ∫ ξ, γ ξ * ‖polynomialAt (1 / 2) T (t + ξ)‖ ^ 12 := by
  set B : ℝ := (⌊64 * T⌋₊ : ℝ)
  have hφc : Continuous (fun ξ => ‖polynomialAt (1 / 2) T (t + ξ)‖) :=
    ((continuous_poly _ _).comp (continuous_const.add continuous_id)).norm
  have hφb : ∀ ξ, |‖polynomialAt (1 / 2) T (t + ξ)‖| ≤ B := fun ξ => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_poly_le _ _ _ (by norm_num)
  have hφb12 : ∀ ξ, |‖polynomialAt (1 / 2) T (t + ξ)‖ ^ 12| ≤ B ^ 12 := fun ξ => by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_poly_le _ _ _ (by norm_num)) 12
  have h := pow_integral_le (μ := volume) (g := γ)
    (φ := fun ξ => ‖polynomialAt (1 / 2) T (t + ξ)‖)
    γ_nonneg (fun _ => norm_nonneg _) (p := 12) (by norm_num) integrable_γ
    (integrable_γ_mul hφc hφb) (integrable_γ_mul (hφc.pow 12) hφb12)
  rw [integral_γ, one_pow, one_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_piece_le_avg T u t) 12).trans h

private lemma integrable_swap_twelfth (X : ℝ) : Integrable
    (Function.uncurry fun t ξ => γ ξ * ‖polynomialAt (1 / 2) X (t + ξ)‖ ^ 12)
    ((volume.restrict (Set.uIoc X (2 * X))).prod volume) := by
  set B : ℝ := (⌊64 * X⌋₊ : ℝ)
  have hdom : Integrable (fun z : ℝ × ℝ => (fun _ : ℝ => (1 : ℝ)) z.1 * (γ z.2 * B ^ 12))
      ((volume.restrict (Set.uIoc X (2 * X))).prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc X (2 * X))) :=
      (continuous_const (y := (1 : ℝ))).integrableOn_uIoc
    exact Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := fun y => γ y * B ^ 12) h1
      (integrable_γ.mul_const _)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · apply Continuous.aestronglyMeasurable
    simp only [Function.uncurry_def]
    unfold γ
    exact (by fun_prop : Continuous fun z : ℝ × ℝ => Real.exp (-z.2 ^ 2 / 4) / (2 * √π)).mul
      (((continuous_poly _ _).comp (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 + z.2)).norm.pow
        12)
  · change ‖γ z.2 * ‖polynomialAt (1 / 2) X (z.1 + z.2)‖ ^ 12‖ ≤ 1 * (γ z.2 * B ^ 12)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (γ_nonneg _) (by positivity))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_poly_le _ _ _ (by norm_num)) 12) (γ_nonneg _)

private lemma piece_twelfth_le_avg (X u : ℝ) (hX : 0 ≤ X) :
    ∫ t in X..2 * X, ‖piece X u t‖ ^ 12 ≤
      ∫ ξ, γ ξ * ∫ t in X..2 * X, ‖polynomialAt (1 / 2) X (t + ξ)‖ ^ 12 := by
  have hle : X ≤ 2 * X := by linarith
  have hint := integrable_swap_twelfth X
  have hmarg : IntervalIntegrable (fun t => ∫ ξ, γ ξ * ‖polynomialAt (1 / 2) X (t + ξ)‖ ^ 12)
      volume X (2 * X) := by
    rw [intervalIntegrable_iff]
    exact hint.integral_prod_left
  calc ∫ t in X..2 * X, ‖piece X u t‖ ^ 12
      ≤ ∫ t in X..2 * X, ∫ ξ, γ ξ * ‖polynomialAt (1 / 2) X (t + ξ)‖ ^ 12 := by
        apply intervalIntegral.integral_mono_on hle
        · exact (((continuous_piece X).comp
            (continuous_const.prodMk continuous_id)).norm.pow 12).intervalIntegrable _ _
        · exact hmarg
        · intro t _
          exact piece_pow_le X u t
    _ = ∫ ξ, ∫ t in X..2 * X, γ ξ * ‖polynomialAt (1 / 2) X (t + ξ)‖ ^ 12 :=
        intervalIntegral_integral_swap hint
    _ = _ := by
        congr 1
        funext ξ
        rw [intervalIntegral.integral_const_mul]

private lemma inner_le (X ξ : ℝ) (hX : 0 ≤ X) :
    ∫ t in X..2 * X, ‖polynomialAt (1 / 2) X (t + ξ)‖ ^ 12 ≤
      (∫ τ in X / 2..5 * X / 2, ‖polynomialAt (1 / 2) X τ‖ ^ 12) +
        X * (⌊64 * X⌋₊ : ℝ) ^ 12 * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32) := by
  have hc : Continuous fun τ => ‖polynomialAt (1 / 2) X τ‖ ^ 12 :=
    (continuous_poly _ _).norm.pow 12
  have hB1 : 0 ≤ ∫ τ in X / 2..5 * X / 2, ‖polynomialAt (1 / 2) X τ‖ ^ 12 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have hH : 0 ≤ X * (⌊64 * X⌋₊ : ℝ) ^ 12 * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32) := by positivity
  rw [intervalIntegral.integral_comp_add_right (fun τ => ‖polynomialAt (1 / 2) X τ‖ ^ 12) ξ]
  by_cases hξ : |ξ| ≤ X / 2
  · have h1 : X / 2 ≤ X + ξ := by linarith [neg_abs_le ξ]
    have h2 : 2 * X + ξ ≤ 5 * X / 2 := by linarith [le_abs_self ξ]
    have := intervalIntegral.integral_mono_interval (μ := volume) h1 (by linarith) h2
      (Filter.Eventually.of_forall fun _ => by positivity) (hc.intervalIntegrable _ _)
    linarith
  · push Not at hξ
    have hexp : 1 ≤ Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32) := by
      apply Real.one_le_exp
      have h4 : X ^ 2 / 4 ≤ ξ ^ 2 := by
        have := mul_le_mul hξ.le hξ.le (by linarith) (abs_nonneg ξ)
        rw [← sq_abs ξ]
        nlinarith
      linarith
    have hbound : ∫ τ in X + ξ..2 * X + ξ, ‖polynomialAt (1 / 2) X τ‖ ^ 12 ≤
        X * (⌊64 * X⌋₊ : ℝ) ^ 12 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (⌊64 * X⌋₊ : ℝ) ^ 12) (a := X + ξ) (b := 2 * X + ξ)
        (f := fun τ => ‖polynomialAt (1 / 2) X τ‖ ^ 12) (fun τ _ => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_poly_le _ _ _ (by norm_num)) 12)
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => by positivity)] at h
      rw [show 2 * X + ξ - (X + ξ) = X by ring, abs_of_nonneg hX] at h
      linarith
    have : X * (⌊64 * X⌋₊ : ℝ) ^ 12 ≤
        X * (⌊64 * X⌋₊ : ℝ) ^ 12 * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32) :=
      le_mul_of_one_le_right (by positivity) hexp
    linarith

private lemma exp_eighth_eq : (fun ξ : ℝ => Real.exp (-ξ ^ 2 / 8)) =
    fun ξ => Real.exp (-(1 / 8) * ξ ^ 2) := by
  funext ξ
  congr 1
  ring

private lemma gauss_avg_le (X B₁ H : ℝ) (hH : 0 ≤ H) (Φ : ℝ → ℝ) (hΦ0 : ∀ ξ, 0 ≤ Φ ξ)
    (hΦ : ∀ ξ, Φ ξ ≤ B₁ + H * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32)) :
    ∫ ξ, γ ξ * Φ ξ ≤ B₁ + 2 * H * Real.exp (-X ^ 2 / 32) := by
  have hγe : ∀ ξ, γ ξ * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32) =
      Real.exp (-X ^ 2 / 32) / (2 * √π) * Real.exp (-ξ ^ 2 / 8) := by
    intro ξ
    unfold γ
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hg8 : Integrable (fun ξ : ℝ => Real.exp (-ξ ^ 2 / 8)) := by
    rw [exp_eighth_eq]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hmaj : Integrable (fun ξ => B₁ * γ ξ + H * (γ ξ * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32))) := by
    simp_rw [hγe]
    exact (integrable_γ.const_mul _).add ((hg8.const_mul _).const_mul _)
  have hle : ∫ ξ, γ ξ * Φ ξ ≤
      ∫ ξ, (B₁ * γ ξ + H * (γ ξ * Real.exp (ξ ^ 2 / 8 - X ^ 2 / 32))) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
      mul_nonneg (γ_nonneg ξ) (hΦ0 ξ)) hmaj (Filter.Eventually.of_forall fun ξ => ?_)
    have := mul_le_mul_of_nonneg_left (hΦ ξ) (γ_nonneg ξ)
    simp only
    nlinarith [γ_nonneg ξ]
  have h8 : ∫ ξ : ℝ, Real.exp (-ξ ^ 2 / 8) = √(8 * π) := by
    rw [exp_eighth_eq, integral_gaussian, show π / (1 / 8) = 8 * π by ring]
  simp_rw [hγe] at hle
  rw [integral_add (integrable_γ.const_mul _) ((hg8.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_γ, h8] at hle
  have hs : √(8 * π) ≤ 3 * √π := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √8 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  have he := Real.exp_pos (-X ^ 2 / 32)
  have hq : Real.exp (-X ^ 2 / 32) / (2 * √π) * √(8 * π) ≤ 2 * Real.exp (-X ^ 2 / 32) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq hH]

/-- `X¹³ exp(-X²/32)` is bounded for `X ≥ 1`. -/
private lemma pow_mul_exp_le {X : ℝ} (hX : 1 ≤ X) :
    X ^ 13 * Real.exp (-X ^ 2 / 32) ≤ 5040 * 32 ^ 7 := by
  have hx : 0 ≤ X ^ 2 / 32 := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 7
  rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]] at h
  rw [show -X ^ 2 / 32 = -(X ^ 2 / 32) by ring, Real.exp_neg]
  have he := Real.exp_pos (X ^ 2 / 32)
  rw [← div_eq_mul_inv, div_le_iff₀ he]
  have hX0 : 0 < X := by linarith
  calc X ^ 13 = X ^ 14 / X := by field_simp
    _ ≤ X ^ 14 := div_le_self (by positivity) hX
    _ = 5040 * 32 ^ 7 * ((X ^ 2 / 32) ^ 7 / 5040) := by ring
    _ ≤ 5040 * 32 ^ 7 * Real.exp (X ^ 2 / 32) := by gcongr


/-- **Twelfth moment of the pieces**, uniformly in `u`. -/
private lemma piece_twelfth : ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ,
    ∫ t in X..2 * X, ‖piece X u t‖ ^ 12 ≤ C * X ^ 2 * Real.log X ^ 17 := by
  obtain ⟨K, hK, hP⟩ := exists_poly_bound
  obtain ⟨C₀, T₀, h12⟩ := riemannZeta_twelfth_moment_le_log
  set C₁ := |C₀|
  refine ⟨2 ^ 11 * 3 ^ 12 * C₁ * 7 * 2 ^ 17 + 2 ^ 12 * K ^ 12 + 2 * 64 ^ 12 * (5040 * 32 ^ 7) + 1,
    max 3 (max (2 * |T₀|) (Real.exp 1)), by positivity, le_max_left _ _, fun X hX u => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXT : 2 * |T₀| ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXe : Real.exp 1 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hXe
  have h1 := piece_twelfth_le_avg X u hX0.le
  set B₁ := ∫ τ in X / 2..5 * X / 2, ‖polynomialAt (1 / 2) X τ‖ ^ 12 with hB₁def
  set H := X * (⌊64 * X⌋₊ : ℝ) ^ 12 with hHdef
  have h2 := gauss_avg_le X B₁ H (by positivity) _
    (fun ξ => intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)
    (fun ξ => inner_le X ξ hX0.le)
  -- the critical-line integral
  have hcast : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have hζc := continuous_critical
  have hζ : ∫ τ in X / 2..5 * X / 2, ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12 ≤
      C₁ * 7 * 2 ^ 17 * X ^ 2 * Real.log X ^ 17 := by
    have hT0 : T₀ ≤ 5 * X / 2 := by linarith [le_abs_self T₀, abs_nonneg T₀]
    have hmono := intervalIntegral.integral_mono_interval (μ := volume)
      (show (1 : ℝ) ≤ X / 2 by linarith) (show X / 2 ≤ 5 * X / 2 by linarith) le_rfl
      (Filter.Eventually.of_forall fun τ => by positivity) (hζc.intervalIntegrable 1 (5 * X / 2))
    have hb := h12 (5 * X / 2) hT0
    have hlog0 : 0 ≤ Real.log (5 * X / 2) := Real.log_nonneg (by linarith)
    have hlog : Real.log (5 * X / 2) ≤ 2 * Real.log X := by
      rw [← Real.log_rpow hX0, show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hp : Real.log (5 * X / 2) ^ 17 ≤ (2 * Real.log X) ^ 17 :=
      pow_le_pow_left₀ hlog0 hlog 17
    have hC : C₀ * (5 * X / 2) ^ 2 * Real.log (5 * X / 2) ^ 17 ≤
        C₁ * (5 * X / 2) ^ 2 * Real.log (5 * X / 2) ^ 17 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))
        (by positivity)
    have hC2 : C₁ * (5 * X / 2) ^ 2 * Real.log (5 * X / 2) ^ 17 ≤
        C₁ * (5 * X / 2) ^ 2 * (2 * Real.log X) ^ 17 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    have hC3 : C₁ * (5 * X / 2) ^ 2 * (2 * Real.log X) ^ 17 ≤
        C₁ * 7 * 2 ^ 17 * X ^ 2 * Real.log X ^ 17 := by
      have : C₁ * (5 * X / 2) ^ 2 * (2 * Real.log X) ^ 17 =
          C₁ * (25 / 4) * 2 ^ 17 * X ^ 2 * Real.log X ^ 17 := by ring
      rw [this]
      have : 0 ≤ C₁ * 2 ^ 17 * X ^ 2 * Real.log X ^ 17 := by positivity
      nlinarith
    linarith
  -- the polynomial integral
  have hB₁ : B₁ ≤ 2 ^ 11 * (3 ^ 12 * ∫ τ in X / 2..5 * X / 2,
      ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12) + 2 ^ 11 * K ^ 12 * (2 * X) := by
    have hpt : ∀ τ ∈ Set.Icc (X / 2) (5 * X / 2), ‖polynomialAt (1 / 2) X τ‖ ^ 12 ≤
        2 ^ 11 * (3 ^ 12 * ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12) + 2 ^ 11 * K ^ 12 := by
      intro τ hτ
      have h := (hP (1 / 2) X τ (by norm_num) (by norm_num) (by linarith) hτ.1
        (by linarith [hτ.2])).1
      rw [hcast] at h
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 12
      have h'' := add_pow_le (by positivity : 0 ≤ 3 * ‖riemannZeta (1 / 2 + τ * I)‖) hK.le 12
      rw [mul_pow] at h''
      norm_num at h''
      norm_num
      linarith
    have hint1 : IntervalIntegrable (fun τ => 2 ^ 11 * (3 ^ 12 *
        ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12) + 2 ^ 11 * K ^ 12) volume (X / 2) (5 * X / 2) :=
      ((continuous_const.mul (continuous_const.mul hζc)).add continuous_const).intervalIntegrable
        _ _
    have hm := intervalIntegral.integral_mono_on (show X / 2 ≤ 5 * X / 2 by linarith)
      (f := fun τ => ‖polynomialAt (1 / 2) X τ‖ ^ 12)
      (((continuous_poly _ _).norm.pow 12).intervalIntegrable _ _) hint1 hpt
    have hfi : IntervalIntegrable (fun τ => ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12) volume
        (X / 2) (5 * X / 2) := hζc.intervalIntegrable _ _
    have hr : ∫ τ in X / 2..5 * X / 2, (2 ^ 11 * (3 ^ 12 * ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12) +
        2 ^ 11 * K ^ 12) = 2 ^ 11 * (3 ^ 12 * ∫ τ in X / 2..5 * X / 2,
          ‖riemannZeta (1 / 2 + τ * I)‖ ^ 12) + 2 ^ 11 * K ^ 12 * (2 * X) := by
      rw [intervalIntegral.integral_add ((hfi.const_mul _).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hB₁def]
    exact hm.trans_eq hr
  -- the tail
  have htail : 2 * H * Real.exp (-X ^ 2 / 32) ≤ 2 * 64 ^ 12 * (5040 * 32 ^ 7) := by
    have hN : (⌊64 * X⌋₊ : ℝ) ≤ 64 * X := Nat.floor_le (by positivity)
    have hN' : (⌊64 * X⌋₊ : ℝ) ^ 12 ≤ (64 * X) ^ 12 := pow_le_pow_left₀ (by positivity) hN 12
    have he := Real.exp_pos (-X ^ 2 / 32)
    have hpe := pow_mul_exp_le (show 1 ≤ X by linarith)
    calc 2 * H * Real.exp (-X ^ 2 / 32) ≤ 2 * (X * (64 * X) ^ 12) * Real.exp (-X ^ 2 / 32) := by
          rw [hHdef]; gcongr
      _ = 2 * 64 ^ 12 * (X ^ 13 * Real.exp (-X ^ 2 / 32)) := by ring
      _ ≤ 2 * 64 ^ 12 * (5040 * 32 ^ 7) := by gcongr
  have hXL : X ≤ X ^ 2 * Real.log X ^ 17 := by
    have : 1 ≤ X * Real.log X ^ 17 := by
      have := one_le_pow₀ hL (n := 17)
      nlinarith
    nlinarith
  have hXL1 : 1 ≤ X ^ 2 * Real.log X ^ 17 := by
    have := one_le_pow₀ hL (n := 17)
    nlinarith
  have hK12 : 0 ≤ K ^ 12 := by positivity
  have hfin : ∫ t in X..2 * X, ‖piece X u t‖ ^ 12 ≤
      2 ^ 11 * 3 ^ 12 * (C₁ * 7 * 2 ^ 17 * X ^ 2 * Real.log X ^ 17) +
        2 ^ 12 * K ^ 12 * X + 2 * 64 ^ 12 * (5040 * 32 ^ 7) := by
    nlinarith
  have hC1 : 0 ≤ C₁ := abs_nonneg _
  calc ∫ t in X..2 * X, ‖piece X u t‖ ^ 12
      ≤ 2 ^ 11 * 3 ^ 12 * (C₁ * 7 * 2 ^ 17 * X ^ 2 * Real.log X ^ 17) +
        2 ^ 12 * K ^ 12 * X + 2 * 64 ^ 12 * (5040 * 32 ^ 7) := hfin
    _ ≤ 2 ^ 11 * 3 ^ 12 * C₁ * 7 * 2 ^ 17 * (X ^ 2 * Real.log X ^ 17) +
        2 ^ 12 * K ^ 12 * (X ^ 2 * Real.log X ^ 17) +
        2 * 64 ^ 12 * (5040 * 32 ^ 7) * (X ^ 2 * Real.log X ^ 17) +
        1 * (X ^ 2 * Real.log X ^ 17) := by
        have h3 : 2 ^ 12 * K ^ 12 * X ≤ 2 ^ 12 * K ^ 12 * (X ^ 2 * Real.log X ^ 17) :=
          mul_le_mul_of_nonneg_left hXL (by positivity)
        have h4 : 2 * 64 ^ 12 * (5040 * 32 ^ 7) ≤
            2 * 64 ^ 12 * (5040 * 32 ^ 7) * (X ^ 2 * Real.log X ^ 17) :=
          le_mul_of_one_le_right (by positivity) hXL1
        nlinarith
    _ = _ := by ring


/-! ### The square of a piece -/

/-- The phase `exp (i t log m)`, equal to `m^{it}` for `m ≥ 1`. -/
private def ph (t : ℝ) (m : ℕ) : ℂ := cexp (↑(t * Real.log m) * I)

private lemma norm_ph (t : ℝ) (m : ℕ) : ‖ph t m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma ph_mul (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ph t (a * b) = ph t a * ph t b := by
  unfold ph
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne')
    (by exact_mod_cast hb.ne')]
  congr 1
  push_cast
  ring

/-- The signed coefficient of a piece. -/
private def pc (X u : ℝ) (n : ℕ) : ℂ := (-1 : ℂ) ^ n * (coef X u n : ℂ)

private lemma norm_pc (X u : ℝ) (n : ℕ) : ‖pc X u n‖ = coef X u n := by
  rw [pc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (coef_nonneg X u n)]

private lemma piece_eq_sum (X u t : ℝ) :
    piece X u t = ∑ n ∈ Icc 1 ⌊64 * X⌋₊, pc X u n * ph t n := by
  unfold piece pc ph
  rfl

/-- The pairs of indices with a given product. -/
private def pairs (N m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.1 * p.2 = m)

/-- The coefficient of the square of a piece. -/
private def sqc (X u : ℝ) (m : ℕ) : ℂ := ∑ p ∈ pairs ⌊64 * X⌋₊ m, pc X u p.1 * pc X u p.2

private lemma piece_sq (X u t : ℝ) : piece X u t ^ 2 =
    ∑ m ∈ Icc 1 (⌊64 * X⌋₊ * ⌊64 * X⌋₊), sqc X u m * ph t m := by
  set N := ⌊64 * X⌋₊
  let f := fun p : ℕ × ℕ => pc X u p.1 * pc X u p.2 * ph t (p.1 * p.2)
  have hmap : ∀ p ∈ Icc 1 N ×ˢ Icc 1 N, p.1 * p.2 ∈ Icc 1 (N * N) := by
    intro p hp
    obtain ⟨hm, hk⟩ := Finset.mem_product.mp hp
    obtain ⟨hm₀, hm₁⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm₀ hk₀, Nat.mul_le_mul hm₁ hk₁⟩
  symm
  calc ∑ m ∈ Icc 1 (N * N), sqc X u m * ph t m
      = ∑ m ∈ Icc 1 (N * N), ∑ p ∈ pairs N m, f p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold sqc
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [f]
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, f p :=
        Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) hmap f
    _ = _ := by
        rw [piece_eq_sum, sq, Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        simp only [f]
        rw [ph_mul t (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1]
        ring

private lemma pairs_card_le (N m : ℕ) (hm : 0 < m) : (pairs N m).card ≤ m.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, he.symm⟩, hm.ne'⟩
  · rintro ⟨a, b⟩ hx ⟨e, f⟩ hy he
    change a = e at he
    subst e
    obtain ⟨hab, he₁⟩ := Finset.mem_filter.mp hx
    have he₂ := (Finset.mem_filter.mp hy).2
    have ha : 0 < a := (Finset.mem_Icc.mp (Finset.mem_product.mp hab).1).1
    exact Prod.ext rfl (Nat.mul_left_cancel ha (he₁.trans he₂.symm))

/-- The coefficients of the square carry the Gaussian weight centred at `2u`. -/
private lemma norm_sqc_le (X u : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖sqc X u m‖ ≤ m.divisors.card * (Real.exp (-(Real.log m - 2 * u) ^ 2 / 2) *
      (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  unfold sqc
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ pairs ⌊64 * X⌋₊ m, ‖pc X u p.1 * pc X u p.2‖ ≤
      Real.exp (-(Real.log m - 2 * u) ^ 2 / 2) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro p hp
    obtain ⟨hpm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpm
    have ha0 : (0 : ℝ) < p.1 := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have hb0 : (0 : ℝ) < p.2 := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    rw [norm_mul, norm_pc, norm_pc]
    have hm' : (m : ℝ) = p.1 * p.2 := by rw [← he]; push_cast; ring
    have hexp : Real.exp (-(Real.log p.1 - u) ^ 2) * Real.exp (-(Real.log p.2 - u) ^ 2) ≤
        Real.exp (-(Real.log m - 2 * u) ^ 2 / 2) := by
      rw [← Real.exp_add, hm', Real.log_mul ha0.ne' hb0.ne']
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Real.log p.1 - Real.log p.2)]
    have hr : (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (p.2 : ℝ) ^ (-(1 / 2 : ℝ)) =
        (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hm', Real.mul_rpow ha0.le hb0.le]
    calc coef X u p.1 * coef X u p.2
        ≤ (Real.exp (-(Real.log p.1 - u) ^ 2) * (p.1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-(Real.log p.2 - u) ^ 2) * (p.2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (coef_le X u p.1) (coef_le X u p.2) (coef_nonneg _ _ _) (by positivity)
      _ = (Real.exp (-(Real.log p.1 - u) ^ 2) * Real.exp (-(Real.log p.2 - u) ^ 2)) *
          ((p.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (p.2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ Real.exp (-(Real.log m - 2 * u) ^ 2 / 2) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hr]
          exact mul_le_mul_of_nonneg_right hexp (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairs_card_le _ m hm) (by positivity)

private lemma norm_sqc_sq_le (X u : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖sqc X u m‖ ^ 2 ≤ (m.divisors.card : ℝ) ^ 2 / m * Real.exp (-(Real.log m - 2 * u) ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sqc_le X u hm) 2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((m : ℝ) ^ (-(1 / 2 : ℝ))),
    ← Real.rpow_mul hm0.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

/-! ### Shell weights -/

/-- The scale `max 1 (exp (2u))` of the square of the piece at `u`. -/
private def Mt (u : ℝ) : ℝ := max 1 (Real.exp (2 * u))

private lemma one_le_Mt (u : ℝ) : 1 ≤ Mt u := le_max_left _ _

/-- The weight of the dyadic shell `[2^i, 2^(i+1))`. -/
private def ω (u : ℝ) (i : ℕ) : ℝ := Real.exp 1 * min 1 (Mt u ^ 2 / 4 ^ i)

/-- The weight `ω u (Nat.log 2 m)`, i.e. the weight of the dyadic shell `[2^j, 2^(j+1))`
containing `m` for `m ≥ 1`. -/
private def wt (u : ℝ) (m : ℕ) : ℝ := ω u (Nat.log 2 m)

private lemma ω_pos (u : ℝ) (i : ℕ) : 0 < ω u i := by
  unfold ω
  have := one_le_Mt u
  exact mul_pos (Real.exp_pos 1) (lt_min one_pos (by positivity))

private lemma wt_pos (u : ℝ) (m : ℕ) : 0 < wt u m := ω_pos u _

private lemma ω_le (u : ℝ) (i : ℕ) : ω u i ≤ Real.exp 1 := by
  unfold ω
  exact mul_le_of_le_one_right (Real.exp_pos 1).le (min_le_left _ _)

private lemma ω_mul_pow_le (u : ℝ) (i : ℕ) : ω u i * 2 ^ i ≤ Real.exp 1 * Mt u := by
  unfold ω
  have hM := one_le_Mt u
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
  by_cases h : (2 : ℝ) ^ i ≤ Mt u
  · calc min 1 (Mt u ^ 2 / 4 ^ i) * 2 ^ i ≤ 1 * 2 ^ i :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le
      _ ≤ Mt u := by rw [one_mul]; exact h
  · push Not at h
    have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
    calc min 1 (Mt u ^ 2 / 4 ^ i) * 2 ^ i ≤ Mt u ^ 2 / 4 ^ i * 2 ^ i :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le
      _ = Mt u * (Mt u / 2 ^ i) := by rw [h4]; field_simp
      _ ≤ Mt u * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [div_le_one h2]
          exact h.le
      _ = Mt u := mul_one _

private lemma gauss_le_wt (u : ℝ) {m : ℕ} (hm : 0 < m) :
    Real.exp (-(Real.log m - 2 * u) ^ 2) ≤ wt u m := by
  unfold wt ω
  set i := Nat.log 2 m
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_min_of_nonneg _ _ (Real.exp_pos 1).le]
  apply le_min
  · rw [mul_one]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log m - 2 * u)])
  · have he : Real.exp (1 + 4 * u - 2 * Real.log m) =
        Real.exp 1 * Real.exp (2 * u) ^ 2 / (m : ℝ) ^ 2 := by
      rw [show 1 + 4 * u - 2 * Real.log m = 1 + (2 * u + 2 * u) - 2 * Real.log m by ring,
        Real.exp_sub, Real.exp_add, Real.exp_add, show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      ring
    have h1 : Real.exp (-(Real.log m - 2 * u) ^ 2) ≤ Real.exp (1 + 4 * u - 2 * Real.log m) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log m - 2 * u - 1)])
    rw [he] at h1
    refine h1.trans ?_
    have hpi : (2 : ℝ) ^ i ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
    have h4 : (4 : ℝ) ^ i ≤ (m : ℝ) ^ 2 := by
      rw [show (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hpi 2
    have hE : Real.exp (2 * u) ^ 2 ≤ Mt u ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) 2
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
    exact div_le_div₀ (by positivity) hE (by positivity) h4

/-! ### Dyadic shells -/

/-- The integers of `[1, M]` in the dyadic shell `[2^i, 2^(i+1))`. -/
private def sh (M i : ℕ) : Finset ℕ := (Icc 1 M).filter (fun m => Nat.log 2 m = i)

private lemma sum_shells {E : Type*} [AddCommMonoid E] (M : ℕ) (f : ℕ → E) :
    ∑ m ∈ Icc 1 M, f m = ∑ i ∈ Finset.range (Nat.log 2 M + 1), ∑ m ∈ sh M i, f m :=
  (Finset.sum_fiberwise_of_maps_to (fun _ hm => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Icc.mp hm).2))) f).symm

private lemma mem_sh {M i m : ℕ} (h : m ∈ sh M i) : 1 ≤ m ∧ m ≤ M ∧ Nat.log 2 m = i := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2, h2⟩

private lemma sh_subset (M i : ℕ) : sh M i ⊆ Icc 1 (2 ^ (i + 1)) := by
  intro m hm
  obtain ⟨h1, _, h3⟩ := mem_sh hm
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
  rw [h3] at this
  exact Finset.mem_Icc.mpr ⟨h1, this.le⟩

/-! ### Mean values -/

private lemma mv_subset {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Icc 1 N) (b : ℕ → ℂ) {a c : ℝ}
    (hac : a ≤ c) : ∫ t in a..c, ‖∑ m ∈ S, b m * ph t m‖ ^ 2 ≤
      (c - a + 4 * N * (1 + Real.log N)) * ∑ m ∈ S, ‖b m‖ ^ 2 := by
  classical
  let c' : ℕ → ℂ := fun n => if n ∈ S then conj (b n) else 0
  have hv : ∀ t, ‖∑ m ∈ S, b m * ph t m‖ = ‖DirichletPolynomial.value N c' t‖ := by
    intro t
    have : DirichletPolynomial.value N c' t = conj (∑ m ∈ S, b m * ph t m) := by
      unfold DirichletPolynomial.value
      simp only [c', ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ph, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [this, RCLike.norm_conj]
  have hn : ∀ n, ‖c' n‖ ^ 2 = if n ∈ S then ‖b n‖ ^ 2 else 0 := by
    intro n
    by_cases h : n ∈ S <;> simp [c', h]
  have hs : ∑ n ∈ Icc 1 N, ‖c' n‖ ^ 2 = ∑ m ∈ S, ‖b m‖ ^ 2 := by
    simp_rw [hn]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  simp_rw [hv]
  rw [← hs]
  exact DirichletPolynomial.integral_norm_sq_le N c' hac


private lemma one_le_floor {X : ℝ} (hX : 1 ≤ X) : 1 ≤ ⌊64 * X⌋₊ :=
  Nat.le_floor (by push_cast; linarith)

/-- The fourth moment of a piece, by the mean value theorem on each dyadic shell. -/
private lemma piece_fourth_raw (X u : ℝ) (hX : 1 ≤ X) :
    ∫ t in X..2 * X, ‖piece X u t‖ ^ 4 ≤
      (Nat.log 2 (⌊64 * X⌋₊ * ⌊64 * X⌋₊) + 1 : ℝ) *
        ((Real.exp 1 * X + 8 * Real.exp 1 * (1 + Real.log (2 * (⌊64 * X⌋₊ * ⌊64 * X⌋₊ : ℕ))) *
          Mt u) * (1 + Real.log (⌊64 * X⌋₊ * ⌊64 * X⌋₊ : ℕ)) ^ 4) := by
  set N := ⌊64 * X⌋₊
  set M' := N * N
  set I := Nat.log 2 M'
  have hN : 1 ≤ N := one_le_floor hX
  have hM' : 1 ≤ M' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set Cs := Real.exp 1 * X + 8 * Real.exp 1 * (1 + Real.log (2 * (M' : ℕ))) * Mt u with hCs
  let D : ℕ → ℝ → ℂ := fun i t => ∑ m ∈ sh M' i, sqc X u m * ph t m
  have hD : ∀ t, piece X u t ^ 2 = ∑ i ∈ Finset.range (I + 1), D i t := fun t => by
    rw [piece_sq, sum_shells]
  have hcont : ∀ i, Continuous fun t => ‖D i t‖ ^ 2 := by
    intro i
    simp only [D, ph]
    fun_prop
  have hpt : ∀ t, ‖piece X u t‖ ^ 4 ≤ (I + 1 : ℝ) * ∑ i ∈ Finset.range (I + 1), ‖D i t‖ ^ 2 := by
    intro t
    have h1 : ‖piece X u t‖ ^ 4 = ‖∑ i ∈ Finset.range (I + 1), D i t‖ ^ 2 := by
      rw [← hD, norm_pow, ← pow_mul]
    rw [h1]
    calc ‖∑ i ∈ Finset.range (I + 1), D i t‖ ^ 2
        ≤ (∑ i ∈ Finset.range (I + 1), ‖D i t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.range (I + 1)).card : ℝ) * ∑ i ∈ Finset.range (I + 1), ‖D i t‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_range]; push_cast; ring
  have hshell : ∀ i ∈ Finset.range (I + 1), ∫ t in X..2 * X, ‖D i t‖ ^ 2 ≤
      Cs * ∑ m ∈ sh M' i, (m.divisors.card : ℝ) ^ 2 / m := by
    intro i hi
    have hi' : i ≤ I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmv := mv_subset (sh_subset M' i) (sqc X u) (show X ≤ 2 * X by linarith)
    refine hmv.trans ?_
    have hω : ∀ m ∈ sh M' i, wt u m = ω u i := fun m hm => by
      unfold wt
      rw [(mem_sh hm).2.2]
    have hsq : ∑ m ∈ sh M' i, ‖sqc X u m‖ ^ 2 ≤
        ω u i * ∑ m ∈ sh M' i, (m.divisors.card : ℝ) ^ 2 / m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm0 : 0 < m := (mem_sh hm).1
      refine (norm_sqc_sq_le X u hm0).trans ?_
      rw [← hω m hm, mul_comm (wt u m)]
      exact mul_le_mul_of_nonneg_left (gauss_le_wt u hm0) (by positivity)
    have hS0 : 0 ≤ ∑ m ∈ sh M' i, (m.divisors.card : ℝ) ^ 2 / m :=
      Finset.sum_nonneg fun m _ => by positivity
    have hpI : 2 ^ I ≤ M' := Nat.pow_log_le_self 2 (by omega)
    have h2i : ((2 ^ (i + 1) : ℕ) : ℝ) ≤ 2 * (M' : ℕ) := by
      have : 2 ^ i ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) hi'
      have : 2 ^ (i + 1) ≤ 2 * M' := by rw [pow_succ]; omega
      exact_mod_cast this
    have hlog : Real.log ((2 ^ (i + 1) : ℕ) : ℝ) ≤ Real.log (2 * (M' : ℕ)) :=
      Real.log_le_log (by positivity) h2i
    have hlog0 : 0 ≤ Real.log ((2 ^ (i + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
    have hωp := (ω_pos u i).le
    have hω1 := ω_le u i
    have hω2 := ω_mul_pow_le u i
    have hsum0 : 0 ≤ ∑ m ∈ sh M' i, ‖sqc X u m‖ ^ 2 := Finset.sum_nonneg fun m _ => by positivity
    calc (2 * X - X + 4 * ((2 ^ (i + 1) : ℕ) : ℝ) * (1 + Real.log ((2 ^ (i + 1) : ℕ) : ℝ))) *
          ∑ m ∈ sh M' i, ‖sqc X u m‖ ^ 2
        ≤ (2 * X - X + 4 * ((2 ^ (i + 1) : ℕ) : ℝ) * (1 + Real.log ((2 ^ (i + 1) : ℕ) : ℝ))) *
          (ω u i * ∑ m ∈ sh M' i, (m.divisors.card : ℝ) ^ 2 / m) := by
          have : (0 : ℝ) ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hsq (by nlinarith)
      _ = (X * ω u i + 8 * (1 + Real.log ((2 ^ (i + 1) : ℕ) : ℝ)) * (ω u i * 2 ^ i)) *
          ∑ m ∈ sh M' i, (m.divisors.card : ℝ) ^ 2 / m := by push_cast; ring
      _ ≤ Cs * ∑ m ∈ sh M' i, (m.divisors.card : ℝ) ^ 2 / m := by
          apply mul_le_mul_of_nonneg_right _ hS0
          rw [hCs]
          have h1 : X * ω u i ≤ Real.exp 1 * X := by nlinarith
          have h2 : 8 * (1 + Real.log ((2 ^ (i + 1) : ℕ) : ℝ)) * (ω u i * 2 ^ i) ≤
              8 * Real.exp 1 * (1 + Real.log (2 * (M' : ℕ))) * Mt u := by
            have := mul_le_mul (show 1 + Real.log ((2 ^ (i + 1) : ℕ) : ℝ) ≤
              1 + Real.log (2 * (M' : ℕ)) by linarith) hω2 (by positivity) (by linarith)
            nlinarith
          linarith
  have hint : ∀ i ∈ Finset.range (I + 1), IntervalIntegrable (fun t => ‖D i t‖ ^ 2) volume X
      (2 * X) := fun i _ => (hcont i).intervalIntegrable _ _
  have hmono : ∫ t in X..2 * X, ‖piece X u t‖ ^ 4 ≤
      ∫ t in X..2 * X, (I + 1 : ℝ) * ∑ i ∈ Finset.range (I + 1), ‖D i t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (show X ≤ 2 * X by linarith)
    · exact (((continuous_piece X).comp (continuous_const.prodMk continuous_id)).norm.pow
        4).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_finsetSum _ fun i _ => hcont i)).intervalIntegrable
        _ _
    · intro t _
      exact hpt t
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint] at hmono
  have hsum : ∑ i ∈ Finset.range (I + 1), ∫ t in X..2 * X, ‖D i t‖ ^ 2 ≤
      Cs * (1 + Real.log (M' : ℕ)) ^ 4 := by
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [← Finset.mul_sum, ← sum_shells M' (fun m => (m.divisors.card : ℝ) ^ 2 / m)]
    have hCs0 : 0 ≤ Cs := by
      rw [hCs]
      have := one_le_Mt u
      have : 0 ≤ Real.log (2 * (M' : ℕ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (M' : ℕ) := by exact_mod_cast hM'
        linarith)
      positivity
    exact mul_le_mul_of_nonneg_left (DirichletPolynomial.sum_divisor_pow_div_le 2 M') hCs0
  calc ∫ t in X..2 * X, ‖piece X u t‖ ^ 4
      ≤ (I + 1 : ℝ) * ∑ i ∈ Finset.range (I + 1), ∫ t in X..2 * X, ‖D i t‖ ^ 2 := hmono
    _ ≤ (I + 1 : ℝ) * (Cs * (1 + Real.log (M' : ℕ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ### Exponential sums over dyadic shells -/

private lemma exists_log_phase {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ x, A ≤ x → f x = c * Real.log x) ∧
      (∀ x, A ≤ x → deriv f x = c / x) ∧ ∀ x, A ≤ x → deriv (deriv f) x = -c / x ^ 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨A / 4, A / 2, by positivity, by linarith⟩
  let f (x : ℝ) := c * (Real.log (x ^ 2 + b x) / 2)
  have hs : ContDiff ℝ 2 f := by
    have h (x : ℝ) : x ^ 2 + b x ≠ 0 := by
      by_cases he : x = 0
      · subst x
        simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) b.nonneg).ne'
    exact contDiff_const.mul ((((contDiff_id.pow 2).add b.contDiff).log h).div_const 2)
  have hf (x : ℝ) (hx : A / 2 < x) : f x = c * Real.log x := by
    have hx' : 0 < x := by linarith
    simp only [f]
    rw [b.zero_of_le_dist (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx']; exact hx.le),
      add_zero, Real.log_pow]
    push_cast
    ring
  have d₁ (x : ℝ) (hx : A / 2 < x) : deriv f x = c * x⁻¹ := by
    have hp : 0 < x := by linarith
    have he : f =ᶠ[nhds x] (fun y => c * Real.log y) := by
      filter_upwards [lt_mem_nhds hx] with y hy using hf y hy
    exact he.deriv_eq.trans ((Real.hasDerivAt_log hp.ne').const_mul c).deriv
  have d₂ (x : ℝ) (hx : A / 2 < x) : deriv (deriv f) x = -c / x ^ 2 := by
    have hp : 0 < x := by linarith
    have he : deriv f =ᶠ[nhds x] (fun y => c * y⁻¹) := by
      filter_upwards [lt_mem_nhds hx] with y hy using d₁ y hy
    rw [he.deriv_eq, ((hasDerivAt_inv hp.ne').const_mul c).deriv]
    field_simp
  refine ⟨f, hs, fun x hx => hf x (by linarith), fun x hx => ?_, fun x hx => d₂ x (by linarith)⟩
  rw [d₁ x (by linarith), div_eq_mul_inv]

private lemma norm_sum_ph_le {A B : ℕ} (hA : 1 ≤ A) (hB : B ≤ 2 * A) (v : ℝ) :
    ‖∑ m ∈ Ico A B, ph v m‖ ≤ 4100 * π * A / (1 + |v|) + 400 * √|v| := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hπ := Real.pi_pos
  have hπ1 : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hcard : ‖∑ m ∈ Ico A B, ph v m‖ ≤ A := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ph, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have : B - A ≤ A := by omega
    exact_mod_cast this
  have hsq0 : 0 ≤ 400 * √|v| := by positivity
  rcases eq_or_ne v 0 with rfl | hv
  · refine hcard.trans ?_
    simp only [abs_zero, add_zero, div_one, Real.sqrt_zero, mul_zero]
    nlinarith
  have hv0 : 0 < |v| := abs_pos.mpr hv
  set F := |v| / π with hFdef
  have hF : 0 < F := by positivity
  by_cases hFM : F ≤ (A : ℝ) ^ 2
  swap
  · push Not at hFM
    refine hcard.trans ?_
    have hAs : (A : ℝ) ≤ √F := by
      rw [Real.le_sqrt hA0.le hF.le]
      exact hFM.le
    have hFs : √F ≤ √|v| := Real.sqrt_le_sqrt (div_le_self hv0.le hπ1)
    have : 0 ≤ 4100 * π * A / (1 + |v|) := by positivity
    nlinarith [Real.sqrt_nonneg |v|]
  obtain ⟨f, hf, hfv, hf1, hf2⟩ := exists_log_phase hA0 (-(|v| / (2 * π)))
  have hd : ∀ x ∈ Set.Icc (A : ℝ) (2 * A), F / (1024 * A) ≤ -deriv f x ∧
      -deriv f x ≤ F / (2 * A) ∧ F / (1024 * A ^ 2) ≤ deriv (deriv f) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [hf1 x hx.1, hf2 x hx.1, hFdef]
    refine ⟨?_, ?_, ?_⟩
    · rw [neg_div, neg_neg, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 2 * π * x ≤ π * (1024 * (A : ℝ)) := by nlinarith [hx.2]
      exact mul_le_mul_of_nonneg_left h3 hv0.le
    · rw [neg_div, neg_neg, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : π * (2 * (A : ℝ)) ≤ 2 * π * x := by nlinarith [hx.1]
      exact mul_le_mul_of_nonneg_left h3 hv0.le
    · rw [neg_neg, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hx2 : x ^ 2 ≤ 4 * (A : ℝ) ^ 2 := by nlinarith [hx.2, hx.1]
      have h3 : 2 * π * x ^ 2 ≤ π * (1024 * (A : ℝ) ^ 2) := by nlinarith
      exact mul_le_mul_of_nonneg_left h3 hv0.le
  have key := norm_sum_phase_two_ranges hA hB hF hFM hf hd
  have hS : ‖∑ m ∈ Ico A B, ph v m‖ =
      ‖∑ n ∈ Ico A B, Complex.exp (2 * π * I * ((f n : ℝ) : ℂ))‖ := by
    have hterm : ∀ n ∈ Ico A B, Complex.exp (2 * π * I * ((f n : ℝ) : ℂ)) =
        cexp (↑(-(|v| * Real.log n)) * I) := by
      intro n hn
      have hn : (A : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      rw [hfv n hn]
      congr 1
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hterm]
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ph, abs_of_neg hneg]
      congr 1
      push_cast
      ring
    · rw [← RCLike.norm_conj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ph, ← Complex.exp_conj, abs_of_pos hpos]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
  rw [hS]
  split_ifs at key with hFA
  · have h1 : ‖∑ n ∈ Ico A B, Complex.exp (2 * π * I * ((f n : ℝ) : ℂ))‖ ≤ 2050 * A / F := by
      rw [le_div_iff₀ hF]
      exact key
    rw [← hS] at h1 ⊢
    have h2 : ‖∑ m ∈ Ico A B, ph v m‖ ≤ 4100 * π * A / (1 + |v|) := by
      rw [le_div_iff₀ (by positivity)]
      rcases le_or_gt |v| 1 with hv1 | hv1
      · nlinarith
      · have : 2050 * A / F = 2050 * π * A / |v| := by rw [hFdef]; field_simp
        rw [this, le_div_iff₀ hv0] at h1
        nlinarith
    linarith
  · refine key.trans ?_
    have hFs : √F ≤ √|v| := Real.sqrt_le_sqrt (div_le_self hv0.le hπ1)
    have : 0 ≤ 4100 * π * A / (1 + |v|) := by positivity
    nlinarith


private lemma sh_eq_Ico (M i : ℕ) : sh M i = Ico (2 ^ i) (min (2 ^ (i + 1)) (M + 1)) := by
  ext m
  simp only [sh, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hl := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    have hu := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    rw [h3] at hl hu
    exact ⟨hl, hu, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hm : m ≠ 0 := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)]
    exact ⟨h1, h2⟩

/-- The kernel of the shell weights. -/
private lemma norm_kernel_le (u : ℝ) (M : ℕ) (v : ℝ) :
    ‖∑ m ∈ Icc 1 M, (wt u m : ℂ) * ph v m‖ ≤
      (Nat.log 2 M + 1 : ℝ) * (4100 * π * Real.exp 1 * Mt u / (1 + |v|) +
        400 * Real.exp 1 * √|v|) := by
  rw [sum_shells]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i ∈ Finset.range (Nat.log 2 M + 1), ‖∑ m ∈ sh M i, (wt u m : ℂ) * ph v m‖ ≤
      4100 * π * Real.exp 1 * Mt u / (1 + |v|) + 400 * Real.exp 1 * √|v| := by
    intro i _
    have hω : ∑ m ∈ sh M i, (wt u m : ℂ) * ph v m = (ω u i : ℂ) * ∑ m ∈ sh M i, ph v m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      unfold wt
      rw [(mem_sh hm).2.2]
    rw [hω, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ω_pos u i).le, sh_eq_Ico]
    have hS := norm_sum_ph_le (A := 2 ^ i) (B := min (2 ^ (i + 1)) (M + 1)) Nat.one_le_two_pow
      ((min_le_left _ _).trans (le_of_eq (by ring))) v
    have h1 := ω_mul_pow_le u i
    have h2 := ω_le u i
    have h3 := (ω_pos u i).le
    have hv : 0 < 1 + |v| := by positivity
    calc ω u i * ‖∑ m ∈ Ico (2 ^ i) (min (2 ^ (i + 1)) (M + 1)), ph v m‖
        ≤ ω u i * (4100 * π * ((2 ^ i : ℕ) : ℝ) / (1 + |v|) + 400 * √|v|) :=
          mul_le_mul_of_nonneg_left hS h3
      _ = 4100 * π * (ω u i * 2 ^ i) / (1 + |v|) + ω u i * (400 * √|v|) := by push_cast; ring
      _ ≤ 4100 * π * (Real.exp 1 * Mt u) / (1 + |v|) + Real.exp 1 * (400 * √|v|) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### An integral form of the Halász–Montgomery inequality -/

private lemma integral_inv_one_add (L : ℝ) (hL : 0 ≤ L) :
    ∫ s in (0 : ℝ)..L, (1 + s)⁻¹ = Real.log (1 + L) := by
  have h := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (1 : ℝ) (a := 0) (b := L)
  rw [h, add_zero, integral_inv_of_pos one_pos (by linarith), div_one]

private lemma setIntegral_inv_le {a T₀ t : ℝ} (ht : t ∈ Set.Icc a (a + T₀)) :
    ∫ t' in Set.Icc a (a + T₀), (1 + |t - t'|)⁻¹ ≤ 2 * Real.log (1 + T₀) := by
  have hle : a ≤ a + T₀ := ht.1.trans ht.2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hc : Continuous fun t' : ℝ => (1 + |t - t'|)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ t' in a..t, (1 + |t - t'|)⁻¹ = Real.log (1 + (t - a)) := by
    rw [intervalIntegral.integral_congr (g := fun t' => (1 + (t - t'))⁻¹) (fun x hx => by
      rw [Set.uIcc_of_le ht.1] at hx
      simp only
      rw [abs_of_nonneg (by linarith [hx.2])])]
    rw [intervalIntegral.integral_comp_sub_left (fun s => (1 + s)⁻¹) t, sub_self]
    exact integral_inv_one_add _ (by linarith [ht.1])
  have h2 : ∫ t' in t..a + T₀, (1 + |t - t'|)⁻¹ = Real.log (1 + (a + T₀ - t)) := by
    rw [intervalIntegral.integral_congr (g := fun t' => (1 + (t' - t))⁻¹) (fun x hx => by
      rw [Set.uIcc_of_le ht.2] at hx
      simp only
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])])]
    rw [intervalIntegral.integral_comp_sub_right (fun s => (1 + s)⁻¹) t, sub_self]
    exact integral_inv_one_add _ (by linarith [ht.2])
  rw [h1, h2]
  have l1 : Real.log (1 + (t - a)) ≤ Real.log (1 + T₀) :=
    Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
  have l2 : Real.log (1 + (a + T₀ - t)) ≤ Real.log (1 + T₀) :=
    Real.log_le_log (by linarith [ht.2]) (by linarith [ht.1])
  linarith

/-- **Integral Halász–Montgomery inequality.** For `0 < T₀`, `0 ≤ c₁`, `0 ≤ c₂`, and a positive
threshold `0 < W`, if the kernel of the positive weights is bounded by `c₁/(1+|v|) + c₂ √|v|`
and `G c₂ √T₀ ≤ W²/2`, then any measurable set `E` in an interval of length `T₀` where the
Dirichlet polynomial has size at least `W` has measure at most `4 G c₁ log(1 + T₀) / W²`. -/
private lemma halasz {S : Finset ℕ} (b : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ m ∈ S, 0 < w m)
    {a T₀ c₁ c₂ W : ℝ} (hT₀ : 0 < T₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hW : 0 < W)
    (hK : ∀ v : ℝ, ‖∑ m ∈ S, (w m : ℂ) * ph v m‖ ≤ c₁ / (1 + |v|) + c₂ * √|v|)
    (hG : (∑ m ∈ S, ‖b m‖ ^ 2 / w m) * (c₂ * √T₀) ≤ W ^ 2 / 2)
    {E : Set ℝ} (hEm : MeasurableSet E) (hE : E ⊆ Set.Icc a (a + T₀))
    (hlarge : ∀ t ∈ E, W ≤ ‖∑ m ∈ S, b m * ph t m‖) :
    volume.real E ≤ 4 * (∑ m ∈ S, ‖b m‖ ^ 2 / w m) * (c₁ * Real.log (1 + T₀)) / W ^ 2 := by
  classical
  set G := ∑ m ∈ S, ‖b m‖ ^ 2 / w m with hGdef
  set D : ℝ → ℂ := fun t => ∑ m ∈ S, b m * ph t m with hDdef
  set K : ℝ → ℂ := fun v => ∑ m ∈ S, (w m : ℂ) * ph v m with hKdef
  set μ : Measure ℝ := volume.restrict E with hμ
  have hEfin : volume E < ⊤ := (measure_mono hE).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hEfin.ne
  have hphc : ∀ m, Continuous fun t => ph t m := fun m => by unfold ph; fun_prop
  have hDc : Continuous D := continuous_finsetSum _ fun m _ => continuous_const.mul (hphc m)
  have hKc : Continuous K := continuous_finsetSum _ fun m _ => continuous_const.mul (hphc m)
  set B := ∑ m ∈ S, ‖b m‖ with hB
  have hDb : ∀ t, ‖D t‖ ≤ B := fun t => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun m _ => by rw [norm_mul, norm_ph, mul_one])
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => norm_nonneg _
  set BK := ∑ m ∈ S, ‖(w m : ℂ)‖ with hBK
  have hKb : ∀ v, ‖K v‖ ≤ BK := fun v => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun m _ => by rw [norm_mul, norm_ph, mul_one])
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun m hm => div_nonneg (by positivity) (hw m hm).le
  set J := ∫ t, ‖D t‖ ^ 2 ∂μ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  have hiD : Integrable (fun t => ‖D t‖) μ := Integrable.of_bound hDc.norm.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun t => by rw [norm_norm]; exact hDb t)
  have hiD2 : Integrable (fun t => ‖D t‖ ^ 2) μ :=
    Integrable.of_bound (hDc.norm.pow 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hDb t) 2)
  let f : ℕ → ℝ → ℂ := fun m t => ph t m * conj (D t)
  have hfc : ∀ m, Continuous (f m) := fun m => (hphc m).mul (Complex.continuous_conj.comp hDc)
  have hfb : ∀ m t, ‖f m t‖ ≤ B := fun m t => by
    simp only [f]
    rw [norm_mul, norm_ph, one_mul, RCLike.norm_conj]
    exact hDb t
  have hfi : ∀ m, Integrable (f m) μ := fun m =>
    Integrable.of_bound (hfc m).aestronglyMeasurable B (Filter.Eventually.of_forall (hfb m))
  let X : ℕ → ℂ := fun m => ∫ t, f m t ∂μ
  have h1 : ((J : ℝ) : ℂ) = ∑ m ∈ S, b m * X m := by
    rw [hJ, ← integral_complex_ofReal]
    have hpt : ∀ t, ((‖D t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ S, b m * f m t := by
      intro t
      have hD : D t = ∑ m ∈ S, b m * ph t m := rfl
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      nth_rewrite 1 [hD]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by simp only [f]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun m _ => (hfi m).const_mul _)]
    exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  have h2 : J ≤ ∑ m ∈ S, ‖b m‖ * ‖X m‖ := by
    have : J = ‖((J : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hJ0]
    rw [this, h1]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => norm_mul _ _))
  have h3 : (∑ m ∈ S, ‖b m‖ * ‖X m‖) ^ 2 ≤ G * ∑ m ∈ S, w m * ‖X m‖ ^ 2 := by
    have he : ∑ m ∈ S, ‖b m‖ * ‖X m‖ =
        ∑ m ∈ S, (‖b m‖ / √(w m)) * (√(w m) * ‖X m‖) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have := Real.sqrt_pos.mpr (hw m hm)
      field_simp
    rw [he]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans (le_of_eq ?_)
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [div_pow, Real.sq_sqrt (hw m hm).le]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [mul_pow, Real.sq_sqrt (hw m hm).le]
  have hphsub : ∀ m (x y : ℝ), ph x m * conj (ph y m) = ph (x - y) m := by
    intro m x y
    unfold ph
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hX2 : ∀ m, ((‖X m‖ ^ 2 : ℝ) : ℂ) = ∫ z, f m z.1 * conj (f m z.2) ∂(μ.prod μ) := by
    intro m
    rw [integral_prod_mul (f := f m) (g := fun t => conj (f m t)), integral_conj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ∑ m ∈ S, w m * ‖X m‖ ^ 2 ≤
      ∫ z, ‖D z.1‖ * ‖D z.2‖ * ‖K (z.1 - z.2)‖ ∂(μ.prod μ) := by
    have hsum : ((∑ m ∈ S, w m * ‖X m‖ ^ 2 : ℝ) : ℂ) =
        ∫ z, conj (D z.1) * D z.2 * K (z.1 - z.2) ∂(μ.prod μ) := by
      push_cast
      have hterm : ∀ m ∈ S, (w m : ℂ) * ((‖X m‖ : ℂ) ^ 2) =
          ∫ z, (w m : ℂ) * (f m z.1 * conj (f m z.2)) ∂(μ.prod μ) := by
        intro m _
        rw [integral_const_mul, ← hX2 m]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
      · congr 1
        funext z
        change _ = conj (D z.1) * D z.2 * ∑ m ∈ S, (w m : ℂ) * ph (z.1 - z.2) m
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [f]
        rw [map_mul, Complex.conj_conj, ← hphsub m z.1 z.2]
        ring
      · intro m _
        refine Integrable.of_bound (by
          apply Continuous.aestronglyMeasurable
          exact continuous_const.mul (((hfc m).comp continuous_fst).mul
            (Complex.continuous_conj.comp ((hfc m).comp continuous_snd))))
          (‖(w m : ℂ)‖ * (B * B)) (Filter.Eventually.of_forall fun z => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hfb m z.1) (hfb m z.2) (norm_nonneg _) hB0)
          (norm_nonneg _)
    have hn := norm_integral_le_integral_norm (μ := μ.prod μ)
      (fun z => conj (D z.1) * D z.2 * K (z.1 - z.2))
    rw [← hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun m hm =>
      mul_nonneg (hw m hm).le (by positivity))] at hn
    refine hn.trans (le_of_eq ?_)
    congr 1
    funext z
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  -- the kernel splits on `E × E`
  have hEE : ∀ᵐ z ∂(μ.prod μ), z ∈ E ×ˢ E := by
    rw [hμ, Measure.prod_restrict]
    exact ae_restrict_mem (hEm.prod hEm)
  set k : ℝ → ℝ := fun v => c₁ / (1 + |v|) with hkdef
  have hk0 : ∀ v, 0 ≤ k v := fun v => div_nonneg hc₁ (by positivity)
  have hkc : Continuous k := continuous_const.div (by fun_prop) (fun v => by positivity)
  have hkb : ∀ v, k v ≤ c₁ := fun v => div_le_self hc₁ (by linarith [abs_nonneg v])
  have hDD : Continuous fun z : ℝ × ℝ => ‖D z.1‖ * ‖D z.2‖ :=
    (hDc.comp continuous_fst).norm.mul (hDc.comp continuous_snd).norm
  have hDDb : ∀ z : ℝ × ℝ, ‖‖D z.1‖ * ‖D z.2‖‖ ≤ B * B := fun z => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hDb _) (hDb _) (norm_nonneg _) hB0
  have hi_DD : Integrable (fun z : ℝ × ℝ => ‖D z.1‖ * ‖D z.2‖) (μ.prod μ) :=
    Integrable.of_bound hDD.aestronglyMeasurable _ (Filter.Eventually.of_forall hDDb)
  have hi_DDk : Integrable (fun z : ℝ × ℝ => ‖D z.1‖ * ‖D z.2‖ * k (z.1 - z.2)) (μ.prod μ) := by
    refine Integrable.of_bound (hDD.mul (hkc.comp (by fun_prop))).aestronglyMeasurable
      (B * B * c₁) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hk0 _)]
    exact mul_le_mul (hDDb z) (hkb _) (hk0 _) (by positivity)
  have h5 : ∫ z, ‖D z.1‖ * ‖D z.2‖ * ‖K (z.1 - z.2)‖ ∂(μ.prod μ) ≤
      ∫ z, ‖D z.1‖ * ‖D z.2‖ * k (z.1 - z.2) ∂(μ.prod μ) +
        c₂ * √T₀ * ∫ z, ‖D z.1‖ * ‖D z.2‖ ∂(μ.prod μ) := by
    rw [← integral_const_mul, ← integral_add hi_DDk (hi_DD.const_mul _)]
    apply integral_mono_ae
    · refine Integrable.of_bound (hDD.mul (hKc.comp (by fun_prop)).norm).aestronglyMeasurable
        (B * B * BK) (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_norm]
      exact mul_le_mul (hDDb z) (hKb _) (norm_nonneg _) (by positivity)
    · exact hi_DDk.add (hi_DD.const_mul _)
    · filter_upwards [hEE] with z hz
      obtain ⟨h1', h2'⟩ := Set.mem_prod.mp hz
      have ha := hE h1'
      have hb := hE h2'
      have hv : |z.1 - z.2| ≤ T₀ := by
        rw [abs_le]
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have hKz := hK (z.1 - z.2)
      have hs : √|z.1 - z.2| ≤ √T₀ := Real.sqrt_le_sqrt hv
      have hDD0 : 0 ≤ ‖D z.1‖ * ‖D z.2‖ := by positivity
      have hK' : ‖K (z.1 - z.2)‖ ≤ k (z.1 - z.2) + c₂ * √T₀ :=
        hKz.trans (by simp only [k]; gcongr)
      calc ‖D z.1‖ * ‖D z.2‖ * ‖K (z.1 - z.2)‖
          ≤ ‖D z.1‖ * ‖D z.2‖ * (k (z.1 - z.2) + c₂ * √T₀) :=
            mul_le_mul_of_nonneg_left hK' hDD0
        _ = _ := by ring
  -- the constant part
  have h6 : ∫ z, ‖D z.1‖ * ‖D z.2‖ ∂(μ.prod μ) ≤ volume.real E * J := by
    rw [integral_prod_mul (f := fun t => ‖D t‖) (g := fun t => ‖D t‖)]
    have hp := pow_integral_le (μ := μ) (g := fun _ => (1 : ℝ)) (φ := fun t => ‖D t‖)
      (fun _ => zero_le_one) (fun _ => norm_nonneg _) (p := 2) (by norm_num)
      (integrable_const _) (by simpa using hiD) (by simpa using hiD2)
    simp only [one_mul, integral_const, smul_eq_mul, mul_one,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hp
    have hμu : μ.real Set.univ = volume.real E := measureReal_restrict_apply_univ E
    rw [← sq]
    calc (∫ x, ‖D x‖ ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, ‖D x‖ ^ 2 ∂μ := hp
      _ = volume.real E * J := by rw [hμu]
  -- the Schur test
  have hinner : ∀ t ∈ E, ∫ t', k (t - t') ∂μ ≤ 2 * c₁ * Real.log (1 + T₀) := by
    intro t ht
    have hIcc : ∫ t' in Set.Icc a (a + T₀), k (t - t') ≤ 2 * c₁ * Real.log (1 + T₀) := by
      simp only [k, div_eq_mul_inv]
      rw [integral_const_mul]
      have := setIntegral_inv_le (hE ht)
      nlinarith
    refine le_trans ?_ hIcc
    exact setIntegral_mono_set ((hkc.comp (continuous_const.sub continuous_id)).integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ => hk0 _)
      (Filter.Eventually.of_forall (fun x (hx : x ∈ E) => hE hx) : E ≤ᵐ[volume] Set.Icc a (a + T₀))
  have hinner' : ∀ t' ∈ E, ∫ t, k (t - t') ∂μ ≤ 2 * c₁ * Real.log (1 + T₀) := by
    intro t' ht'
    have : (fun t => k (t - t')) = fun t => k (t' - t) := by
      funext t
      simp only [k]
      rw [abs_sub_comm]
    rw [this]
    exact hinner t' ht'
  have hik : ∀ t, Integrable (fun t' => k (t - t')) μ := fun t =>
    Integrable.of_bound (hkc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable c₁
      (Filter.Eventually.of_forall fun t' => by
        rw [Real.norm_of_nonneg (hk0 _)]
        exact hkb _)
  have hik' : ∀ t', Integrable (fun t => k (t - t')) μ := fun t' =>
    Integrable.of_bound (hkc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable c₁
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (hk0 _)]
        exact hkb _)
  have hi1 : Integrable (fun z : ℝ × ℝ => ‖D z.1‖ ^ 2 * k (z.1 - z.2)) (μ.prod μ) := by
    refine Integrable.of_bound (((hDc.comp continuous_fst).norm.pow 2).mul
      (hkc.comp (by fun_prop))).aestronglyMeasurable (B ^ 2 * c₁)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hk0 _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDb _) 2) (hkb _) (hk0 _) (by positivity)
  have hi2 : Integrable (fun z : ℝ × ℝ => ‖D z.2‖ ^ 2 * k (z.1 - z.2)) (μ.prod μ) := by
    refine Integrable.of_bound (((hDc.comp continuous_snd).norm.pow 2).mul
      (hkc.comp (by fun_prop))).aestronglyMeasurable (B ^ 2 * c₁)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hk0 _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDb _) 2) (hkb _) (hk0 _) (by positivity)
  have hS1 : ∫ z, ‖D z.1‖ ^ 2 * k (z.1 - z.2) ∂(μ.prod μ) ≤
      2 * c₁ * Real.log (1 + T₀) * J := by
    rw [integral_prod _ hi1]
    simp_rw [integral_const_mul]
    rw [hJ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (by positivity) (integral_nonneg fun _ => hk0 _)) (hiD2.const_mul _) ?_
    filter_upwards [ae_restrict_mem hEm] with t ht
    calc ‖D t‖ ^ 2 * ∫ t', k (t - t') ∂μ ≤ ‖D t‖ ^ 2 * (2 * c₁ * Real.log (1 + T₀)) :=
          mul_le_mul_of_nonneg_left (hinner t ht) (by positivity)
      _ = _ := by ring
  have hS2 : ∫ z, ‖D z.2‖ ^ 2 * k (z.1 - z.2) ∂(μ.prod μ) ≤
      2 * c₁ * Real.log (1 + T₀) * J := by
    rw [integral_prod_symm _ hi2]
    simp_rw [integral_const_mul]
    rw [hJ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (by positivity) (integral_nonneg fun _ => hk0 _)) (hiD2.const_mul _) ?_
    filter_upwards [ae_restrict_mem hEm] with t' ht'
    calc ‖D t'‖ ^ 2 * ∫ t, k (t - t') ∂μ ≤ ‖D t'‖ ^ 2 * (2 * c₁ * Real.log (1 + T₀)) :=
          mul_le_mul_of_nonneg_left (hinner' t' ht') (by positivity)
      _ = _ := by ring
  have hS : ∫ z, ‖D z.1‖ * ‖D z.2‖ * k (z.1 - z.2) ∂(μ.prod μ) ≤
      2 * c₁ * Real.log (1 + T₀) * J := by
    have hle : ∫ z, ‖D z.1‖ * ‖D z.2‖ * k (z.1 - z.2) ∂(μ.prod μ) ≤
        ∫ z, ((‖D z.1‖ ^ 2 * k (z.1 - z.2)) / 2 + (‖D z.2‖ ^ 2 * k (z.1 - z.2)) / 2)
          ∂(μ.prod μ) := by
      refine integral_mono hi_DDk ((hi1.div_const 2).add (hi2.div_const 2)) fun z => ?_
      have hkz := hk0 (z.1 - z.2)
      nlinarith [mul_nonneg (sq_nonneg (‖D z.1‖ - ‖D z.2‖)) hkz]
    rw [integral_add (hi1.div_const 2) (hi2.div_const 2), integral_div, integral_div] at hle
    linarith
  -- combine
  set A := 2 * c₁ * Real.log (1 + T₀) with hA
  have hlogT : 0 ≤ Real.log (1 + T₀) := Real.log_nonneg (by linarith)
  have hA0 : 0 ≤ A := by positivity
  have hvol0 : 0 ≤ volume.real E := measureReal_nonneg
  have hJ2 : J ^ 2 ≤ G * (A * J + c₂ * √T₀ * (volume.real E * J)) := by
    have e1 := pow_le_pow_left₀ hJ0 h2 2
    have e2 : ∑ m ∈ S, w m * ‖X m‖ ^ 2 ≤ A * J + c₂ * √T₀ * (volume.real E * J) := by
      have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c₂ * √T₀)
      linarith [h4, h5, hS]
    calc J ^ 2 ≤ _ := e1
      _ ≤ _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 hG0
  have hJle : J ≤ G * (A + c₂ * √T₀ * volume.real E) := by
    rcases hJ0.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · have : J * J ≤ (G * (A + c₂ * √T₀ * volume.real E)) * J := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have hWJ : W ^ 2 * volume.real E ≤ J := by
    have hm := setIntegral_mono_on (μ := volume) (s := E) (f := fun _ => W ^ 2)
      (g := fun t => ‖D t‖ ^ 2) (hf := (integrable_const (W ^ 2) : Integrable _ μ))
      (hg := hiD2) hEm (fun t ht => pow_le_pow_left₀ hW.le (hlarge t ht) 2)
    rw [setIntegral_const, smul_eq_mul] at hm
    linarith
  have hfin : W ^ 2 / 2 * volume.real E ≤ G * A := by
    have := mul_le_mul_of_nonneg_right hG hvol0
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc volume.real E * W ^ 2 = 2 * (W ^ 2 / 2 * volume.real E) := by ring
    _ ≤ 2 * (G * A) := by linarith
    _ = 4 * G * (c₁ * Real.log (1 + T₀)) := by rw [hA]; ring


/-! ### Dyadic level sets -/

private lemma level_pointwise {x W₁ : ℝ} (hx : 0 ≤ x) (hW₁ : 0 < W₁) (K : ℕ) :
    x ^ 4 ≤ W₁ ^ 2 * x ^ 2 + ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 *
      (if W₁ * 2 ^ k ≤ x then 1 else 0) + x ^ 6 / (W₁ * 2 ^ K) ^ 2 := by
  classical
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 *
      (if W₁ * 2 ^ k ≤ x then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have h6 : 0 ≤ x ^ 6 / (W₁ * 2 ^ K) ^ 2 := by positivity
  have h2 : 0 ≤ W₁ ^ 2 * x ^ 2 := by positivity
  by_cases hlow : x < W₁
  · have hx2 : x ^ 2 ≤ W₁ ^ 2 := pow_le_pow_left₀ hx hlow.le 2
    have : x ^ 4 ≤ W₁ ^ 2 * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
      nlinarith
    linarith
  push Not at hlow
  by_cases hhigh : W₁ * 2 ^ K ≤ x
  · have hpos : 0 < W₁ * 2 ^ K := by positivity
    have : x ^ 4 ≤ x ^ 6 / (W₁ * 2 ^ K) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h := pow_le_pow_left₀ hpos.le hhigh 2
      have := mul_le_mul_of_nonneg_left h (pow_nonneg hx 4)
      nlinarith
    linarith
  push Not at hhigh
  have hex : ∃ k : ℕ, x < W₁ * 2 ^ (k + 1) := ⟨K, by
    have : W₁ * 2 ^ K ≤ W₁ * 2 ^ (K + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hW₁.le
    linarith⟩
  set k := Nat.find hex with hkdef
  have hk : x < W₁ * 2 ^ (k + 1) := Nat.find_spec hex
  have hk' : W₁ * 2 ^ k ≤ x := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero, mul_one]
      exact hlow
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this
      rwa [show k - 1 + 1 = k by omega] at this
  have hkK : k < K := by
    by_contra h
    push Not at h
    have : W₁ * 2 ^ K ≤ W₁ * 2 ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hW₁.le
    linarith
  have hterm : x ^ 4 ≤ (W₁ * 2 ^ (k + 1)) ^ 4 * (if W₁ * 2 ^ k ≤ x then 1 else 0) := by
    simp only [hk', ↓reduceIte, mul_one]
    exact pow_le_pow_left₀ hx hk.le 4
  have hle := Finset.single_le_sum (f := fun j => (W₁ * 2 ^ (j + 1)) ^ 4 *
    (if W₁ * 2 ^ j ≤ x then (1 : ℝ) else 0))
    (fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (Finset.mem_range.mpr hkK)
  linarith

private lemma level_decomp {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {a b W₁ : ℝ}
    (hab : a ≤ b) (hW₁ : 0 < W₁) (K : ℕ) :
    ∫ t in a..b, f t ^ 4 ≤ W₁ ^ 2 * (∫ t in a..b, f t ^ 2) +
      ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 *
        volume.real (Set.Ioc a b ∩ {t | W₁ * 2 ^ k ≤ f t}) +
      (∫ t in a..b, f t ^ 6) / (W₁ * 2 ^ K) ^ 2 := by
  classical
  have hmeas : ∀ k : ℕ, MeasurableSet {t | W₁ * 2 ^ k ≤ f t} := fun k =>
    measurableSet_le measurable_const hf.measurable
  let ind : ℕ → ℝ → ℝ := fun k => {t | W₁ * 2 ^ k ≤ f t}.indicator (fun _ => (1 : ℝ))
  have hind : ∀ k, IntervalIntegrable (ind k) volume a b := fun k => by
    rw [intervalIntegrable_iff]
    exact ((continuous_const (y := (1 : ℝ))).integrableOn_uIoc).indicator (hmeas k)
  have hindv : ∀ k, ∫ t in a..b, ind k t = volume.real (Set.Ioc a b ∩ {t | W₁ * 2 ^ k ≤ f t}) :=
    fun k => by
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator (hmeas k), setIntegral_const,
        smul_eq_mul, mul_one]
  have hpt : ∀ t, f t ^ 4 ≤ W₁ ^ 2 * f t ^ 2 + ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 *
      ind k t + f t ^ 6 / (W₁ * 2 ^ K) ^ 2 := by
    intro t
    have := level_pointwise (hf0 t) hW₁ K
    simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq]
    exact this
  have hi2 : IntervalIntegrable (fun t => W₁ ^ 2 * f t ^ 2) volume a b :=
    (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
  have hisum : IntervalIntegrable (fun t => ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 * ind k t)
      volume a b := by
    have : (fun t => ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 * ind k t) =
        ∑ k ∈ Finset.range K, fun t => (W₁ * 2 ^ (k + 1)) ^ 4 * ind k t := by
      funext t
      simp
    rw [this]
    exact IntervalIntegrable.sum _ fun k _ => (hind k).const_mul _
  have hi6 : IntervalIntegrable (fun t => f t ^ 6 / (W₁ * 2 ^ K) ^ 2) volume a b :=
    ((hf.pow 6).div_const _).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on hab (f := fun t => f t ^ 4)
    ((hf.pow 4).intervalIntegrable _ _)
    ((hi2.add hisum).add hi6) (fun t _ => hpt t)
  rw [intervalIntegral.integral_add (hi2.add hisum) hi6, intervalIntegral.integral_add hi2 hisum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun k _ => (hind k).const_mul _), intervalIntegral.integral_div] at hm
  simp_rw [intervalIntegral.integral_const_mul, hindv] at hm
  exact hm

/-- Cover an interval by subintervals of length `T₀`. -/
private lemma cover_le {E : Set ℝ} {a L T₀ β : ℝ} (hT₀ : 0 < T₀) (hL : 0 ≤ L)
    (hE : E ⊆ Set.Icc a (a + L))
    (h : ∀ j : ℕ, volume.real (E ∩ Set.Icc (a + j * T₀) (a + (j + 1) * T₀)) ≤ β) :
    volume.real E ≤ (L / T₀ + 1) * β := by
  have hβ : 0 ≤ β := measureReal_nonneg.trans (h 0)
  set n := ⌊L / T₀⌋₊
  have hsub : E ⊆ ⋃ j ∈ Finset.range (n + 1), E ∩ Set.Icc (a + j * T₀) (a + (j + 1) * T₀) := by
    intro t ht
    have hta := hE ht
    set j := ⌊(t - a) / T₀⌋₊
    have h0 : 0 ≤ (t - a) / T₀ := div_nonneg (by linarith [hta.1]) hT₀.le
    have hj1 : (j : ℝ) ≤ (t - a) / T₀ := Nat.floor_le h0
    have hj2 : (t - a) / T₀ < j + 1 := Nat.lt_floor_add_one _
    have hjn : j ≤ n := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hta.2])
      hT₀.le)
    simp only [Set.mem_iUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ht, ?_, ?_⟩
    · rw [le_div_iff₀ hT₀] at hj1
      linarith
    · rw [div_lt_iff₀ hT₀] at hj2
      linarith
  have hfin : volume (⋃ j ∈ Finset.range (n + 1),
      E ∩ Set.Icc (a + j * T₀) (a + (j + 1) * T₀)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := a) (b := a + L)).ne (measure_mono ?_)
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨j, _, htE, _⟩ := ht
    exact hE htE
  calc volume.real E ≤ volume.real (⋃ j ∈ Finset.range (n + 1),
        E ∩ Set.Icc (a + j * T₀) (a + (j + 1) * T₀)) := measureReal_mono hsub hfin
    _ ≤ ∑ j ∈ Finset.range (n + 1), volume.real (E ∩ Set.Icc (a + j * T₀) (a + (j + 1) * T₀)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), β := Finset.sum_le_sum fun j _ => h j
    _ = (n + 1) * β := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (L / T₀ + 1) * β := by
        apply mul_le_mul_of_nonneg_right _ hβ
        have := Nat.floor_le (div_nonneg hL hT₀.le)
        linarith


/-! ### The eighth moment of a piece -/

private lemma log_facts {X : ℝ} (hX : Real.exp 1 ≤ X) :
    1 ≤ ⌊64 * X⌋₊ * ⌊64 * X⌋₊ ∧
    Real.log ((⌊64 * X⌋₊ * ⌊64 * X⌋₊ : ℕ) : ℝ) ≤ 12 * Real.log X ∧
    Real.log (2 * ((⌊64 * X⌋₊ * ⌊64 * X⌋₊ : ℕ) : ℝ)) ≤ 13 * Real.log X ∧
    (Nat.log 2 (⌊64 * X⌋₊ * ⌊64 * X⌋₊) : ℝ) + 1 ≤ 25 * Real.log X := by
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL : 1 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hX
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp zero_le_one) hX
  set N := ⌊64 * X⌋₊
  have hN : 1 ≤ N := one_le_floor hX1
  have hM : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hNle : (N : ℝ) ≤ 64 * X := Nat.floor_le (by positivity)
  have hM1 : (1 : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hM
  have hMle : ((N * N : ℕ) : ℝ) ≤ (64 * X) ^ 2 := by
    push_cast
    rw [sq]
    exact mul_le_mul hNle hNle (by positivity) (by positivity)
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have hlog64 : Real.log 64 ≤ 5 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hlogM : Real.log ((N * N : ℕ) : ℝ) ≤ 12 * Real.log X := by
    calc Real.log ((N * N : ℕ) : ℝ) ≤ Real.log ((64 * X) ^ 2) := Real.log_le_log (by linarith) hMle
      _ = 2 * (Real.log 64 + Real.log X) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) hX0.ne']
          push_cast
          ring
      _ ≤ 12 * Real.log X := by linarith
  refine ⟨hM, hlogM, ?_, ?_⟩
  · rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  · have hp : ((2 ^ Nat.log 2 (N * N) : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hl : (Nat.log 2 (N * N) : ℝ) * Real.log 2 ≤ Real.log ((N * N : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hp
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    have h3 : (Nat.log 2 (N * N) : ℝ) * 0.69 ≤ (Nat.log 2 (N * N) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

private lemma G_le (X u : ℝ) (M : ℕ) :
    ∑ m ∈ Icc 1 M, ‖sqc X u m‖ ^ 2 / wt u m ≤ (1 + Real.log M) ^ 4 := by
  have h := DirichletPolynomial.sum_divisor_pow_div_le 2 M
  norm_num at h
  refine le_trans (Finset.sum_le_sum fun m hm => ?_) h
  have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [div_le_iff₀ (wt_pos u m)]
  refine (norm_sqc_sq_le X u hm0).trans ?_
  exact mul_le_mul_of_nonneg_left (gauss_le_wt u hm0) (by positivity)

private lemma kernel_form (u : ℝ) (M : ℕ) (v : ℝ) :
    ‖∑ m ∈ Icc 1 M, (wt u m : ℂ) * ph v m‖ ≤
      ((Nat.log 2 M + 1 : ℝ) * (4100 * π * Real.exp 1 * Mt u)) / (1 + |v|) +
        ((Nat.log 2 M + 1 : ℝ) * (400 * Real.exp 1)) * √|v| := by
  refine (norm_kernel_le u M v).trans (le_of_eq ?_)
  ring

private lemma large_vol (X u : ℝ) (hX : 1 ≤ X) {c₁ c₂ G' W : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hW : 0 < W)
    (hK : ∀ v : ℝ, ‖∑ m ∈ Icc 1 (⌊64 * X⌋₊ * ⌊64 * X⌋₊), (wt u m : ℂ) * ph v m‖ ≤
      c₁ / (1 + |v|) + c₂ * √|v|)
    (hG' : ∑ m ∈ Icc 1 (⌊64 * X⌋₊ * ⌊64 * X⌋₊), ‖sqc X u m‖ ^ 2 / wt u m ≤ G')
    (hG'1 : 1 ≤ G') :
    volume.real (Set.Ioc X (2 * X) ∩ {t | W ≤ ‖piece X u t‖ ^ 2}) ≤
      (X / ((W ^ 2 / (2 * G' * c₂)) ^ 2) + 1) *
        (4 * G' * (c₁ * Real.log (1 + (W ^ 2 / (2 * G' * c₂)) ^ 2)) / W ^ 2) := by
  set T₀ := (W ^ 2 / (2 * G' * c₂)) ^ 2 with hT₀
  have hG'0 : 0 < G' := by linarith
  have hT₀pos : 0 < T₀ := by positivity
  set S := Icc 1 (⌊64 * X⌋₊ * ⌊64 * X⌋₊) with hS
  set G := ∑ m ∈ S, ‖sqc X u m‖ ^ 2 / wt u m with hGdef
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun m _ => div_nonneg (by positivity) (wt_pos u m).le
  have hcont : Continuous fun t => ‖piece X u t‖ ^ 2 :=
    ((continuous_piece X).comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have hEm : MeasurableSet {t | W ≤ ‖piece X u t‖ ^ 2} :=
    measurableSet_le measurable_const hcont.measurable
  apply cover_le hT₀pos (by linarith : (0 : ℝ) ≤ X)
  · intro t ht
    exact ⟨ht.1.1.le, by linarith [ht.1.2]⟩
  · intro j
    have hsqrt : √T₀ = W ^ 2 / (2 * G' * c₂) := by rw [hT₀, Real.sqrt_sq (by positivity)]
    have hGc : G * (c₂ * √T₀) ≤ W ^ 2 / 2 := by
      rw [hsqrt]
      have he : G * (c₂ * (W ^ 2 / (2 * G' * c₂))) = G / G' * (W ^ 2 / 2) := by
        field_simp
      rw [he]
      have h1 : G / G' ≤ 1 := (div_le_one hG'0).mpr hG'
      have h2 : 0 ≤ W ^ 2 / 2 := by positivity
      nlinarith
    have h := halasz (S := S) (sqc X u) (wt u) (fun m _ => wt_pos u m) (a := X + j * T₀)
      (E := Set.Ioc X (2 * X) ∩ {t | W ≤ ‖piece X u t‖ ^ 2} ∩
        Set.Icc (X + j * T₀) (X + (j + 1) * T₀))
      hT₀pos hc₁ hc₂.le hW hK hGc
      ((measurableSet_Ioc.inter hEm).inter measurableSet_Icc)
      (fun t ht => ⟨ht.2.1, by linarith [ht.2.2]⟩)
      (fun t ht => by
        rw [← piece_sq, norm_pow]
        exact ht.1.2)
    refine h.trans ?_
    have hlog : 0 ≤ Real.log (1 + T₀) := Real.log_nonneg (by linarith)
    gcongr

private lemma geom_inv (W₁ : ℝ) (hW₁ : 0 < W₁) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / (W₁ * 2 ^ k) ^ 2 ≤ 4 / 3 / W₁ ^ 2 := by
  have he : ∑ k ∈ Finset.range K, 1 / (W₁ * 2 ^ k) ^ 2 =
      1 / W₁ ^ 2 * ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow]
    norm_num
    ring
  rw [he, geom_sum_eq (by norm_num)]
  have h4 : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
  have : ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  calc 1 / W₁ ^ 2 * (((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1)) ≤ 1 / W₁ ^ 2 * (4 / 3) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 4 / 3 / W₁ ^ 2 := by ring

private lemma geom_sq (W₁ W₂ : ℝ) (hW₁ : 0 < W₁) (K : ℕ)
    (hK : ∀ k < K, W₁ * 2 ^ k < W₂) :
    ∑ k ∈ Finset.range K, (W₁ * 2 ^ k) ^ 2 ≤ 4 / 3 * W₂ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  have he : ∑ k ∈ Finset.range K, (W₁ * 2 ^ k) ^ 2 =
      W₁ ^ 2 * ∑ k ∈ Finset.range K, (4 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  rw [he, geom_sum_eq (by norm_num)]
  have hlast := hK (K - 1) (by omega)
  have hW2 : 0 < W₂ := lt_of_le_of_lt (by positivity) hlast
  have hsq : (W₁ * 2 ^ (K - 1)) ^ 2 ≤ W₂ ^ 2 := pow_le_pow_left₀ (by positivity) hlast.le 2
  have h4K : (4 : ℝ) ^ K = 4 * (2 ^ (K - 1)) ^ 2 := by
    rw [← pow_mul, show (K - 1) * 2 = 2 * (K - 1) by ring, pow_mul]
    norm_num
    rw [← pow_succ']
    congr 1
    omega
  rw [h4K]
  have : W₁ ^ 2 * ((4 * (2 ^ (K - 1)) ^ 2 - 1) / (4 - 1)) ≤ 4 / 3 * (W₁ * 2 ^ (K - 1)) ^ 2 := by
    rw [mul_pow]
    have : 0 ≤ W₁ ^ 2 := by positivity
    nlinarith
  linarith


/-- The contribution of one dyadic threshold `W` of the large values range. -/
private lemma term_k_bound (X u : ℝ) (hX2 : 2 ≤ X) {c₁ c₂ Gs W : ℝ}
    (hc₁0 : 0 ≤ c₁) (hc₂0 : 0 < c₂) (hGs1 : 1 ≤ Gs) (h2G : 1 ≤ 2 * Gs * c₂) (hW : 0 < W)
    (hWX : W ^ 2 ≤ X)
    (hK : ∀ v : ℝ, ‖∑ m ∈ Icc 1 (⌊64 * X⌋₊ * ⌊64 * X⌋₊), (wt u m : ℂ) * ph v m‖ ≤
      c₁ / (1 + |v|) + c₂ * √|v|)
    (hG : ∑ m ∈ Icc 1 (⌊64 * X⌋₊ * ⌊64 * X⌋₊), ‖sqc X u m‖ ^ 2 / wt u m ≤ Gs) :
    (2 * W) ^ 4 * volume.real (Set.Ioc X (2 * X) ∩ {t | W ≤ ‖piece X u t‖ ^ 2}) ≤
      192 * Gs * c₁ * Real.log X * ((2 * Gs * c₂) ^ 2 * X * (1 / W ^ 2) + W ^ 2) := by
  have hX1 : 1 ≤ X := by linarith
  have hvol := large_vol X u hX1 hc₁0 hc₂0 hW hK hG hGs1
  set T₀ := (W ^ 2 / (2 * Gs * c₂)) ^ 2 with hT₀
  have hT₀le : T₀ ≤ X ^ 2 := by
    have h1 : W ^ 2 / (2 * Gs * c₂) ≤ W ^ 2 := div_le_self (by positivity) h2G
    have h0 : 0 ≤ W ^ 2 / (2 * Gs * c₂) := by positivity
    exact pow_le_pow_left₀ h0 (h1.trans hWX) 2
  have hlogT : Real.log (1 + T₀) ≤ 3 * Real.log X := by
    have hX3 : 2 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_right hX2 (sq_nonneg X)
      calc 2 * X ^ 2 ≤ X * X ^ 2 := this
        _ = X ^ 3 := by ring
    have h4 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h1 : 1 + T₀ ≤ X ^ 3 := by linarith
    calc Real.log (1 + T₀) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have hWne := hW.ne'
  have hGne : Gs ≠ 0 := by positivity
  have hcne := hc₂0.ne'
  calc (2 * W) ^ 4 * volume.real (Set.Ioc X (2 * X) ∩ {t | W ≤ ‖piece X u t‖ ^ 2})
      ≤ 16 * W ^ 4 * ((X / T₀ + 1) * (4 * Gs * (c₁ * Real.log (1 + T₀)) / W ^ 2)) := by
        rw [show (2 * W) ^ 4 = 16 * W ^ 4 by ring]
        exact mul_le_mul_of_nonneg_left hvol (by positivity)
    _ ≤ 16 * W ^ 4 * ((X / T₀ + 1) * (4 * Gs * (c₁ * (3 * Real.log X)) / W ^ 2)) := by gcongr
    _ = 192 * Gs * c₁ * Real.log X * ((2 * Gs * c₂) ^ 2 * X * (1 / W ^ 2) + W ^ 2) := by
        rw [hT₀]
        field_simp
        ring

private lemma term2_sum {A B W₁ W₂ : ℝ} (K : ℕ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hW₁ : 0 < W₁)
    (hKm : ∀ k < K, W₁ * 2 ^ k < W₂) :
    ∑ k ∈ Finset.range K, A * (B * (1 / (W₁ * 2 ^ k) ^ 2) + (W₁ * 2 ^ k) ^ 2) ≤
      A * (B * (4 / 3 / W₁ ^ 2) + 4 / 3 * W₂ ^ 2) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgi := geom_inv W₁ hW₁ K
  have hgs := geom_sq W₁ W₂ hW₁ K hKm
  gcongr

private lemma term2_alg {Gs c₂ L I1 X Mu e : ℝ} (hMu : 0 < Mu) (hX : 0 < X) :
    192 * Gs * (I1 * (4100 * π * e * Mu)) * L * ((2 * Gs * c₂) ^ 2 * X * (4 / 3 / √(√Mu) ^ 2) +
      4 / 3 * √(X / √Mu) ^ 2) =
      256 * Gs * L * (I1 * (4100 * π * e) * (X * √Mu)) * ((2 * Gs * c₂) ^ 2 + 1) := by
  have hs : 0 < √Mu := Real.sqrt_pos.mpr hMu
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity)]
  rw [show 192 * Gs * (I1 * (4100 * π * e * Mu)) * L * ((2 * Gs * c₂) ^ 2 * X * (4 / 3 / √Mu) +
      4 / 3 * (X / √Mu)) = 256 * Gs * L * (I1 * (4100 * π * e) * (X * (Mu / √Mu))) *
        ((2 * Gs * c₂) ^ 2 + 1) by ring, Real.div_sqrt]

private lemma poly_bound {Gs c₂ L I1 X Mu e : ℝ} (hL : 1 ≤ L) (hGs0 : 0 ≤ Gs)
    (hGsL : Gs ≤ 13 ^ 4 * L ^ 4) (hI10 : 0 ≤ I1) (hI1 : I1 ≤ 25 * L) (he0 : 0 ≤ e)
    (he3 : e ≤ 3) (hc₂0 : 0 ≤ c₂) (hc₂L : c₂ ≤ 30000 * L) (hX : 0 ≤ X) :
    256 * Gs * L * (I1 * (4100 * π * e) * (X * √Mu)) * ((2 * Gs * c₂) ^ 2 + 1) ≤
      256 * 13 ^ 4 * 25 * 4100 * 3 * π * ((2 * 13 ^ 4 * 30000) ^ 2 + 1) * (X * √Mu) *
        L ^ 17 := by
  have hL0 : 0 ≤ L := by linarith
  have hXM : 0 ≤ X * √Mu := by positivity
  have h16 : L ^ 16 ≤ L ^ 17 := pow_le_pow_right₀ hL (by norm_num)
  have h6 : L ^ 6 ≤ L ^ 17 := pow_le_pow_right₀ hL (by norm_num)
  calc 256 * Gs * L * (I1 * (4100 * π * e) * (X * √Mu)) * ((2 * Gs * c₂) ^ 2 + 1)
      ≤ 256 * (13 ^ 4 * L ^ 4) * L * ((25 * L) * (4100 * π * 3) * (X * √Mu)) *
          ((2 * (13 ^ 4 * L ^ 4) * (30000 * L)) ^ 2 + 1) := by gcongr
    _ = 256 * 13 ^ 4 * 25 * 4100 * 3 * π * (X * √Mu) *
          ((2 * 13 ^ 4 * 30000) ^ 2 * L ^ 16 + L ^ 6) := by ring
    _ ≤ 256 * 13 ^ 4 * 25 * 4100 * 3 * π * (X * √Mu) *
          ((2 * 13 ^ 4 * 30000) ^ 2 * L ^ 17 + L ^ 17) := by gcongr
    _ = _ := by ring

/-- **The eighth moment of a piece**: `∫_X^{2X} |piece|⁸ ≪ X √(max 1 (e^{2u})) (log X)¹⁷`. -/
private lemma piece_eighth : ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ,
    ∫ t in X..2 * X, ‖piece X u t‖ ^ 8 ≤ C * (X * √(Mt u)) * Real.log X ^ 17 := by
  obtain ⟨C₁₂, X₁, hC₁₂, hX₁, h12⟩ := piece_twelfth
  set P₁ : ℝ := 25 * 339 * 13 ^ 4 with hP₁
  set P₂ : ℝ := 256 * 13 ^ 4 * 25 * 4100 * 3 * π * ((2 * 13 ^ 4 * 30000) ^ 2 + 1) with hP₂
  refine ⟨P₁ + P₂ + C₁₂, max X₁ (Real.exp 1), by positivity, le_max_of_le_left hX₁,
    fun X hX u => ?_⟩
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hX1' : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp zero_le_one) hXe
  have hX2 : 2 ≤ X := le_trans (by linarith [Real.exp_one_gt_d9]) hXe
  have hL : 1 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hXe
  obtain ⟨hM, hlM, hl2M, hI1⟩ := log_facts hXe
  set M' := ⌊64 * X⌋₊ * ⌊64 * X⌋₊ with hM'
  set I1 : ℝ := (Nat.log 2 M' : ℝ) + 1 with hI1def
  set lM := Real.log ((M' : ℕ) : ℝ) with hlMdef
  set l2M := Real.log (2 * ((M' : ℕ) : ℝ)) with hl2Mdef
  have hM1 : (1 : ℝ) ≤ (M' : ℕ) := by exact_mod_cast hM
  have hlM0 : 0 ≤ lM := Real.log_nonneg hM1
  have hl2M0 : 0 ≤ l2M := Real.log_nonneg (by linarith)
  have hI1pos : 1 ≤ I1 := by
    have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 M')
    linarith
  set Mu := Mt u with hMu
  have hMu1 : 1 ≤ Mu := one_le_Mt u
  have hsMu : 0 < √Mu := Real.sqrt_pos.mpr (by linarith)
  have hsMu1 : 1 ≤ √Mu := Real.one_le_sqrt.mpr hMu1
  have hMusq : √Mu * √Mu = Mu := Real.mul_self_sqrt (by linarith)
  set e := Real.exp 1 with hedef
  have he3 : e ≤ 3 := Real.exp_one_lt_three.le
  have he0 : 0 < e := Real.exp_pos 1
  have he1 : 1 ≤ e := Real.one_le_exp zero_le_one
  set Gs := (1 + lM) ^ 4 with hGs
  have hGs1 : 1 ≤ Gs := one_le_pow₀ (by linarith)
  have hGsL : Gs ≤ 13 ^ 4 * Real.log X ^ 4 := by
    rw [hGs, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hG := G_le X u M'
  set c₁ := I1 * (4100 * π * e * Mu) with hc₁
  set c₂ := I1 * (400 * e) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  have hc₂1 : 1 ≤ c₂ := by
    have : 1 ≤ 400 * e := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ I1 * (400 * e) := mul_le_mul hI1pos this (by norm_num) (by linarith)
  have hc₂L : c₂ ≤ 30000 * Real.log X := by
    have := mul_le_mul hI1 (show 400 * e ≤ 1200 by linarith) (by positivity) (by positivity)
    linarith
  have h2G : 1 ≤ 2 * Gs * c₂ := by nlinarith
  have hK : ∀ v : ℝ, ‖∑ m ∈ Icc 1 M', (wt u m : ℂ) * ph v m‖ ≤ c₁ / (1 + |v|) + c₂ * √|v| :=
    kernel_form u M'
  set f : ℝ → ℝ := fun t => ‖piece X u t‖ ^ 2 with hf
  have hfc : Continuous f :=
    ((continuous_piece X).comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  have hf4 : ∫ t in X..2 * X, ‖piece X u t‖ ^ 8 = ∫ t in X..2 * X, f t ^ 4 := by
    congr 1
    funext t
    simp only [hf]
    rw [← pow_mul]
  have hf2 : ∫ t in X..2 * X, f t ^ 2 = ∫ t in X..2 * X, ‖piece X u t‖ ^ 4 := by
    congr 1
    funext t
    simp only [hf]
    rw [← pow_mul]
  have hf6 : ∫ t in X..2 * X, f t ^ 6 = ∫ t in X..2 * X, ‖piece X u t‖ ^ 12 := by
    congr 1
    funext t
    simp only [hf]
    rw [← pow_mul]
  have hMV : ∫ t in X..2 * X, ‖piece X u t‖ ^ 4 ≤
      I1 * ((e * X + 8 * e * (1 + l2M) * Mu) * (1 + lM) ^ 4) := piece_fourth_raw X u hX1
  have h12' : ∫ t in X..2 * X, ‖piece X u t‖ ^ 12 ≤ C₁₂ * X ^ 2 * Real.log X ^ 17 :=
    h12 X hX1' u
  have h12nn : 0 ≤ ∫ t in X..2 * X, ‖piece X u t‖ ^ 12 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have hT1 : I1 * (e + 8 * e * (1 + l2M)) * (1 + lM) ^ 4 ≤ P₁ * Real.log X ^ 17 := by
    have h2 : e + 8 * e * (1 + l2M) ≤ 339 * Real.log X := by
      have : e * (1 + l2M) ≤ 3 * (1 + 13 * Real.log X) :=
        mul_le_mul he3 (by linarith) (by linarith) (by norm_num)
      linarith
    have h6 : Real.log X ^ 6 ≤ Real.log X ^ 17 := pow_le_pow_right₀ hL (by norm_num)
    calc I1 * (e + 8 * e * (1 + l2M)) * (1 + lM) ^ 4
        ≤ (25 * Real.log X) * (339 * Real.log X) * (13 ^ 4 * Real.log X ^ 4) := by gcongr
      _ = P₁ * Real.log X ^ 6 := by rw [hP₁]; ring
      _ ≤ P₁ * Real.log X ^ 17 := mul_le_mul_of_nonneg_left h6 (by positivity)
  set W₂ := √(X / √Mu) with hW₂
  have hW₂sq : W₂ ^ 2 = X / √Mu := Real.sq_sqrt (by positivity)
  have hW₂pos : 0 < W₂ := Real.sqrt_pos.mpr (by positivity)
  have hT3 : ∀ Y : ℝ, W₂ ≤ Y → (∫ t in X..2 * X, f t ^ 6) / Y ^ 2 ≤
      C₁₂ * (X * √Mu) * Real.log X ^ 17 := by
    intro Y hY
    rw [hf6]
    have hY2 : X / √Mu ≤ Y ^ 2 := by rw [← hW₂sq]; exact pow_le_pow_left₀ hW₂pos.le hY 2
    calc (∫ t in X..2 * X, ‖piece X u t‖ ^ 12) / Y ^ 2
        ≤ (∫ t in X..2 * X, ‖piece X u t‖ ^ 12) / (X / √Mu) :=
          div_le_div_of_nonneg_left h12nn (by positivity) hY2
      _ ≤ (C₁₂ * X ^ 2 * Real.log X ^ 17) / (X / √Mu) :=
          div_le_div_of_nonneg_right h12' (by positivity)
      _ = C₁₂ * (X * √Mu) * Real.log X ^ 17 := by field_simp
  have hP₂0 : 0 ≤ P₂ * (X * √Mu) * Real.log X ^ 17 := by positivity
  rw [hf4]
  by_cases hcase : Mu ≤ X
  · set W₁ := √(√Mu) with hW₁
    have hW₁sq : W₁ ^ 2 = √Mu := Real.sq_sqrt hsMu.le
    have hW₁pos : 0 < W₁ := Real.sqrt_pos.mpr hsMu
    have hex : ∃ k : ℕ, W₂ ≤ W₁ * 2 ^ k := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (W₂ / W₁) (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hW₁pos] at hn
      linarith
    classical
    set K := Nat.find hex with hKdef
    have hKs : W₂ ≤ W₁ * 2 ^ K := Nat.find_spec hex
    have hKm : ∀ k < K, W₁ * 2 ^ k < W₂ := fun k hk => by
      have := Nat.find_min hex hk
      push Not at this
      exact this
    have hdec := level_decomp hfc hf0 (show X ≤ 2 * X by linarith) hW₁pos K
    have hT1A : W₁ ^ 2 * (∫ t in X..2 * X, f t ^ 2) ≤ P₁ * (X * √Mu) * Real.log X ^ 17 := by
      rw [hW₁sq, hf2]
      have hb : I1 * ((e * X + 8 * e * (1 + l2M) * Mu) * (1 + lM) ^ 4) ≤
          X * (I1 * (e + 8 * e * (1 + l2M)) * (1 + lM) ^ 4) := by
        have h1 : e * X + 8 * e * (1 + l2M) * Mu ≤ X * (e + 8 * e * (1 + l2M)) := by
          have : 8 * e * (1 + l2M) * Mu ≤ 8 * e * (1 + l2M) * X :=
            mul_le_mul_of_nonneg_left hcase (by positivity)
          linarith
        have h2 : 0 ≤ (1 + lM) ^ 4 := by positivity
        calc I1 * ((e * X + 8 * e * (1 + l2M) * Mu) * (1 + lM) ^ 4)
            ≤ I1 * ((X * (e + 8 * e * (1 + l2M))) * (1 + lM) ^ 4) := by gcongr
          _ = X * (I1 * (e + 8 * e * (1 + l2M)) * (1 + lM) ^ 4) := by ring
      calc √Mu * ∫ t in X..2 * X, ‖piece X u t‖ ^ 4
          ≤ √Mu * (X * (P₁ * Real.log X ^ 17)) := by
            apply mul_le_mul_of_nonneg_left _ hsMu.le
            exact hMV.trans (hb.trans (mul_le_mul_of_nonneg_left hT1 hX0.le))
        _ = P₁ * (X * √Mu) * Real.log X ^ 17 := by ring
    have hterm : ∀ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 *
        volume.real (Set.Ioc X (2 * X) ∩ {t | W₁ * 2 ^ k ≤ f t}) ≤
        192 * Gs * c₁ * Real.log X * ((2 * Gs * c₂) ^ 2 * X * (1 / (W₁ * 2 ^ k) ^ 2) +
          (W₁ * 2 ^ k) ^ 2) := by
      intro k hk
      have hWpos : 0 < W₁ * 2 ^ k := by positivity
      have hWX : (W₁ * 2 ^ k) ^ 2 ≤ X := by
        have h3 := pow_le_pow_left₀ hWpos.le (hKm k (Finset.mem_range.mp hk)).le 2
        rw [hW₂sq] at h3
        have : X / √Mu ≤ X := div_le_self hX0.le hsMu1
        linarith
      have h := term_k_bound X u hX2 hc₁0 hc₂0 hGs1 h2G hWpos hWX hK hG
      rw [show W₁ * 2 ^ (k + 1) = 2 * (W₁ * 2 ^ k) by rw [pow_succ]; ring]
      exact h
    have hT2A : ∑ k ∈ Finset.range K, (W₁ * 2 ^ (k + 1)) ^ 4 *
        volume.real (Set.Ioc X (2 * X) ∩ {t | W₁ * 2 ^ k ≤ f t}) ≤
        P₂ * (X * √Mu) * Real.log X ^ 17 := by
      have hs := term2_sum (A := 192 * Gs * c₁ * Real.log X) (B := (2 * Gs * c₂) ^ 2 * X)
        K (by positivity) (by positivity) hW₁pos hKm
      have ha := term2_alg (Gs := Gs) (c₂ := c₂) (L := Real.log X) (I1 := I1) (e := e)
        (by linarith : 0 < Mu) hX0
      have hp := poly_bound (Gs := Gs) (c₂ := c₂) (I1 := I1) (X := X) (Mu := Mu) (e := e) hL
        (by linarith) hGsL (by linarith) hI1 he0.le he3 hc₂0.le hc₂L hX0.le
      calc _ ≤ _ := Finset.sum_le_sum hterm
        _ ≤ _ := hs
        _ = _ := ha
        _ ≤ _ := hp
    have hT3A := hT3 (W₁ * 2 ^ K) hKs
    calc ∫ t in X..2 * X, f t ^ 4 ≤ _ := hdec
      _ ≤ P₁ * (X * √Mu) * Real.log X ^ 17 + P₂ * (X * √Mu) * Real.log X ^ 17 +
          C₁₂ * (X * √Mu) * Real.log X ^ 17 := by linarith
      _ = (P₁ + P₂ + C₁₂) * (X * √Mu) * Real.log X ^ 17 := by ring
  · push Not at hcase
    have hdec := level_decomp hfc hf0 (show X ≤ 2 * X by linarith) hW₂pos 0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one] at hdec
    have hT1B : W₂ ^ 2 * (∫ t in X..2 * X, f t ^ 2) ≤ P₁ * (X * √Mu) * Real.log X ^ 17 := by
      rw [hW₂sq, hf2]
      have hb : I1 * ((e * X + 8 * e * (1 + l2M) * Mu) * (1 + lM) ^ 4) ≤
          Mu * (I1 * (e + 8 * e * (1 + l2M)) * (1 + lM) ^ 4) := by
        have h1 : e * X + 8 * e * (1 + l2M) * Mu ≤ Mu * (e + 8 * e * (1 + l2M)) := by
          have : e * X ≤ e * Mu := mul_le_mul_of_nonneg_left hcase.le he0.le
          linarith
        have h2 : 0 ≤ (1 + lM) ^ 4 := by positivity
        calc I1 * ((e * X + 8 * e * (1 + l2M) * Mu) * (1 + lM) ^ 4)
            ≤ I1 * ((Mu * (e + 8 * e * (1 + l2M))) * (1 + lM) ^ 4) := by gcongr
          _ = Mu * (I1 * (e + 8 * e * (1 + l2M)) * (1 + lM) ^ 4) := by ring
      calc X / √Mu * ∫ t in X..2 * X, ‖piece X u t‖ ^ 4
          ≤ X / √Mu * (Mu * (P₁ * Real.log X ^ 17)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hMV.trans (hb.trans (mul_le_mul_of_nonneg_left hT1 (by linarith)))
        _ = P₁ * (X * √Mu) * Real.log X ^ 17 := by
            rw [show X / √Mu * (Mu * (P₁ * Real.log X ^ 17)) =
              X * (Mu / √Mu) * (P₁ * Real.log X ^ 17) by ring, Real.div_sqrt]
            ring
    have hT3B := hT3 W₂ le_rfl
    calc ∫ t in X..2 * X, f t ^ 4 ≤ _ := hdec
      _ ≤ P₁ * (X * √Mu) * Real.log X ^ 17 + C₁₂ * (X * √Mu) * Real.log X ^ 17 := by linarith
      _ ≤ P₁ * (X * √Mu) * Real.log X ^ 17 + P₂ * (X * √Mu) * Real.log X ^ 17 +
          C₁₂ * (X * √Mu) * Real.log X ^ 17 := by linarith
      _ = (P₁ + P₂ + C₁₂) * (X * √Mu) * Real.log X ^ 17 := by ring


/-! ### Average over `u` -/

private lemma integrable_avg (X t : ℝ) :
    Integrable (fun u => Real.exp (-u / 8) * ‖piece X u t‖) := by
  have hmaj : Integrable (fun u => ∑ n ∈ Icc 1 ⌊64 * X⌋₊,
      Real.exp (-u / 8) * Real.exp (-(Real.log n - u) ^ 2)) :=
    integrable_finsetSum _ fun n _ => integrable_tilt _
  refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact ((Real.continuous_exp.comp (by fun_prop)).mul ((continuous_piece X).comp
      (continuous_id.prodMk continuous_const)).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_piece_le X u t).trans ?_) (Real.exp_pos _).le
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    calc Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ Real.exp (-(Real.log n - u) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := mul_one _

private lemma lower_tail (X t : ℝ) :
    ∫ u in Set.Iic (-1 : ℝ), Real.exp (-u / 8) * ‖piece X u t‖ ≤
      6 * (√π * Real.exp (1 / 256)) := by
  have hmaj : ∀ u ∈ Set.Iic (-1 : ℝ), Real.exp (-u / 8) * ‖piece X u t‖ ≤
      6 * (Real.exp (-u / 8) * Real.exp (-(0 - u) ^ 2)) := by
    intro u hu
    have h := norm_piece_le_of_nonpos X t (show u ≤ 0 by linarith [Set.mem_Iic.mp hu])
    rw [show (0 - u) ^ 2 = u ^ 2 by ring]
    have he := Real.exp_pos (-u / 8)
    calc Real.exp (-u / 8) * ‖piece X u t‖ ≤ Real.exp (-u / 8) * (6 * Real.exp (-u ^ 2)) :=
          mul_le_mul_of_nonneg_left h he.le
      _ = _ := by ring
  have hi := (integrable_tilt 0).const_mul 6
  calc ∫ u in Set.Iic (-1 : ℝ), Real.exp (-u / 8) * ‖piece X u t‖
      ≤ ∫ u in Set.Iic (-1 : ℝ), 6 * (Real.exp (-u / 8) * Real.exp (-(0 - u) ^ 2)) :=
        setIntegral_mono_on (integrable_avg X t).integrableOn hi.integrableOn measurableSet_Iic
          hmaj
    _ ≤ ∫ u, 6 * (Real.exp (-u / 8) * Real.exp (-(0 - u) ^ 2)) :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun u => by positivity)
    _ = 6 * (√π * Real.exp (1 / 256)) := by
        rw [integral_const_mul, integral_tilt]
        simp

private lemma upper_tail (X t : ℝ) (hX : 1 ≤ X) :
    ∫ u in Set.Ioi (2 * Real.log ⌊64 * X⌋₊ + 1), Real.exp (-u / 8) * ‖piece X u t‖ ≤ 1 := by
  set c := Real.log ⌊64 * X⌋₊ with hc
  set N : ℝ := (⌊64 * X⌋₊ : ℝ) with hNdef
  have hN : 1 ≤ N := by
    rw [hNdef]
    exact_mod_cast one_le_floor hX
  have hc0 : 0 ≤ c := Real.log_nonneg hN
  have hNc : Real.exp c = N := Real.exp_log (by linarith)
  have hmaj : ∀ u ∈ Set.Ioi (2 * c + 1), Real.exp (-u / 8) * ‖piece X u t‖ ≤
      N * Real.exp c * Real.exp (-u) := by
    intro u hu
    have hu' : 2 * c + 1 < u := hu
    have h1 := norm_piece_le_of_large X t (show c ≤ u by linarith)
    have h2 : Real.exp (-(u - c) ^ 2) ≤ Real.exp c * Real.exp (-u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h3 : Real.exp (-u / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-u / 8) * ‖piece X u t‖ ≤ 1 * (N * Real.exp (-(u - c) ^ 2)) :=
          mul_le_mul h3 h1 (norm_nonneg _) zero_le_one
      _ ≤ N * (Real.exp c * Real.exp (-u)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring
  have hie : IntegrableOn (fun u => N * Real.exp c * Real.exp (-u)) (Set.Ioi (2 * c + 1)) :=
    (integrableOn_exp_neg_Ioi _).const_mul _
  calc ∫ u in Set.Ioi (2 * c + 1), Real.exp (-u / 8) * ‖piece X u t‖
      ≤ ∫ u in Set.Ioi (2 * c + 1), N * Real.exp c * Real.exp (-u) :=
        setIntegral_mono_on (integrable_avg X t).integrableOn hie measurableSet_Ioi hmaj
    _ = N * Real.exp c * Real.exp (-(2 * c + 1)) := by
        rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ 1 := by
        have he : Real.exp (-(2 * c + 1)) = Real.exp (-1) / (Real.exp c * Real.exp c) := by
          rw [eq_div_iff (by positivity), ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [he, hNc]
        have hNpos : 0 < N := by linarith
        have : N * N * (Real.exp (-1) / (N * N)) = Real.exp (-1) := by field_simp
        rw [this]
        exact Real.exp_le_one_iff.mpr (by norm_num)

private lemma two_rpow_three_eighths : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 - (5 / 8 : ℝ)) := by
  rw [show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num]
  have h : ((2 : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2 : (5 / 4 : ℝ) ^ (8 : ℕ) ≤ ((2 : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) := by
    rw [h]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

/-- The zeta function on `Re s = 5/8` is controlled by an average of the pieces over a range
of `u` of logarithmic length. -/
private lemma zeta_le_avg : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X → ∀ t ∈ Set.Icc X (2 * X),
    ‖riemannZeta (5 / 8 + t * I)‖ ≤ 4 * κ * (∫ u in Set.Ioc (-1 : ℝ)
      (2 * Real.log ⌊64 * X⌋₊ + 1), Real.exp (-u / 8) * ‖piece X u t‖) + K := by
  obtain ⟨K₀, hK₀, hP⟩ := exists_poly_bound
  refine ⟨4 * (κ * (6 * (√π * Real.exp (1 / 256)) + 1) + K₀), by
    have := κ_pos
    positivity, fun X hX t ht => ?_⟩
  set b₀ := 2 * Real.log ⌊64 * X⌋₊ + 1 with hb₀
  have hN : (1 : ℝ) ≤ (⌊64 * X⌋₊ : ℝ) := by exact_mod_cast one_le_floor hX
  have hb₀1 : -1 ≤ b₀ := by
    have := Real.log_nonneg hN
    linarith
  have h := (hP (5 / 8) X t (by norm_num) (by norm_num) hX (by linarith [ht.1])
    (by linarith [ht.2])).2
  have hcast : ((5 / 8 : ℝ) : ℂ) = 5 / 8 := by push_cast; ring
  rw [hcast] at h
  have h54 := two_rpow_three_eighths
  set g : ℝ → ℝ := fun u => Real.exp (-u / 8) * ‖piece X u t‖ with hg
  have hgi : Integrable g := integrable_avg X t
  have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
  have hpoly : ‖polynomialAt (5 / 8) X t‖ ≤ κ * ∫ u, g u := by
    rw [poly_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg κ_pos.le]
    apply mul_le_mul_of_nonneg_left _ κ_pos.le
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsplit : ∫ u, g u = (∫ u in Set.Iic (-1 : ℝ), g u) + (∫ u in Set.Ioc (-1 : ℝ) b₀, g u) +
      ∫ u in Set.Ioi b₀, g u := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (-1 : ℝ)),
      setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
        hgi.integrableOn hgi.integrableOn,
      ← Set.Ioc_union_Ioi_eq_Ioi hb₀1,
      setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
        hgi.integrableOn hgi.integrableOn]
    ring
  have hlow : ∫ u in Set.Iic (-1 : ℝ), g u ≤ 6 * (√π * Real.exp (1 / 256)) := lower_tail X t
  have hup : ∫ u in Set.Ioi b₀, g u ≤ 1 := upper_tail X t hX
  change ‖riemannZeta (5 / 8 + t * I)‖ ≤ 4 * κ * (∫ u in Set.Ioc (-1 : ℝ) b₀, g u) +
    4 * (κ * (6 * (√π * Real.exp (1 / 256)) + 1) + K₀)
  have hz : ((2 : ℝ) ^ (1 - (5 / 8 : ℝ)) - 1) * ‖riemannZeta (5 / 8 + t * I)‖ ≥
      1 / 4 * ‖riemannZeta (5 / 8 + t * I)‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hκ := κ_pos
  have hA : ‖riemannZeta (5 / 8 + t * I)‖ ≤ 4 * (κ * (∫ u, g u) + K₀) := by linarith
  have hκs : κ * ∫ u, g u = κ * (∫ u in Set.Iic (-1 : ℝ), g u) +
      κ * (∫ u in Set.Ioc (-1 : ℝ) b₀, g u) + κ * ∫ u in Set.Ioi b₀, g u := by
    rw [hsplit]
    ring
  have h1 := mul_le_mul_of_nonneg_left hlow hκ.le
  have h3 := mul_le_mul_of_nonneg_left hup hκ.le
  calc ‖riemannZeta (5 / 8 + t * I)‖ ≤ 4 * (κ * (∫ u, g u) + K₀) := hA
    _ ≤ 4 * (κ * (6 * (√π * Real.exp (1 / 256))) + κ * (∫ u in Set.Ioc (-1 : ℝ) b₀, g u) +
        κ * 1 + K₀) := by linarith [hκs, h1, h3]
    _ = _ := by ring

/-! ### The eighth moment -/

private lemma exp_neg_mul_sqrt_Mt_le {u : ℝ} (hu : -1 < u) :
    Real.exp (-u) * √(Mt u) ≤ 4 := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have hM : √(Mt u) ≤ 1 + Real.exp u := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    unfold Mt
    refine max_le (by nlinarith) ?_
    rw [show 2 * u = u + u by ring, Real.exp_add]
    nlinarith
  have h1 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-u) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h3 := Real.exp_one_lt_d9
  calc Real.exp (-u) * √(Mt u) ≤ Real.exp (-u) * (1 + Real.exp u) :=
        mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ = Real.exp (-u) + 1 := by rw [mul_add, h1, mul_one]
    _ ≤ 4 := by linarith

private lemma continuous_zeta_norm_pow :
    Continuous fun t : ℝ => ‖riemannZeta (5 / 8 + t * I)‖ ^ 8 := by
  refine (continuous_iff_continuousAt.mpr fun t => ?_).norm.pow 8
  have hne : (5 / 8 + t * I : ℂ) ≠ 1 := by
    intro h
    norm_num [Complex.ext_iff] at h
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (5 / 8 : ℂ) + t * I)
    (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)

private lemma integrable_swap_eighth (X b : ℝ) : Integrable
    (Function.uncurry fun t u => Real.exp (-u) * ‖piece X u t‖ ^ 8)
    ((volume.restrict (Set.uIoc X (2 * X))).prod (volume.restrict (Set.Ioc (-1) b))) := by
  set S : ℝ → ℝ := fun u => ∑ n ∈ Icc 1 ⌊64 * X⌋₊,
    Real.exp (-(Real.log n - u) ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) with hS
  have hSc : Continuous S := by
    rw [hS]
    fun_prop
  have hdom : Integrable (fun z : ℝ × ℝ => (fun _ : ℝ => (1 : ℝ)) z.1 *
      (fun u => Real.exp (-u) * S u ^ 8) z.2)
      ((volume.restrict (Set.uIoc X (2 * X))).prod (volume.restrict (Set.Ioc (-1) b))) :=
    Integrable.mul_prod (continuous_const (y := (1 : ℝ))).integrableOn_uIoc
      ((Real.continuous_exp.comp continuous_neg).mul (hSc.pow 8)).integrableOn_Ioc
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · apply Continuous.aestronglyMeasurable
    simp only [Function.uncurry_def]
    exact (Real.continuous_exp.comp (continuous_neg.comp continuous_snd)).mul
      (((continuous_piece X).comp (continuous_snd.prodMk continuous_fst)).norm.pow 8)
  · change ‖Real.exp (-z.2) * ‖piece X z.2 z.1‖ ^ 8‖ ≤ 1 * (Real.exp (-z.2) * S z.2 ^ 8)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_piece_le X z.2 z.1) 8) (Real.exp_pos _).le

/-- Hölder's inequality for the average over `u`. -/
private lemma avg_pow_le (X t b : ℝ) (hb : -1 ≤ b) :
    (∫ u in Set.Ioc (-1 : ℝ) b, Real.exp (-u / 8) * ‖piece X u t‖) ^ 8 ≤
      (b + 1) ^ 7 * ∫ u in Set.Ioc (-1 : ℝ) b, Real.exp (-u) * ‖piece X u t‖ ^ 8 := by
  have hφc : Continuous fun u => Real.exp (-u / 8) * ‖piece X u t‖ :=
    (Real.continuous_exp.comp (by fun_prop)).mul
      ((continuous_piece X).comp (continuous_id.prodMk continuous_const)).norm
  have hi₁ : Integrable (fun u => Real.exp (-u / 8) * ‖piece X u t‖)
      (volume.restrict (Set.Ioc (-1 : ℝ) b)) := hφc.integrableOn_Ioc
  have hi₂ : Integrable (fun u => (Real.exp (-u / 8) * ‖piece X u t‖) ^ 8)
      (volume.restrict (Set.Ioc (-1 : ℝ) b)) := (hφc.pow 8).integrableOn_Ioc
  have h := pow_integral_le (μ := volume.restrict (Set.Ioc (-1 : ℝ) b)) (g := fun _ => (1 : ℝ))
    (φ := fun u => Real.exp (-u / 8) * ‖piece X u t‖) (fun _ => zero_le_one)
    (fun u => by positivity) (p := 8) (by norm_num) continuous_const.integrableOn_Ioc
    (by simpa only [one_mul] using hi₁) (by simpa only [one_mul] using hi₂)
  simp only [one_mul] at h
  have hvol : ∫ _ in Set.Ioc (-1 : ℝ) b, (1 : ℝ) = b + 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hb]
    ring
  have hpow : ∀ u, (Real.exp (-u / 8) * ‖piece X u t‖) ^ 8 =
      Real.exp (-u) * ‖piece X u t‖ ^ 8 := by
    intro u
    rw [mul_pow, ← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-u / 8) = -u by push_cast; ring]
  rw [hvol, show (8 - 1 : ℕ) = 7 from rfl] at h
  simp only [hpow] at h
  exact h

/-- The eighth moment over a dyadic range. -/
private lemma eighth_moment_dyadic : ∃ D X₀ : ℝ, 0 < D ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∫ t in X..2 * X, ‖riemannZeta (5 / 8 + t * I)‖ ^ 8 ≤ D * X * Real.log X ^ 25 := by
  obtain ⟨K, hK, hz⟩ := zeta_le_avg
  obtain ⟨C, X₀, hC, hX₀, h8⟩ := piece_eighth
  have hκ := κ_pos
  refine ⟨2 ^ 7 * (4 * κ) ^ 8 * (4 * C) * 130 ^ 8 + 2 ^ 7 * K ^ 8, X₀, by positivity, hX₀,
    fun X hX => ?_⟩
  have hX3 : 3 ≤ X := hX₀.trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hle : X ≤ 2 * X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hzX := hz X hX1
  have hN : (1 : ℝ) ≤ (⌊64 * X⌋₊ : ℝ) := by exact_mod_cast one_le_floor hX1
  have hlogN0 : 0 ≤ Real.log ⌊64 * X⌋₊ := Real.log_nonneg hN
  have hbL : 2 * Real.log ⌊64 * X⌋₊ + 1 + 1 ≤ 130 * Real.log X := by
    have h1 : Real.log ⌊64 * X⌋₊ ≤ Real.log (64 * X) :=
      Real.log_le_log (by linarith) (Nat.floor_le (by positivity))
    have h2 : Real.log (64 * X) = Real.log 64 + Real.log X :=
      Real.log_mul (by norm_num) hX0.ne'
    have h3 : Real.log 64 ≤ 64 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  set b := 2 * Real.log ⌊64 * X⌋₊ + 1 with hb
  have hb1 : -1 ≤ b := by linarith
  have hb0 : 0 ≤ b + 1 := by linarith
  have hpt : ∀ t ∈ Set.Icc X (2 * X), ‖riemannZeta (5 / 8 + t * I)‖ ^ 8 ≤
      2 ^ 7 * (4 * κ) ^ 8 * (b + 1) ^ 7 *
        (∫ u in Set.Ioc (-1 : ℝ) b, Real.exp (-u) * ‖piece X u t‖ ^ 8) + 2 ^ 7 * K ^ 8 := by
    intro t ht
    have hA0 : 0 ≤ ∫ u in Set.Ioc (-1 : ℝ) b, Real.exp (-u / 8) * ‖piece X u t‖ :=
      setIntegral_nonneg measurableSet_Ioc fun u _ => by positivity
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hzX t ht) 8
    have h2 := add_pow_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * κ) hA0) hK.le 8
    have h3 := avg_pow_le X t b hb1
    rw [mul_pow] at h2
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ 2 ^ (8 - 1) * ((4 * κ) ^ 8 * ((b + 1) ^ 7 * ∫ u in Set.Ioc (-1 : ℝ) b,
            Real.exp (-u) * ‖piece X u t‖ ^ 8) + K ^ 8) :=
          mul_le_mul_of_nonneg_left (add_le_add_left
            (mul_le_mul_of_nonneg_left h3 (by positivity)) _) (by positivity)
      _ = _ := by
          rw [show (2 : ℝ) ^ (8 - 1) = 2 ^ 7 by norm_num]
          ring
  have hint := integrable_swap_eighth X b
  have hmarg : IntervalIntegrable (fun t => ∫ u in Set.Ioc (-1 : ℝ) b,
      Real.exp (-u) * ‖piece X u t‖ ^ 8) volume X (2 * X) := by
    rw [intervalIntegrable_iff]
    exact hint.integral_prod_left
  have hinner : ∫ u in Set.Ioc (-1 : ℝ) b,
      (∫ t in X..2 * X, Real.exp (-u) * ‖piece X u t‖ ^ 8) ≤
        (b + 1) * (4 * C * X * Real.log X ^ 17) := by
    calc _ ≤ ∫ _ in Set.Ioc (-1 : ℝ) b, 4 * C * X * Real.log X ^ 17 := by
          refine integral_mono_of_nonneg ?_ continuous_const.integrableOn_Ioc ?_
          · exact Filter.Eventually.of_forall fun u =>
              intervalIntegral.integral_nonneg hle fun t _ => by positivity
          · refine (ae_restrict_iff' measurableSet_Ioc).mpr
              (Filter.Eventually.of_forall fun u hu => ?_)
            beta_reduce
            rw [intervalIntegral.integral_const_mul]
            have h1 := h8 X hX u
            have h2 := exp_neg_mul_sqrt_Mt_le hu.1
            have h3 : 0 ≤ C * X * Real.log X ^ 17 := by positivity
            calc Real.exp (-u) * ∫ t in X..2 * X, ‖piece X u t‖ ^ 8
                ≤ Real.exp (-u) * (C * (X * √(Mt u)) * Real.log X ^ 17) :=
                  mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
              _ = (Real.exp (-u) * √(Mt u)) * (C * X * Real.log X ^ 17) := by ring
              _ ≤ 4 * (C * X * Real.log X ^ 17) := mul_le_mul_of_nonneg_right h2 h3
              _ = _ := by ring
      _ = _ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hb1]
          ring
  have hc0 : 0 ≤ 2 ^ 7 * (4 * κ) ^ 8 * (b + 1) ^ 7 :=
    mul_nonneg (by positivity) (pow_nonneg hb0 7)
  have hc : 0 ≤ (2 : ℝ) ^ 7 * (4 * κ) ^ 8 * (4 * C) := by positivity
  have hXl : 0 ≤ X * Real.log X ^ 17 := by positivity
  have hK8 : 0 ≤ (2 : ℝ) ^ 7 * K ^ 8 := by positivity
  have hp8 := pow_le_pow_left₀ hb0 hbL 8
  have hX25 : X ≤ X * Real.log X ^ 25 := le_mul_of_one_le_right hX0.le (one_le_pow₀ hL1)
  calc ∫ t in X..2 * X, ‖riemannZeta (5 / 8 + t * I)‖ ^ 8
      ≤ ∫ t in X..2 * X, (2 ^ 7 * (4 * κ) ^ 8 * (b + 1) ^ 7 *
          (∫ u in Set.Ioc (-1 : ℝ) b, Real.exp (-u) * ‖piece X u t‖ ^ 8) + 2 ^ 7 * K ^ 8) :=
        intervalIntegral.integral_mono_on hle (continuous_zeta_norm_pow.intervalIntegrable _ _)
          ((hmarg.const_mul _).add intervalIntegrable_const) hpt
    _ = 2 ^ 7 * (4 * κ) ^ 8 * (b + 1) ^ 7 *
          (∫ t in X..2 * X, ∫ u in Set.Ioc (-1 : ℝ) b, Real.exp (-u) * ‖piece X u t‖ ^ 8) +
          2 ^ 7 * K ^ 8 * X := by
        rw [intervalIntegral.integral_add (hmarg.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ = 2 ^ 7 * (4 * κ) ^ 8 * (b + 1) ^ 7 *
          (∫ u in Set.Ioc (-1 : ℝ) b, ∫ t in X..2 * X, Real.exp (-u) * ‖piece X u t‖ ^ 8) +
          2 ^ 7 * K ^ 8 * X := by
        rw [intervalIntegral_integral_swap hint]
    _ ≤ 2 ^ 7 * (4 * κ) ^ 8 * (b + 1) ^ 7 * ((b + 1) * (4 * C * X * Real.log X ^ 17)) +
          2 ^ 7 * K ^ 8 * X :=
        add_le_add_left (mul_le_mul_of_nonneg_left hinner hc0) _
    _ = 2 ^ 7 * (4 * κ) ^ 8 * (4 * C) * (b + 1) ^ 8 * (X * Real.log X ^ 17) +
          2 ^ 7 * K ^ 8 * X := by ring
    _ ≤ 2 ^ 7 * (4 * κ) ^ 8 * (4 * C) * (130 * Real.log X) ^ 8 * (X * Real.log X ^ 17) +
          2 ^ 7 * K ^ 8 * (X * Real.log X ^ 25) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp8 hc) hXl)
          (mul_le_mul_of_nonneg_left hX25 hK8)
    _ = _ := by ring

end EighthMoment

open Complex in
/-- **Ivić's eighth-moment bound on the line $\operatorname{Re} s = 5/8$.** There are real
constants $C$ and $T_0$ such that for every real $T \ge T_0$,
$$\int_{T/2}^{T} |\zeta(5/8 + it)|^8 \, dt \le C T (\log T)^{38}.$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 2 (`integers-2026-A70-lem-2`). -/
public theorem riemannZeta_eighth_moment_five_eighths_le :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in T / 2..T, ‖riemannZeta (5 / 8 + t * I)‖ ^ 8 ≤ C * T * Real.log T ^ 38 := by
  obtain ⟨D, X₀, hD0, hX₀, hD⟩ := EighthMoment.eighth_moment_dyadic
  refine ⟨D, 2 * X₀, fun T hT => ?_⟩
  have h := hD (T / 2) (by linarith)
  rw [show 2 * (T / 2) = T by ring] at h
  have hT0 : 0 < T := by linarith
  have hl1 : 1 ≤ Real.log (T / 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hl2 : Real.log (T / 2) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
  have hlT : 1 ≤ Real.log T := hl1.trans hl2
  have h25 : Real.log (T / 2) ^ 25 ≤ Real.log T ^ 38 :=
    (pow_le_pow_left₀ (by linarith) hl2 25).trans (pow_le_pow_right₀ hlT (by norm_num))
  calc _ ≤ D * (T / 2) * Real.log (T / 2) ^ 25 := h
    _ ≤ D * T * Real.log T ^ 38 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hD0.le) h25
          (pow_nonneg (by linarith) _) (mul_nonneg hD0.le hT0.le)

end MetaMathlibExt
