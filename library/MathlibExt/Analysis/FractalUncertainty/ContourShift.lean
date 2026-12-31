/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.EntireLines
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support of the inverse transform from growth on complex lines

Translate the inverse integral by a complex multiple of the point at which it is evaluated.
The real translations preserve it, so the imaginary translations do too. In the positive
imaginary direction the Fourier phase decays faster than the multiplier can grow.
-/

open MeasureTheory Metric FourierTransform Filter Topology Real
open scoped RealInnerProductSpace

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {C A : ℝ} {F : E × E → ℂ}

private noncomputable def shifted (F : E × E → ℂ) (u : E) (z : ℂ) (x : E) : ℂ :=
  Complex.exp (((2 * π * ⟪x, u⟫ : ℝ) + z * (2 * π * ‖u‖ ^ 2 : ℝ)) * Complex.I) *
    F (linePoint x u z)

private lemma shifted_bound (hb : ∀ x y, ‖F (x, y)‖ * (1 + ‖x‖) ^ n ≤ C * exp (A * ‖y‖))
    (u x : E) (z : ℂ) :
    ‖shifted F u z x‖ * (1 + ‖x + z.re • u‖) ^ n ≤
      C * exp (A * (|z.im| * ‖u‖) - z.im * (2 * π * ‖u‖ ^ 2)) := by
  have h := hb (x + z.re • u) (z.im • u)
  rw [norm_smul, Real.norm_eq_abs] at h
  rw [shifted, norm_mul, mul_assoc, Complex.norm_exp, Complex.mul_I_re, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    zero_add, linePoint]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [sub_eq_add_neg, exp_add]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The reciprocal `n`th power of `1 + ‖x‖` is integrable for natural `n` larger than
the real dimension. -/
public lemma integrable_reciprocal_power (hn : Module.finrank ℝ E < n) :
    Integrable (fun x : E ↦ ((1 + ‖x‖) ^ n)⁻¹) := by
  have he (x : E) : ((1 + ‖x‖) ^ n)⁻¹ = (1 + ‖x‖) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp_rw [he]
  exact integrable_one_add_norm (by exact_mod_cast hn)

private lemma disk_majorant (hn : Module.finrank ℝ E < n) (hC : 0 < C) (hA : 0 < A)
    (hb : ∀ x y, ‖F (x, y)‖ * (1 + ‖x‖) ^ n ≤ C * exp (A * ‖y‖)) (u : E) (R : ℝ) (hR : 0 < R) :
    ∃ b : E → ℝ, Integrable b ∧ ∀ x z, ‖z‖ ≤ R → ‖shifted F u z x‖ ≤ b x := by
  let B := C * exp (A * (R * ‖u‖) + R * (2 * π * ‖u‖ ^ 2))
  refine ⟨_, (integrable_reciprocal_power hn).const_mul (B * (1 + R * ‖u‖) ^ n), ?_⟩
  intro x z hz
  have hre := (Complex.abs_re_le_norm z).trans hz
  have him := (Complex.abs_im_le_norm z).trans hz
  have he : 1 + ‖x‖ ≤ (1 + ‖x + z.re • u‖) * (1 + R * ‖u‖) := by
    have h := norm_le_norm_add_norm_sub (x + z.re • u) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    linarith [mul_le_mul_of_nonneg_right hre (norm_nonneg u),
      show 0 ≤ ‖x + z.re • u‖ * R * ‖u‖ by positivity]
  have h' : ‖shifted F u z x‖ * (1 + ‖x + z.re • u‖) ^ n ≤ B := by
    refine (shifted_bound hb u x z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
    rw [sub_eq_add_neg, ← neg_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right him (norm_nonneg _))
      hA.le) (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans him) (by positivity))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

/-- Let `F` be continuous and entire on complex lines through real points. If its growth
is bounded by `C exp(A‖y‖)/(1+‖x‖)^n` with `A,C > 0` and `n` above the real dimension,
the inverse Fourier integral of the real restriction vanishes when `A < 2π‖u‖`. -/
public theorem inverse_zero_of_type (hf : Continuous F) (he : EntireLines F)
    (hn : Module.finrank ℝ E < n) (hC : 0 < C) (hA : 0 < A)
    (hb : ∀ x y, ‖F (x, y)‖ * (1 + ‖x‖) ^ n ≤ C * exp (A * ‖y‖))
    (u : E) (hu : A < 2 * π * ‖u‖) : 𝓕⁻ (fun x ↦ F (x, 0)) u = 0 := by
  let f := shifted F u
  have hm (z) : AEStronglyMeasurable (f z) volume :=
    (show Continuous (f z) by unfold f shifted linePoint; fun_prop).aestronglyMeasurable
  have hd (x) : Differentiable ℂ (fun z ↦ f z x) := by
    unfold f shifted
    exact Differentiable.mul (by fun_prop) (he x u)
  have hr (t : ℝ) : (∫ x, f t x) = 𝓕⁻ (fun x ↦ F (x, 0)) u := by
    rw [Real.fourierInv_eq']
    conv_rhs => rw [← integral_add_right_eq_self _ (t • u)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [f, shifted, linePoint, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, smul_eq_mul]
    push_cast
    ring_nf
  have hid := integral_eq_of_real hm hd (disk_majorant hn hC hA hb u) hr
  let d := A * ‖u‖ - 2 * π * ‖u‖ ^ 2
  have hd' : d < 0 := by
    have hp : 0 < ‖u‖ := pos_of_mul_pos_right (hA.trans hu) (by positivity)
    unfold d
    linarith [mul_lt_mul_of_pos_right hu hp]
  let w := fun x : E ↦ ((1 + ‖x‖) ^ n)⁻¹
  have hlim : Tendsto (fun t ↦ C * exp (d * t) * ∫ x, w x) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hd')).const_mul C
      |>.mul_const (∫ x, w x))
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← hid (t * Complex.I), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_reciprocal_power hn).const_mul _)
    (Eventually.of_forall fun x ↦ ?_)
  have h := shifted_bound hb u x (t * Complex.I)
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_smul, add_zero, abs_of_nonneg ht] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h.trans_eq (by unfold d; ring_nf)

end FractalUncertainty
