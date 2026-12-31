/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two estimates for the characteristic function of a standardized law

Let `f` be the characteristic function of a law with mean `0`, variance `1` and third absolute
moment `β`.

* `norm_Qf_le`: `‖f(s) + f'(s) / s‖ ≤ s * (β / 2 + s ^ 2 / 4)` for `0 < s`.
* `pow_le_exp_neg`: if `0 ≤ x`, `0 ≤ v` and `x ^ 2 ≤ 1 - 2 * v`, then
  `x ^ m ≤ exp (-(m * (v + v ^ 2)))`. This is applied to `x = ‖f(s)‖`.
-/

public section

open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel
open BerryEsseenWanted.UpperBound4395.Internal

namespace BerryEsseenWanted.StructuralBound.Internal

variable {μ : Measure ℝ}

/-! ### The derivative of the characteristic function -/

private lemma sq_add_sq_le (y : ℝ) :
    (cos y - 1) ^ 2 + (sin y - y) ^ 2 ≤ (y ^ 2 / 2) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_exp_sub_le y) 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im] at h
  linarith

-- The component of the integrand of `f(s) + f'(s) / s` in the direction `(p, q)`.
private lemma component_le {s : ℝ} (hs : 0 < s) (p q x : ℝ) :
    p * (cos (s * x) - x / s * sin (s * x)) + q * (sin (s * x) + x / s * cos (s * x)) ≤
      p + q * (s + 1 / s) * x + -p * x ^ 2 + √(p ^ 2 + q ^ 2) * (s / 2) * |x| ^ 3 +
        √(p ^ 2 + q ^ 2) * (s ^ 3 / 4) * |x| := by
  have h2 := sq_add_sq_le (s * x)
  generalize cos (s * x) = c at *
  generalize sin (s * x) = d at *
  obtain ⟨u, hu⟩ : ∃ u, u = c - x / s * d - 1 + x ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = d + x / s * c - (s + 1 / s) * x := ⟨_, rfl⟩
  have e1 : u ^ 2 + v ^ 2 = (1 + x ^ 2 / s ^ 2) * ((c - 1) ^ 2 + (d - s * x) ^ 2) := by
    rw [hu, hv]; field_simp; ring
  have e2 : (s / 2 * |x| ^ 3 + s ^ 3 / 4 * |x|) ^ 2 =
      (1 + x ^ 2 / s ^ 2) * ((s * x) ^ 2 / 2) ^ 2 + s ^ 6 / 16 * x ^ 2 := by
    have : (s / 2 * |x| ^ 3 + s ^ 3 / 4 * |x|) ^ 2 =
        |x| ^ 2 * (s / 2 * |x| ^ 2 + s ^ 3 / 4) ^ 2 := by ring
    rw [this, sq_abs]; field_simp; ring
  have h3 : √(u ^ 2 + v ^ 2) ≤ s / 2 * |x| ^ 3 + s ^ 3 / 4 * |x| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + x ^ 2 / s ^ 2)
    exact this.trans (le_add_of_nonneg_right (by positivity))
  have h4 : p * u + q * v ≤ √(p ^ 2 + q ^ 2) * √(u ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p * v - q * u)])
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (p ^ 2 + q ^ 2)))
  rw [hu, hv] at h5
  linarith

-- `f(s) + f'(s) / s` is the mean of `(1 + i x / s) (e^{i s x} - 1 - i s x)`.
lemma norm_Qf_le (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) :
    ‖Qf μ s‖ ≤ s * (thirdMoment μ / 2 + 1 / 4 * s ^ 2) := by
  have hsq : ‖Qf μ s‖ ^ 2 = reQ μ s ^ 2 + imQ μ s ^ 2 := normSq_Q h hs
  have hq : √(reQ μ s ^ 2 + imQ μ s ^ 2) = ‖Qf μ s‖ := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have i1 := (int_reQ h s).const_mul (reQ μ s)
  have i2 := (int_imQ h s).const_mul (imQ μ s)
  have h1 := expect_le h (i1.add i2) (by positivity) (component_le hs (reQ μ s) (imQ μ s))
  have e : ∫ x, ((fun x => reQ μ s * (cos (s * x) - x / s * sin (s * x))) +
      fun x => imQ μ s * (sin (s * x) + x / s * cos (s * x))) x ∂μ = ‖Qf μ s‖ ^ 2 := by
    rw [integral_add' i1 i2, integral_const_mul, integral_const_mul, hsq, sq, sq]; rfl
  rw [e, hq] at h1
  rcases eq_or_lt_of_le (norm_nonneg (Qf μ s)) with h0 | h0
  · have := thirdMoment_nonnegative μ
    rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by linarith) h0

/-! ### Powers of the modulus -/

private lemma one_sub_le_exp_neg {y : ℝ} (hy : 0 ≤ y) : 1 - y ≤ exp (-(y + y ^ 2 / 2)) := by
  rcases le_or_gt 1 y with h | h
  · exact (by linarith : 1 - y ≤ 0).trans (exp_pos _).le
  · have h1 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity)
      (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h⟩))
    norm_num [Finset.sum_range_succ] at h1
    calc 1 - y = exp (log (1 - y)) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)

lemma pow_le_exp_neg {f v : ℝ} (hf : 0 ≤ f) (hv : 0 ≤ v) (h : f ^ 2 ≤ 1 - 2 * v) (m : ℕ) :
    f ^ m ≤ exp (-(m * (v + v ^ 2))) := by
  have h1 : f ≤ exp (-(v + v ^ 2)) := by
    refine abs_le_of_sq_le_sq' ?_ (exp_pos _).le |>.2
    refine h.trans ((one_sub_le_exp_neg (by positivity)).trans (le_of_eq ?_))
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  refine (pow_le_pow_left₀ hf h1 m).trans (le_of_eq ?_)
  rw [← exp_nat_mul]; congr 1; ring

end BerryEsseenWanted.StructuralBound.Internal
