/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Positivity

/-!
# Stabilizing proportional and PI gains

For a strictly proper plant and a proper controller with nonzero denominators, the
cleared characteristic polynomial of negative feedback has the degree and leading
coefficient of the product of those denominators. For a first-order plant with a PI
controller and a second-order integrating plant with a proportional controller, the
coefficients give explicit strict stability conditions for the cleared polynomials.
For the integrating plant the discriminant distinguishes two distinct real roots,
a repeated real root, and two nonreal roots. These are roots before cancellation, not
necessarily poles of the reduced transfer function.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
  Engineers*, 2nd ed., §§2.2–2.3, for the quadratic stability criterion (electronic p. 2-10)
  and the characteristic polynomial of the first-order PI loop (equation (2.26), p. 2-15).
-/

@[expose] public section

namespace ControlTheory

open Polynomial

/-- **Characteristic polynomial of negative feedback.** After clearing denominators in
`1 + P C`, this is the characteristic polynomial
for the plant `nP / dP` and controller `nC / dC` under unit negative feedback. -/
noncomputable def negativeFeedbackCharacteristic (nP dP nC dC : Polynomial ℝ) : Polynomial ℝ :=
  dP * dC + nP * nC

/-- **Degree of the closed-loop characteristic polynomial.** For a strictly proper plant
and a proper controller with `dC ≠ 0`, the cleared denominator is nonzero and retains the
degree and leading coefficient of `dP * dC`. No coprimality assumption is needed. -/
theorem negativeFeedbackCharacteristic_degree {nP dP nC dC : Polynomial ℝ}
    (hP : nP.degree < dP.degree) (hC : nC.degree ≤ dC.degree) (hdC : dC ≠ 0) :
    let a := negativeFeedbackCharacteristic nP dP nC dC
    a ≠ 0 ∧ a.degree = (dP * dC).degree ∧
      a.leadingCoeff = (dP * dC).leadingCoeff := by
  have hdeg : (nP * nC).degree < (dP * dC).degree := by
    rw [degree_mul, degree_mul]
    exact (add_le_add_right hC _).trans_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr hdC) hP)
  have he := degree_add_eq_left_of_degree_lt hdeg
  exact ⟨ne_zero_of_degree_gt (hdeg.trans_eq he.symm), he, leadingCoeff_add_of_degree_lt' hdeg⟩

/-- **Monic feedback quadratic.** The linear coefficient is `a` and the constant term is `c`. -/
noncomputable def feedbackQuadratic (a c : ℝ) : Polynomial ℝ := X ^ 2 + C a * X + C c

open scoped ComplexOrder in
private theorem sqrt_ofReal_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    Complex.sqrt (d : ℂ) = (Real.sqrt d : ℂ) := by
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hd), Complex.ofReal_re]

open scoped ComplexOrder in
private theorem sqrt_ofReal_of_neg {d : ℝ} (hd : d < 0) :
    Complex.sqrt (d : ℂ) = Complex.I * (Real.sqrt (-d) : ℂ) := by
  have h : (0 : ℂ) ≤ ((-d : ℝ) : ℂ) := Complex.zero_le_real.mpr (neg_nonneg.mpr hd.le)
  simpa only [Complex.ofReal_neg, neg_neg, ← Complex.ofReal_neg,
    sqrt_ofReal_of_nonneg (neg_nonneg.mpr hd.le)] using Complex.sqrt_neg_of_nonneg h

/-- **Roots of the feedback quadratic.** The roots are exactly the two values given by
the quadratic formula with the principal complex square root. They may coincide. -/
theorem feedbackQuadratic_root_iff (a c : ℝ) (z : ℂ) :
    aeval z (feedbackQuadratic a c) = 0 ↔
      z = (-(a : ℂ) + Complex.sqrt ((a ^ 2 - 4 * c : ℝ) : ℂ)) / 2 ∨
      z = (-(a : ℂ) - Complex.sqrt ((a ^ 2 - 4 * c : ℝ) : ℂ)) / 2 := by
  let s := Complex.sqrt ((a ^ 2 - 4 * c : ℝ) : ℂ)
  have hs : discrim (1 : ℂ) (a : ℂ) (c : ℂ) = s * s := by
    rw [← sq]
    simp [discrim, s, Complex.sqrt]
  simpa [feedbackQuadratic, s, sq] using quadratic_eq_zero_iff one_ne_zero hs z

private theorem feedbackQuadratic_hurwitz_iff (a c : ℝ) :
    (feedbackQuadratic a c).IsHurwitz ↔ 0 < a ∧ 0 < c := by
  simpa only [feedbackQuadratic] using Polynomial.isHurwitz_monicQuadratic_iff a c

/-- **PI feedback stability for a first-order plant.** For `b > 0`, the plant `b / (s + a)`
with PI controller `kp + ki / s` has cleared polynomial `s² + (a + b * kp) s + b * ki`.
It is Hurwitz exactly when `a + b * kp` and `ki` are positive. The polynomial conclusion
also holds for `ki = 0`. -/
theorem firstOrder_pi_characteristic (a b kp ki : ℝ) (hb : 0 < b) :
    let p := negativeFeedbackCharacteristic (C b) (X + C a) (C kp * X + C ki) X
    p = feedbackQuadratic (a + b * kp) (b * ki) ∧
      (p.IsHurwitz ↔ 0 < a + b * kp ∧ 0 < ki) := by
  dsimp only
  have h : negativeFeedbackCharacteristic (C b) (X + C a) (C kp * X + C ki) X =
      feedbackQuadratic (a + b * kp) (b * ki) := by
    simp only [negativeFeedbackCharacteristic, feedbackQuadratic, C_add, C_mul]
    ring
  rw [h, feedbackQuadratic_hurwitz_iff, mul_pos_iff_of_pos_left hb]
  simp

/-- **Proportional feedback stability for an integrating plant.** With `a > 0` and `b > 0`,
the plant `b / (s * (s + a))` in negative feedback with gain `k` has cleared polynomial
`s² + a s + b * k`, which is Hurwitz exactly when `k` is positive. This excludes the
marginal case `k = 0`. -/
theorem integrating_proportional_characteristic (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let p := negativeFeedbackCharacteristic (C b) (X * (X + C a)) (C k) 1
    p = feedbackQuadratic a (b * k) ∧ (p.IsHurwitz ↔ 0 < k) := by
  simpa [negativeFeedbackCharacteristic, mul_comm (X + C a) X, ha] using
    firstOrder_pi_characteristic a b 0 k hb

/-- **Roots of the cleared polynomial for the proportional integrating loop.** With `b > 0`,
the roots before cancellation are the quadratic-formula roots for discriminant
`a² - 4 * b * k`. Below the critical gain `a² / (4 * b)` they are distinct and real. At
that gain the polynomial is the square of the linear factor at `-a / 2`; above it the
roots have real part `-a / 2` and opposite nonzero imaginary parts. For example, at
`a = b = 1` and `k = 0` the cleared polynomial is `s(s + 1)`, but the reduced transfer
function is identically zero and has no poles. -/
theorem integrating_proportional_root_locus (a b k : ℝ) (hb : 0 < b) :
    let d : ℝ := a ^ 2 - 4 * b * k
    let u := (-(a : ℂ) + Complex.sqrt (d : ℂ)) / 2
    let v := (-(a : ℂ) - Complex.sqrt (d : ℂ)) / 2
    (∀ z : ℂ, aeval z (feedbackQuadratic a (b * k)) = 0 ↔ z = u ∨ z = v) ∧
    (k < a ^ 2 / (4 * b) → u ≠ v ∧ u.im = 0 ∧ v.im = 0) ∧
    (k = a ^ 2 / (4 * b) → u = ↑(-a / 2) ∧ v = ↑(-a / 2) ∧
      feedbackQuadratic a (b * k) = (X - C (-a / 2)) ^ 2) ∧
    (a ^ 2 / (4 * b) < k → u.re = -a / 2 ∧ v.re = -a / 2 ∧ 0 < u.im ∧ v.im = -u.im) := by
  dsimp only
  have hb4 : 0 < 4 * b := by positivity
  refine ⟨fun z ↦ ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using feedbackQuadratic_root_iff a (b * k) z
  · intro hk
    have hd : 0 < a ^ 2 - 4 * b * k := sub_pos.mpr ((lt_div_iff₀' hb4).mp hk)
    have hs := Real.sqrt_pos.2 hd
    rw [sqrt_ofReal_of_nonneg hd.le]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      Complex.ofReal_im, and_true]
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re] at h'
    linarith
  · intro hk
    have hk' : a ^ 2 = 4 * b * k := by rw [mul_comm, (eq_div_iff hb4.ne').mp hk]
    have he : b * k = (-a / 2) ^ 2 := by nlinarith only [hk']
    have hsq : feedbackQuadratic a (b * k) = (X - C (-a / 2)) ^ 2 := by
      rw [feedbackQuadratic, he, C_pow, sub_sq, mul_right_comm (2 : Polynomial ℝ),
        two_mul, ← C_add, add_halves, C_neg, neg_mul, sub_neg_eq_add]
    rw [sub_eq_zero.mpr hk', hsq]
    simp
  · intro hk
    have hd : a ^ 2 - 4 * b * k < 0 := sub_neg.mpr ((div_lt_iff₀' hb4).mp hk)
    have hs := Real.sqrt_pos.2 (neg_pos.mpr hd)
    rw [sqrt_ofReal_of_neg hd]
    rw [show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, neg_zero, add_zero, sub_zero, zero_sub, zero_add, neg_div,
      and_true, true_and]
    positivity

end ControlTheory
