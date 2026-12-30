/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.FluidDynamics.HydrodynamicStability.TaylorGoldstein
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The semicircle bound for the phase speed of a normal mode

A bound on the non-real phase speed of a Taylor–Goldstein normal mode by the range of the velocity
profile, when the squared buoyancy frequency is nonnegative.

## i. Overview

Let `φ` be a normal mode of the Taylor–Goldstein problem on `[a, b]` in the sense of
`TaylorGoldsteinMode`, so with a non-real phase speed `c`, and suppose that the squared buoyancy
frequency is nonnegative and that `m ≤ U y ≤ M` on `[a, b]`. Then `c` lies in the closed disc of
the complex plane that has the real segment `[m, M]` as a diameter. This is known as Howard's
semicircle theorem.

The proof divides the amplitude by `U - c`. The quotient `F` vanishes at both walls, and
integrating the equation for `F` against its conjugate over `[a, b]` gives
`∫ ((U - c) ^ 2 * Q - N2 * |F| ^ 2) = 0` with `Q = |F'| ^ 2 + k ^ 2 * |F| ^ 2`, where `F'` is the
derivative of `F` within `[a, b]`. A real linear combination of the real and imaginary parts of
this identity bounds
`((c.re - (m + M) / 2) ^ 2 + c.im ^ 2 - ((M - m) / 2) ^ 2) * ∫ Q` above by zero. The integral
`∫ Q` is positive, also for `k = 0`: otherwise `F'` would vanish on `[a, b]`, and `F a = 0` would
make `F`, and with it the amplitude, vanish on `[a, b]`.

## ii. Key results

- `FluidDynamics.HydrodynamicStability.TaylorGoldsteinMode.exists_quotient`: the quotient of the
  amplitude by `U - c` and its integral identity.
- `FluidDynamics.HydrodynamicStability.TaylorGoldsteinMode.howard_semicircle`: the semicircle
  bound.
- `FluidDynamics.HydrodynamicStability.RayleighMode.howard_semicircle`: the same bound for
  Rayleigh's problem.

## iii. Table of contents

- A. The amplitude divided by `U - c`
- B. The semicircle bound
-/

public section

namespace FluidDynamics.HydrodynamicStability

open Set

namespace TaylorGoldsteinMode

variable {a b k : ℝ} {U N2 : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ}

/-! ### A. The amplitude divided by `U - c` -/

/-- Let `a < b` and let `f` be twice continuously differentiable on `[a, b]`. Then
`derivWithin f (Icc a b)` and `iteratedDerivWithin 2 f (Icc a b)` are continuous on `[a, b]`; at
every point of `[a, b]` the first is the derivative of `f` within `[a, b]`, and the second is the
derivative of the first within `[a, b]`. -/
private lemma hasDerivWithinAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) ∧
      ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc a b) ∧
      (∀ y ∈ Icc a b, HasDerivWithinAt f (derivWithin f (Icc a b) y) (Icc a b) y) ∧
      ∀ y ∈ Icc a b, HasDerivWithinAt (derivWithin f (Icc a b))
        (iteratedDerivWithin 2 f (Icc a b) y) (Icc a b) y := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin hu (by norm_num)
  have h2 : iteratedDerivWithin 2 f (Icc a b) =
      derivWithin (derivWithin f (Icc a b)) (Icc a b) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  refine ⟨h1.continuousOn, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [h2]
    exact h1.continuousOn_derivWithin hu le_rfl
  · exact (hf.differentiableOn (by norm_num) y hy).hasDerivWithinAt
  · rw [h2]
    exact (h1.differentiableOn (by norm_num) y hy).hasDerivWithinAt

/-- For a normal mode `φ` of the Taylor–Goldstein problem on `[a, b]`, whose phase speed `c` is not
real, there are functions `F F' : ℝ → ℂ`, both continuous on `[a, b]`, such that `F'` is the
derivative of `F` within `[a, b]` at every point of `[a, b]`, `F` vanishes at both walls,
`φ y = (U y - c) * F y` for every real `y`, and the integral over `[a, b]` of the complex-valued
function `(U - c) ^ 2 * (|F'| ^ 2 + k ^ 2 * |F| ^ 2) - N2 * |F| ^ 2` is zero. -/
lemma exists_quotient (h : TaylorGoldsteinMode a b k U N2 c φ) :
    ∃ F F' : ℝ → ℂ, ContinuousOn F (Icc a b) ∧ ContinuousOn F' (Icc a b) ∧
      (∀ y ∈ Icc a b, HasDerivWithinAt F (F' y) (Icc a b) y) ∧ F a = 0 ∧ F b = 0 ∧
      (∀ y, φ y = ((U y : ℂ) - c) * F y) ∧
      ∫ y in a..b, (((U y : ℂ) - c) ^ 2 *
          ((Complex.normSq (F' y) + k ^ 2 * Complex.normSq (F y) : ℝ) : ℂ)
        - ((N2 y * Complex.normSq (F y) : ℝ) : ℂ)) = 0 := by
  obtain ⟨hU1, hU2, dU, dU1⟩ := hasDerivWithinAt_of_contDiffOn h.lt h.contDiffOn_U
  obtain ⟨hφ1, hφ2, dφ, dφ1⟩ := hasDerivWithinAt_of_contDiffOn h.lt h.contDiffOn_φ
  have hU : ContinuousOn U (Icc a b) := h.contDiffOn_U.continuousOn
  have hφ : ContinuousOn φ (Icc a b) := h.contDiffOn_φ.continuousOn
  have hN2 := h.continuousOn_N2
  have hw := h.ofReal_sub_ne_zero
  have heq := h.equation
  set I := Icc a b
  set U₁ := derivWithin U I
  set U₂ := iteratedDerivWithin 2 U I
  set φ₁ := derivWithin φ I
  set φ₂ := iteratedDerivWithin 2 φ I
  have hw_cont : ContinuousOn (fun y => (U y : ℂ) - c) I := by fun_prop
  -- `F = φ / (U - c)`, and `(U - c) ^ 2 * F' = G` with `G = φ' * (U - c) - φ * U'`
  let F : ℝ → ℂ := fun y => φ y / ((U y : ℂ) - c)
  let G : ℝ → ℂ := fun y => φ₁ y * ((U y : ℂ) - c) - φ y * (U₁ y : ℂ)
  let F' : ℝ → ℂ := fun y => G y / ((U y : ℂ) - c) ^ 2
  have dw : ∀ y ∈ I, HasDerivWithinAt (fun y => (U y : ℂ) - c) (U₁ y : ℂ) I y := fun y hy =>
    (dU y hy).ofReal_comp.sub_const c
  have dF : ∀ y ∈ I, HasDerivWithinAt F (F' y) I y := fun y hy =>
    (dφ y hy).fun_div (dw y hy) (hw y)
  have dG : ∀ y ∈ I, HasDerivWithinAt G
      (φ₂ y * ((U y : ℂ) - c) - φ y * (U₂ y : ℂ)) I y := fun y hy => by
    refine (((dφ1 y hy).fun_mul (dw y hy)).fun_sub
      ((dφ y hy).fun_mul (dU1 y hy).ofReal_comp)).congr_deriv ?_
    ring
  have hFc : ContinuousOn F I := hφ.div hw_cont fun y _ => hw y
  have hGc : ContinuousOn G I := fun y hy => (dG y hy).continuousWithinAt
  have hF'c : ContinuousOn F' I := hGc.div (hw_cont.pow 2) fun y _ => pow_ne_zero 2 (hw y)
  have hFa : F a = 0 := by simp [F, h.left]
  have hFb : F b = 0 := by simp [F, h.right]
  refine ⟨F, F', hFc, hF'c, dF, hFa, hFb, fun y => ?_, ?_⟩
  · simp only [F]
    rw [mul_div_cancel₀ _ (hw y)]
  -- the integrand is the derivative of `conj F * G`, which vanishes at both walls
  have dH : ∀ y ∈ I, HasDerivWithinAt (fun y => star (F y) * G y)
      (((U y : ℂ) - c) ^ 2 * ((Complex.normSq (F' y) + k ^ 2 * Complex.normSq (F y) : ℝ) : ℂ)
        - ((N2 y * Complex.normSq (F y) : ℝ) : ℂ)) I y := fun y hy => by
    have dFc : HasDerivWithinAt (fun y => star (F y)) (star (F' y)) I y :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt y (dF y hy)
    refine (dFc.fun_mul (dG y hy)).congr_deriv ?_
    have hφF : φ y = ((U y : ℂ) - c) * F y := by
      simp only [F]
      rw [mul_div_cancel₀ _ (hw y)]
    have hGF : G y = ((U y : ℂ) - c) ^ 2 * F' y := by
      simp only [F']
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 (hw y))]
    have hG' : φ₂ y * ((U y : ℂ) - c) - φ y * (U₂ y : ℂ) =
        ((k : ℂ) ^ 2 * ((U y : ℂ) - c) ^ 2 - (N2 y : ℂ)) * F y := by
      have h0 := heq y hy
      rw [mul_div_assoc] at h0
      change _ + (N2 y : ℂ) * F y = 0 at h0
      linear_combination h0 + (k : ℂ) ^ 2 * ((U y : ℂ) - c) * hφF
    rw [hG', hGF]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [← starRingEnd_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.lt.le
    (fun y hy => (dH y hy).continuousWithinAt)
    (fun y hy => (dH y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))]
  · simp [hFa, hFb]
  · apply ContinuousOn.intervalIntegrable_of_Icc h.lt.le
    have h1 : ContinuousOn (fun y => Complex.normSq (F y)) I :=
      Complex.continuous_normSq.comp_continuousOn hFc
    have h2 : ContinuousOn (fun y => Complex.normSq (F' y)) I :=
      Complex.continuous_normSq.comp_continuousOn hF'c
    fun_prop

/-! ### B. The semicircle bound -/

/-- Let `a < b`, let `F'` be continuous on `[a, b]` and let it be the derivative of `F` within
`[a, b]` at every point of `[a, b]`. If `F a = 0` and `F y ≠ 0` for some `y` in `[a, b]`, then the
integral of `|F'| ^ 2 + k ^ 2 * |F| ^ 2` over `[a, b]` is positive, for every real `k`, zero
included. -/
private lemma integral_normSq_pos {F F' : ℝ → ℂ} (hab : a < b) (hF' : ContinuousOn F' (Icc a b))
    (dF : ∀ y ∈ Icc a b, HasDerivWithinAt F (F' y) (Icc a b) y) (hFa : F a = 0)
    (hF : ∃ y ∈ Icc a b, F y ≠ 0) :
    0 < ∫ y in a..b, (Complex.normSq (F' y) + k ^ 2 * Complex.normSq (F y)) := by
  have hFc : ContinuousOn F (Icc a b) := fun y hy => (dF y hy).continuousWithinAt
  have h1 : ContinuousOn (fun y => Complex.normSq (F y)) (Icc a b) :=
    Complex.continuous_normSq.comp_continuousOn hFc
  have h2 : ContinuousOn (fun y => Complex.normSq (F' y)) (Icc a b) :=
    Complex.continuous_normSq.comp_continuousOn hF'
  have hnn : ∀ y, 0 ≤ k ^ 2 * Complex.normSq (F y) := fun y =>
    mul_nonneg (sq_nonneg k) (Complex.normSq_nonneg _)
  refine intervalIntegral.integral_pos hab (by fun_prop)
    (fun y _ => add_nonneg (Complex.normSq_nonneg _) (hnn y)) ?_
  by_contra! hcon
  obtain ⟨y, hy, hFy⟩ := hF
  refine hFy ((constant_of_derivWithin_zero (fun x hx => (dF x hx).differentiableWithinAt)
    (fun x hx => ?_) y hy).trans hFa)
  have hx' := Ico_subset_Icc_self hx
  rw [(dF x hx').derivWithin (uniqueDiffOn_Icc hab x hx'), ← Complex.normSq_eq_zero]
  exact le_antisymm (by linarith [hcon x hx', hnn x]) (Complex.normSq_nonneg _)

/-- For a normal mode of the Taylor–Goldstein problem on `[a, b]`, whose phase speed `c` is not
real, if the squared buoyancy frequency is nonnegative on `[a, b]` and `m ≤ U y ≤ M` there, then
`(c.re - (m + M) / 2) ^ 2 + c.im ^ 2 ≤ ((M - m) / 2) ^ 2`: the phase speed lies in the closed disc
whose diameter is the segment `[m, M]` of the real axis. -/
theorem howard_semicircle (h : TaylorGoldsteinMode a b k U N2 c φ)
    (hN2 : ∀ y ∈ Icc a b, 0 ≤ N2 y) {m M : ℝ} (hm : ∀ y ∈ Icc a b, m ≤ U y)
    (hM : ∀ y ∈ Icc a b, U y ≤ M) :
    (c.re - (m + M) / 2) ^ 2 + c.im ^ 2 ≤ ((M - m) / 2) ^ 2 := by
  obtain ⟨F, F', hFc, hF'c, dF, hFa, -, hφF, hint⟩ := h.exists_quotient
  have hU : ContinuousOn U (Icc a b) := h.contDiffOn_U.continuousOn
  have hN2c := h.continuousOn_N2
  have hF : ∃ y ∈ Icc a b, F y ≠ 0 := by
    obtain ⟨y, hy, hφy⟩ := h.exists_ne_zero
    exact ⟨y, hy, fun h0 => hφy (by rw [hφF, h0, mul_zero])⟩
  have hpos := integral_normSq_pos (k := k) h.lt hF'c dF hFa hF
  have hR : ContinuousOn (fun y => Complex.normSq (F y)) (Icc a b) :=
    Complex.continuous_normSq.comp_continuousOn hFc
  have hP : ContinuousOn (fun y => Complex.normSq (F' y)) (Icc a b) :=
    Complex.continuous_normSq.comp_continuousOn hF'c
  set Q : ℝ → ℝ := fun y => Complex.normSq (F' y) + k ^ 2 * Complex.normSq (F y) with hQ
  set f : ℝ → ℂ := fun y => ((U y : ℂ) - c) ^ 2 * ((Q y : ℝ) : ℂ)
    - ((N2 y * Complex.normSq (F y) : ℝ) : ℂ) with hf
  have hQc : ContinuousOn Q (Icc a b) := by fun_prop
  have hfi : IntervalIntegrable f MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc h.lt.le (by fun_prop)
  -- a real linear functional that vanishes on the integral of `f`
  let L : ℂ →L[ℝ] ℝ := ((2 * c.re - m - M) / (2 * c.im)) • Complex.imCLM - Complex.reCLM
  have hL : ∫ y in a..b, L (f y) = 0 := by
    rw [L.intervalIntegral_comp_comm hfi, hint, map_zero]
  set K := (c.re - (m + M) / 2) ^ 2 + c.im ^ 2 - ((M - m) / 2) ^ 2 with hK
  have hle : ∀ y ∈ Icc a b, K * Q y ≤ L (f y) := fun y hy => by
    have hQ0 : 0 ≤ Q y := add_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg (sq_nonneg k) (Complex.normSq_nonneg _))
    have h1 : 0 ≤ (U y - m) * (M - U y) * Q y :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 (hm y hy)) (sub_nonneg.2 (hM y hy))) hQ0
    have h2 : 0 ≤ N2 y * Complex.normSq (F y) := mul_nonneg (hN2 y hy) (Complex.normSq_nonneg _)
    have hre : (f y).re = ((U y - c.re) ^ 2 - c.im ^ 2) * Q y - N2 y * Complex.normSq (F y) := by
      simp only [hf, Complex.sub_re, Complex.ofReal_re, sq, Complex.mul_re,
        Complex.sub_im, Complex.ofReal_im]
      ring
    have him : (f y).im = -(2 * c.im * (U y - c.re) * Q y) := by
      simp only [hf, Complex.sub_im, Complex.ofReal_re, sq, Complex.mul_im,
        Complex.sub_re, Complex.ofReal_im]
      ring
    have hLf : L (f y) = -((2 * c.re - m - M) * (U y - c.re) * Q y) - (f y).re := by
      have hci := h.im_ne_zero
      change (2 * c.re - m - M) / (2 * c.im) * (f y).im - (f y).re = _
      rw [him]
      field_simp
    rw [hLf, hre, hK]
    linarith
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h.lt.le
    (ContinuousOn.intervalIntegrable_of_Icc h.lt.le (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc h.lt.le (by fun_prop)) hle
  rw [hL, intervalIntegral.integral_const_mul] at hmono
  have : K ≤ 0 := nonpos_of_mul_nonpos_left hmono hpos
  linarith

end TaylorGoldsteinMode

/-- For a normal mode of Rayleigh's problem on `[a, b]`, whose phase speed `c` is not real, if
`m ≤ U y ≤ M` on `[a, b]`, then `(c.re - (m + M) / 2) ^ 2 + c.im ^ 2 ≤ ((M - m) / 2) ^ 2`: the phase
speed lies in the closed disc whose diameter is the segment `[m, M]` of the real axis. -/
theorem RayleighMode.howard_semicircle {a b k : ℝ} {U : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ}
    (h : RayleighMode a b k U c φ) {m M : ℝ} (hm : ∀ y ∈ Icc a b, m ≤ U y)
    (hM : ∀ y ∈ Icc a b, U y ≤ M) :
    (c.re - (m + M) / 2) ^ 2 + c.im ^ 2 ≤ ((M - m) / 2) ^ 2 :=
  TaylorGoldsteinMode.howard_semicircle h (fun _ _ => le_rfl) hm hM

end FluidDynamics.HydrodynamicStability
