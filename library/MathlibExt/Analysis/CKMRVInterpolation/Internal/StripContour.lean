/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Holomorphic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.CKMRVInterpolation.Internal.Periodic

/-!
# Functions with a moderate difference of period two

Let `U` be holomorphic on the upper half-plane, at most of exponential growth at the cusp, and let
`U(z + 2) - U(z)` be of moderate growth. Then `U` is, for `|Re z| ≤ 1 / 2` and `Im z ≥ 1`, the sum
of a combination of the exponentials `exp(-π i j z)` with `j ≥ 1` and a function of moderate growth,
with bounds uniform in families. The proof integrates `U` against the kernel `X^p / (X - 1)`,
`X = exp(π i (ζ - z))`, over the boundary of a rectangle of width two.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

-- The exponential of period two, equal to one at `z`.
private noncomputable def expo (z ζ : ℂ) : ℂ := exp (π * I * (ζ - z))

public section

private lemma norm_expo (z ζ : ℂ) : ‖expo z ζ‖ = Real.exp (-π * (ζ.im - z.im)) := by
  rw [expo, Complex.norm_exp]
  congr 1
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    mul_im, add_zero, sub_im, zero_sub]
  ring

private lemma expo_self (z : ℂ) : expo z z = 1 := by simp [expo]

private lemma differentiable_expo (z : ℂ) : Differentiable ℂ (expo z) := by unfold expo; fun_prop

private lemma expo_eq_one_iff {z ζ : ℂ} : expo z ζ = 1 ↔ ∃ n : ℤ, ζ = z + 2 * n := by
  rw [expo, Complex.exp_eq_one_iff]
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (π : ℂ) * I * (ζ - z) = π * I * (2 * n) := by rw [hn]; ring
    linear_combination mul_left_cancel₀ hpi this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

private lemma expo_ne_one {z ζ : ℂ} (hz : |z.re| < 1) (hζ : ζ.re ∈ Icc (-1 : ℝ) 1) (h : ζ ≠ z) :
    expo z ζ ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := expo_eq_one_iff.mp h1
  have h2 : ζ.re = z.re + 2 * n := by rw [hn]; simp
  obtain ⟨h3, h4⟩ := abs_lt.mp hz
  have h5 : n = 0 := by
    have h6 : (2 * n : ℝ) < 2 := by linarith [hζ.2]
    have h7 : (-2 : ℝ) < 2 * n := by linarith [hζ.1]
    have h8 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have h9 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    omega
  rw [h5] at hn
  exact h (by simpa using hn)

/-! ### The integral of the kernel over the boundary -/

private lemma integral_comp_circleMap (φ : ℂ → ℂ) (R x₀ : ℝ) :
    ∫ x in (-1 : ℝ)..1, φ (circleMap 0 R (π * x - π * x₀)) = 2 * Real.circleAverage φ 0 R := by
  have h1 := intervalIntegral.integral_comp_mul_sub (a := -1) (b := 1)
    (fun θ ↦ φ (circleMap 0 R θ)) Real.pi_ne_zero (π * x₀)
  rw [h1]
  have hper : Function.Periodic (fun θ ↦ φ (circleMap 0 R θ)) (2 * π) := fun θ ↦ by
    simp only [periodic_circleMap 0 R θ]
  have h2 := hper.intervalIntegral_add_eq (π * -1 - π * x₀) 0
  rw [show π * -1 - π * x₀ + 2 * π = π * 1 - π * x₀ by ring, zero_add] at h2
  rw [h2, Real.circleAverage_def, Complex.real_smul, Complex.real_smul]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private lemma expo_eq_circleMap (z : ℂ) (x y : ℝ) :
    expo z (x + y * I) = circleMap 0 (Real.exp (-π * (y - z.im))) (π * x - π * z.re) := by
  rw [expo, circleMap_zero, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have h1 : z = z.re + z.im * I := (re_add_im z).symm
  push_cast
  nth_rewrite 1 [h1]
  linear_combination (π * y - π * z.im : ℂ) * I_sq

private lemma integral_kernel_top {z : ℂ} {y : ℝ} (h : z.im < y) :
    ∫ x in (-1 : ℝ)..1, (expo z (x + y * I) - 1)⁻¹ = -2 := by
  simp only [expo_eq_circleMap]
  rw [integral_comp_circleMap fun w ↦ (w - 1)⁻¹]
  set R := Real.exp (-π * (y - z.im)) with hR
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h1 : Real.circleAverage (fun w : ℂ ↦ (w - 1)⁻¹) 0 R = (0 - 1)⁻¹ := by
    apply DiffContOnCl.circleAverage
    apply DifferentiableOn.diffContOnCl
    intro w hw
    rw [abs_of_pos (Real.exp_pos _), closure_ball _ (Real.exp_pos _).ne',
      mem_closedBall_zero_iff] at hw
    have hw1 : w - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0, norm_one] at hw
      linarith
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1)⁻¹) w :=
      DifferentiableAt.fun_inv (by fun_prop) hw1
    exact h2.differentiableWithinAt
  rw [h1]; norm_num

private lemma integral_kernel_bottom {z : ℂ} {y : ℝ} (h : y < z.im) :
    ∫ x in (-1 : ℝ)..1, (expo z (x + y * I) - 1)⁻¹ = 0 := by
  simp only [expo_eq_circleMap]
  rw [integral_comp_circleMap fun w ↦ (w - 1)⁻¹]
  set R := Real.exp (-π * (y - z.im)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (by nlinarith [Real.pi_pos])
  have hRi : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  -- inversion of the circle
  have h1 : Real.circleAverage (fun w : ℂ ↦ (w - 1)⁻¹) 0 R =
      Real.circleAverage (fun w : ℂ ↦ w * (1 - w)⁻¹) 0 R⁻¹ := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    have h2 : ∀ θ : ℝ, (circleMap 0 R θ - 1)⁻¹ =
        (fun θ ↦ circleMap 0 R⁻¹ θ * (1 - circleMap 0 R⁻¹ θ)⁻¹) (-θ) := by
      intro θ
      have h3 : circleMap 0 R θ * circleMap 0 R⁻¹ (-θ) = 1 := by
        rw [circleMap_zero, circleMap_zero, mul_mul_mul_comm, ← Complex.exp_add]
        have : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
        push_cast
        rw [mul_inv_cancel₀ this]
        simp
      have h4 : circleMap 0 R θ ≠ 0 := left_ne_zero_of_mul_eq_one h3
      have h5 : circleMap 0 R⁻¹ (-θ) = (circleMap 0 R θ)⁻¹ := eq_inv_of_mul_eq_one_right h3
      simp only [h5]
      rw [← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ h4]
    simp only [h2]
    rw [intervalIntegral.integral_comp_neg
      fun θ ↦ circleMap 0 R⁻¹ θ * (1 - circleMap 0 R⁻¹ θ)⁻¹, neg_zero]
    have hper : Function.Periodic
        (fun θ ↦ circleMap 0 R⁻¹ θ * (1 - circleMap 0 R⁻¹ θ)⁻¹) (2 * π) := fun θ ↦ by
      simp only [periodic_circleMap 0 R⁻¹ θ]
    have h6 := hper.intervalIntegral_add_eq (-(2 * π)) 0
    rwa [neg_add_cancel, zero_add] at h6
  have h2 : Real.circleAverage (fun w : ℂ ↦ w * (1 - w)⁻¹) 0 R⁻¹ = 0 * (1 - 0)⁻¹ := by
    apply DiffContOnCl.circleAverage
    apply DifferentiableOn.diffContOnCl
    intro w hw
    rw [abs_of_pos (inv_pos.mpr hR0), closure_ball _ (inv_pos.mpr hR0).ne',
      mem_closedBall_zero_iff] at hw
    have hw1 : 1 - w ≠ 0 := by
      intro h0
      rw [← sub_eq_zero.mp h0, norm_one] at hw
      linarith
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w * (1 - w)⁻¹) w :=
      differentiableAt_fun_id.fun_mul (DifferentiableAt.fun_inv (by fun_prop) hw1)
    exact h2.differentiableWithinAt
  rw [h1, h2]; simp

-- The integral of `1 / (X - 1)` over the boundary of the rectangle: the contributions of the two
-- vertical sides cancel.
private lemma expo_right (z : ℂ) (y : ℝ) : expo z (1 + y * I) = expo z (-1 + y * I) := by
  rw [expo, expo,
    show (π : ℂ) * I * (1 + y * I - z) = π * I * (-1 + y * I - z) + 2 * π * I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ### The Cauchy formula -/

variable {f : ℂ → ℂ}

private lemma continuous_side (hf : DifferentiableOn ℂ f {w | 0 < w.im}) (c : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : ContinuousOn (fun y : ℝ ↦ f (c + y * I)) (uIcc a b) := by
  refine hf.continuousOn.comp (by fun_prop) fun y hy ↦ ?_
  rw [uIcc_of_le hab] at hy
  simpa using ha.trans_le hy.1

private lemma continuous_level (hf : DifferentiableOn ℂ f {w | 0 < w.im}) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ ↦ f (x + y * I) := by
  refine hf.continuousOn.comp_continuous (by fun_prop) fun x ↦ ?_
  simpa using hy

private lemma cauchy_expo (hf : DifferentiableOn ℂ f {w | 0 < w.im}) {z : ℂ} (hz : |z.re| < 1)
    {a b : ℝ} (ha : 0 < a) (haz : a < z.im) (hzb : z.im < b) :
    (∫ x in (-1 : ℝ)..1, f (x + a * I) * (expo z (x + a * I) - 1)⁻¹) -
      (∫ x in (-1 : ℝ)..1, f (x + b * I) * (expo z (x + b * I) - 1)⁻¹) +
      I * ∫ y in a..b, (f (1 + y * I) - f (-1 + y * I)) * (expo z (-1 + y * I) - 1)⁻¹ =
      2 * f z := by
  have hz0 : 0 < z.im := ha.trans haz
  have hab : a ≤ b := (haz.trans hzb).le
  have hS : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  -- the quotient `(f ζ - f z) / (X - 1)` with the singularity removed
  set ψ : ℂ → ℂ := fun ζ ↦ dslope f z ζ * (dslope (expo z) z ζ)⁻¹ with hψ
  have hψne : ∀ ζ, ζ ≠ z → ψ ζ = (f ζ - f z) * (expo z ζ - 1)⁻¹ := by
    intro ζ hζ
    have h1 : ζ - z ≠ 0 := sub_ne_zero.mpr hζ
    simp only [hψ, dslope_of_ne _ hζ, slope_def_field, expo_self]
    rw [inv_div, div_mul_div_comm, mul_comm (ζ - z), ← div_mul_div_comm, div_self h1, mul_one,
      div_eq_mul_inv]
  have hd2 : ∀ ζ : ℂ, ζ.re ∈ Icc (-1 : ℝ) 1 → dslope (expo z) z ζ ≠ 0 := by
    intro ζ hζ
    by_cases h : ζ = z
    · rw [h, dslope_same]
      have : HasDerivAt (expo z) (exp (π * I * (z - z)) * (π * I * 1)) z :=
        (((hasDerivAt_id z).sub_const z).const_mul (π * I)).cexp
      rw [this.deriv]
      simp [Real.pi_ne_zero]
    · rw [dslope_of_ne _ h, slope_def_field, expo_self]
      exact div_ne_zero (sub_ne_zero.mpr (expo_ne_one hz hζ h)) (sub_ne_zero.mpr h)
  have hrect : ∀ ζ ∈ (uIcc (-1 : ℝ) 1 ×ℂ uIcc a b), ζ.re ∈ Icc (-1 : ℝ) 1 ∧ 0 < ζ.im := by
    intro ζ hζ
    rw [Complex.mem_reProdIm, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le hab] at hζ
    exact ⟨hζ.1, ha.trans_le hζ.2.1⟩
  have hdf : DifferentiableOn ℂ (dslope f z) {w | 0 < w.im} :=
    (differentiableOn_dslope (hS.mem_nhds hz0)).mpr hf
  have hde : DifferentiableOn ℂ (dslope (expo z) z) univ :=
    (differentiableOn_dslope univ_mem).mpr (differentiable_expo z).differentiableOn
  have hint := Complex.integral_boundary_rect_eq_zero_of_differentiableOn ψ (-1 + a * I) (1 + b * I)
    (by
      have h1 : (-1 + a * I : ℂ).re = -1 := by simp
      have h2 : (1 + b * I : ℂ).re = 1 := by simp
      have h3 : (-1 + a * I : ℂ).im = a := by simp
      have h4 : (1 + b * I : ℂ).im = b := by simp
      rw [h1, h2, h3, h4]
      intro ζ hζ
      obtain ⟨h5, h6⟩ := hrect ζ hζ
      exact (((hdf ζ h6).differentiableAt (hS.mem_nhds h6)).mul
        (((hde ζ (mem_univ ζ)).differentiableAt univ_mem).inv (hd2 ζ h5))).differentiableWithinAt)
  simp only [add_re, neg_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, neg_im, one_im, neg_zero, mul_im, zero_add, ofReal_one, ofReal_neg,
    smul_eq_mul] at hint
  -- on the boundary the function `ψ` is the quotient
  have hne1 : ∀ x y : ℝ, y ≠ z.im → ((x : ℂ) + y * I) ≠ z := by
    intro x y hy h
    exact hy (by rw [← h]; simp)
  have hne2 : ∀ y : ℝ, (1 + y * I : ℂ) ≠ z ∧ (-1 + y * I : ℂ) ≠ z := by
    intro y
    obtain ⟨h1, h2⟩ := abs_lt.mp hz
    constructor
    · intro h; rw [← h] at h2; simp at h2
    · intro h; rw [← h] at h1; simp at h1
  have hX : ∀ y : ℝ, y ≠ z.im → ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → expo z (x + y * I) - 1 ≠ 0 :=
    fun y hy x hx ↦ sub_ne_zero.mpr (expo_ne_one hz (by simpa using hx) (hne1 x y hy))
  have hXs : ∀ y : ℝ, expo z (-1 + y * I) - 1 ≠ 0 := fun y ↦
    sub_ne_zero.mpr (expo_ne_one hz (by simp) (hne2 y).2)
  -- integrability of the pieces
  have hce : Continuous (expo z) := (differentiable_expo z).continuous
  have hlev : ∀ y : ℝ, y ≠ z.im → 0 < y →
      IntervalIntegrable (fun x : ℝ ↦ f (x + y * I) * (expo z (x + y * I) - 1)⁻¹) volume (-1) 1 ∧
      IntervalIntegrable (fun x : ℝ ↦ (expo z (x + y * I) - 1)⁻¹) volume (-1) 1 := by
    intro y hy hy0
    have h1 : ContinuousOn (fun x : ℝ ↦ (expo z (x + y * I) - 1)⁻¹) (uIcc (-1) 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      exact hX y hy x hx
    exact ⟨((continuous_level hf hy0).continuousOn.mul h1).intervalIntegrable,
      h1.intervalIntegrable⟩
  have hsideK : ContinuousOn (fun y : ℝ ↦ (expo z (-1 + y * I) - 1)⁻¹) (uIcc a b) :=
    ContinuousOn.inv₀ (by fun_prop) fun y _ ↦ hXs y
  have hs1 : IntervalIntegrable (fun y : ℝ ↦ f (1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹)
      volume a b := by
    have h := ((continuous_side hf 1 ha hab).mul hsideK).intervalIntegrable (μ := volume)
    simp only [ofReal_one] at h
    exact h
  have hs2 : IntervalIntegrable (fun y : ℝ ↦ f (-1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹)
      volume a b := by
    have h := ((continuous_side hf (-1) ha hab).mul hsideK).intervalIntegrable (μ := volume)
    simp only [ofReal_neg, ofReal_one] at h
    exact h
  have hs3 : IntervalIntegrable (fun y : ℝ ↦ f z * (expo z (-1 + y * I) - 1)⁻¹) volume a b :=
    (hsideK.intervalIntegrable).const_mul _
  have ha' : a ≠ z.im := haz.ne
  have hb' : b ≠ z.im := hzb.ne'
  have e1 : ∀ y : ℝ, y ≠ z.im → 0 < y → ∫ x in (-1 : ℝ)..1, ψ (x + y * I) =
      (∫ x in (-1 : ℝ)..1, f (x + y * I) * (expo z (x + y * I) - 1)⁻¹) -
        f z * ∫ x in (-1 : ℝ)..1, (expo z (x + y * I) - 1)⁻¹ := by
    intro y hy hy0
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hlev y hy hy0).1 ((hlev y hy hy0).2.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hψne _ (hne1 x y hy)]; ring
  have e2 : ∫ y in a..b, ψ (1 + y * I) =
      (∫ y in a..b, f (1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹) -
        ∫ y in a..b, f z * (expo z (-1 + y * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_sub hs1 hs3]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hψne _ (hne2 y).1, expo_right]; ring
  have e3 : ∫ y in a..b, ψ (-1 + y * I) =
      (∫ y in a..b, f (-1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹) -
        ∫ y in a..b, f z * (expo z (-1 + y * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_sub hs2 hs3]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hψne _ (hne2 y).2]; ring
  rw [e1 a ha' ha, e1 b hb' (hz0.trans hzb), e2, e3, integral_kernel_bottom haz,
    integral_kernel_top hzb] at hint
  have e4 : ∫ y in a..b, (f (1 + y * I) - f (-1 + y * I)) * (expo z (-1 + y * I) - 1)⁻¹ =
      (∫ y in a..b, f (1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹) -
        ∫ y in a..b, f (-1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹ := by
    rw [← intervalIntegral.integral_sub hs1 hs2]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [e4]
  linear_combination hint

/-! ### Estimates on the sides of the half-strip -/

section Estimates

open UpperHalfPlane (ofComplex)

private lemma size_ofComplex {x y : ℝ} (hy : 0 < y) :
    size (ofComplex (x + y * I)) = (1 + x ^ 2 + y ^ 2) / y := by
  have h : 0 < (x + y * I : ℂ).im := by simpa using hy
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos h, size_eq, normSq_eq]
  have h1 : UpperHalfPlane.re ⟨x + y * I, h⟩ = x := by change (x + y * I : ℂ).re = x; simp
  have h2 : UpperHalfPlane.im ⟨x + y * I, h⟩ = y := by change (x + y * I : ℂ).im = y; simp
  rw [h1, h2]; ring

private lemma im_ofComplex {x y : ℝ} (hy : 0 < y) : (ofComplex (x + y * I)).im = y := by
  have h : 0 < (x + y * I : ℂ).im := by simpa using hy
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos h]
  change (x + y * I : ℂ).im = y
  simp

-- The size on the side `Re = -1`, against the decay of the kernel.
private lemma exists_side_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y t : ℝ, 1 / 2 ≤ y → 0 ≤ t →
    size (ofComplex (-1 + y * I)) ^ m * min 1 (Real.exp (-π * (y - t))) ≤
      C * (1 + t) ^ (m + 2) * (1 + y ^ 2)⁻¹ := by
  refine ⟨4 ^ (m + 2) * (Real.exp π * (m + 2).factorial), by positivity, fun y t hy ht ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have h1 : size (ofComplex (-1 + y * I)) ≤ 4 + y := by
    have := size_ofComplex (x := -1) hy0
    push_cast at this
    rw [this, div_le_iff₀ hy0]
    nlinarith
  have h2 : size (ofComplex (-1 + y * I)) ^ m ≤ (4 + y) ^ m :=
    pow_le_pow_left₀ (size_nonneg _) h1 m
  have hmin : 0 ≤ min 1 (Real.exp (-π * (y - t))) := le_min zero_le_one (Real.exp_pos _).le
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 : 1 + y ^ 2 ≤ (4 + y) ^ 2 := by nlinarith
  have h4 : size (ofComplex (-1 + y * I)) ^ m * min 1 (Real.exp (-π * (y - t))) * (1 + y ^ 2) ≤
      (4 + y) ^ (m + 2) * min 1 (Real.exp (-π * (y - t))) := by
    rw [pow_add]
    have : 0 ≤ (4 + y) ^ m := by positivity
    calc _ ≤ (4 + y) ^ m * min 1 (Real.exp (-π * (y - t))) * (4 + y) ^ 2 := by gcongr
      _ = _ := by ring
  refine h4.trans ?_
  have hf : (1 : ℝ) ≤ Real.exp π * (m + 2).factorial := by
    have h5 : (1 : ℝ) ≤ Real.exp π := Real.one_le_exp Real.pi_pos.le
    have h6 : (1 : ℝ) ≤ (m + 2).factorial := by exact_mod_cast (m + 2).factorial_pos
    nlinarith
  rcases le_or_gt y t with h5 | h5
  · calc (4 + y) ^ (m + 2) * min 1 (Real.exp (-π * (y - t))) ≤ (4 * (1 + t)) ^ (m + 2) * 1 := by
          gcongr
          · linarith
          · exact min_le_left _ _
      _ = 4 ^ (m + 2) * 1 * (1 + t) ^ (m + 2) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  · set s := y - t with hs
    have hs0 : 0 < s := by linarith
    have h6 : 4 + y ≤ 4 * (1 + t) * (1 + s) := by
      have : y = t + s := by rw [hs]; ring
      rw [this]; nlinarith [mul_nonneg ht hs0.le]
    have h7 : (1 + s) ^ (m + 2) * Real.exp (-π * s) ≤ Real.exp π * (m + 2).factorial := by
      have h8 := im_pow_le_exp (m + 2) (by linarith : 0 ≤ 1 + s)
      calc (1 + s) ^ (m + 2) * Real.exp (-π * s)
          ≤ (m + 2).factorial * Real.exp (π * (1 + s)) * Real.exp (-π * s) := by gcongr
        _ = _ := by
            rw [mul_assoc, ← Real.exp_add, show π * (1 + s) + -π * s = π by ring]; ring
    calc (4 + y) ^ (m + 2) * min 1 (Real.exp (-π * s))
        ≤ (4 * (1 + t) * (1 + s)) ^ (m + 2) * Real.exp (-π * s) := by
          gcongr
          exact min_le_right _ _
      _ = 4 ^ (m + 2) * (1 + t) ^ (m + 2) * ((1 + s) ^ (m + 2) * Real.exp (-π * s)) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ 4 ^ (m + 2) * (1 + t) ^ (m + 2) * (Real.exp π * (m + 2).factorial) := by gcongr
      _ = _ := by ring

-- Integrals over the side against a decaying kernel.
private lemma side_integral {m : ℕ} {C A K t : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hC : ∀ y t : ℝ, 1 / 2 ≤ y → 0 ≤ t →
      size (ofComplex (-1 + y * I)) ^ m * min 1 (Real.exp (-π * (y - t))) ≤
        C * (1 + t) ^ (m + 2) * (1 + y ^ 2)⁻¹) {D k : ℝ → ℂ}
    (hDc : ContinuousOn D (Ici (1 / 2))) (hkc : ContinuousOn k (Ici (1 / 2)))
    (hD : ∀ y, 1 / 2 ≤ y → ‖D y‖ ≤ A * size (ofComplex (-1 + y * I)) ^ m)
    (hk : ∀ y, 1 / 2 ≤ y → ‖k y‖ ≤ K * min 1 (Real.exp (-π * (y - t)))) :
    IntegrableOn (fun y ↦ D y * k y) (Ioi (1 / 2)) ∧
      ‖∫ y in Ioi (1 / 2 : ℝ), D y * k y‖ ≤ A * K * C * (1 + t) ^ (m + 2) * π := by
  have hb : ∀ y ∈ Ioi (1 / 2 : ℝ), ‖D y * k y‖ ≤
      A * K * C * (1 + t) ^ (m + 2) * (1 + y ^ 2)⁻¹ := by
    intro y hy
    have hy' : (1 / 2 : ℝ) ≤ y := le_of_lt hy
    have hs : 0 ≤ size (ofComplex (-1 + y * I)) ^ m := pow_nonneg (size_nonneg _) m
    have hm : 0 ≤ min 1 (Real.exp (-π * (y - t))) := le_min zero_le_one (Real.exp_pos _).le
    rw [norm_mul]
    calc ‖D y‖ * ‖k y‖ ≤ (A * size (ofComplex (-1 + y * I)) ^ m) *
          (K * min 1 (Real.exp (-π * (y - t)))) :=
          mul_le_mul (hD y hy') (hk y hy') (norm_nonneg _) (by positivity)
      _ = A * K * (size (ofComplex (-1 + y * I)) ^ m * min 1 (Real.exp (-π * (y - t)))) := by ring
      _ ≤ A * K * (C * (1 + t) ^ (m + 2) * (1 + y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hC y t hy' ht) (by positivity)
      _ = _ := by ring
  have hi : Integrable fun y : ℝ ↦ A * K * C * (1 + t) ^ (m + 2) * (1 + y ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  have hmeas : AEStronglyMeasurable (fun y ↦ D y * k y) (volume.restrict (Ioi (1 / 2))) :=
    ((hDc.mul hkc).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine ⟨hi.integrableOn.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall hb)), ?_⟩
  refine (norm_integral_le_of_norm_le hi.integrableOn ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall hb))).trans ?_
  have h0 : 0 ≤ A * K * C * (1 + t) ^ (m + 2) := by
    have h1 := (norm_nonneg _).trans (hb 1 (by norm_num))
    have h2 : (0 : ℝ) < (1 + (1 : ℝ) ^ 2)⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_left h1 h2
  refine (setIntegral_le_integral hi (Eventually.of_forall fun y ↦ by positivity)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

-- On the sides the kernel `X / (X - 1)` is at most `min 1 |X|`.
private lemma norm_kernel_side_le {z : ℂ} (hz : |z.re| ≤ 1 / 2) (y : ℝ) :
    ‖expo z (-1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹‖ ≤
      min 1 (Real.exp (-π * (y - z.im))) := by
  set X := expo z (-1 + y * I) with hX
  have hn : ‖X‖ = Real.exp (-π * (y - z.im)) := by rw [hX, norm_expo]; simp
  have hre : X.re ≤ 0 := by
    have h1 : X = Real.exp (-π * (y - z.im)) * exp ((-(π * (1 + z.re)) : ℝ) * I) := by
      rw [hX, expo, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have h1 : z = z.re + z.im * I := (re_add_im z).symm
      push_cast
      nth_rewrite 1 [h1]
      linear_combination (π * y - π * z.im : ℂ) * I_sq
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    obtain ⟨h2, h3⟩ := abs_le.mp hz
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]
  have h1 : 1 ≤ ‖X - 1‖ ^ 2 ∧ ‖X‖ ^ 2 ≤ ‖X - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    constructor <;> nlinarith [mul_self_nonneg X.im, mul_self_nonneg X.re]
  have h2 : 1 ≤ ‖X - 1‖ := by
    by_contra h; push Not at h
    nlinarith [norm_nonneg (X - 1), h1.1]
  have h3 : ‖X‖ ≤ ‖X - 1‖ := le_of_sq_le_sq h1.2 (norm_nonneg _)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  refine le_min ?_ ?_
  · rw [div_le_one (by linarith)]; exact h3
  · rw [← hn]; exact div_le_self (norm_nonneg X) h2

private lemma expo_pow_identity {X : ℂ} (hX : X - 1 ≠ 0) (M : ℕ) :
    X ^ (M + 1) * (X - 1)⁻¹ = ∑ j ∈ Finset.Icc 1 M, X ^ j + X * (X - 1)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linear_combination ih + X ^ (M + 1) * mul_inv_cancel₀ hX

private lemma expo_pow_eq (z ζ : ℂ) (j : ℕ) :
    expo z ζ ^ j = exp (-(π * I * j * z)) * exp (π * I * j * ζ) := by
  rw [expo, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; ring

private lemma tendsto_top_aux (m : ℕ) :
    Tendsto (fun Y : ℝ ↦ (2 + Y) ^ m * Real.exp (-π * Y)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
  have h2 := h1.const_mul (Real.exp 2)
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with Y hY
    positivity
  · filter_upwards [eventually_ge_atTop 0] with Y hY
    simp only [Function.comp_apply, id_eq]
    have h3 : Real.exp (-π * Y) ≤ Real.exp 2 * Real.exp (-(2 + Y)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    calc (2 + Y) ^ m * Real.exp (-π * Y)
        ≤ (2 + Y) ^ m * (Real.exp 2 * Real.exp (-(2 + Y))) := by gcongr
      _ = _ := by ring

variable {ι : Type*}

-- Twice the coefficients of the singular part (`exists_singular_part`).
private noncomputable def singCoeff (U : ℂ → ℂ) (j : ℕ) : ℂ :=
  (∫ x in (-1 : ℝ)..1, U (x + (1 / 2 : ℝ) * I) * exp (π * I * j * (x + (1 / 2 : ℝ) * I))) +
    I * ∫ y in Ioi (1 / 2 : ℝ), (U (1 + y * I) - U (-1 + y * I)) * exp (π * I * j * (-1 + y * I))

-- Let the functions `U i` be holomorphic on the upper half-plane. Suppose that for `Im z ≥ 1 / 2`
-- they are bounded by a power of the size times `exp(π M Im z)` and their differences
-- `U i (z + 2) - U i z` by a power of the size, uniformly in the family. Then for `|Re z| ≤ 1 / 2`
-- and `Im z ≥ 1` each `U i` differs from a combination of the exponentials `exp(-π i j z)`,
-- `1 ≤ j ≤ M`, by at most a constant times a power of the size. The constants, the power and the
-- bound of the coefficients are the same for the whole family.
theorem exists_singular_part {U : ι → UpperHalfPlane → ℂ} (hU : ∀ i, Hol (U i)) {A : ℝ}
    {m M : ℕ} (hA : 0 ≤ A)
    (hgrow : ∀ i (z : UpperHalfPlane), 1 / 2 ≤ z.im →
      ‖U i z‖ ≤ A * size z ^ m * Real.exp (π * M * z.im))
    (hdiff : ∀ i (z : UpperHalfPlane), 1 / 2 ≤ z.im →
      ‖U i (ModularGroup.T • ModularGroup.T • z) - U i z‖ ≤ A * size z ^ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ m' : ℕ, ∃ c : ι → ℕ → ℂ, (∀ i, ∀ j ≥ 1, ‖c i j‖ ≤ B) ∧
      ∀ i (z : UpperHalfPlane), |z.re| ≤ 1 / 2 → 1 ≤ z.im →
        ‖U i z - ∑ j ∈ Finset.Icc 1 M, c i j * exp (-(π * I * j * z))‖ ≤ B * size z ^ m' := by
  obtain ⟨C, hC, hside⟩ := exists_side_bound m
  -- the functions on the complex plane and their differences on the side
  set V : ι → ℂ → ℂ := fun i ↦ U i ∘ ofComplex with hV
  set D : ι → ℝ → ℂ := fun i y ↦ V i (1 + y * I) - V i (-1 + y * I) with hDdef
  have hVd : ∀ i, DifferentiableOn ℂ (V i) {w | 0 < w.im} := hU
  have him : ∀ {x y : ℝ}, 0 < y → 0 < (x + y * I : ℂ).im := fun hy ↦ by simpa using hy
  have hDc : ∀ i, ContinuousOn (D i) (Ici (1 / 2)) := by
    intro i
    have h1 : ∀ c : ℝ, ContinuousOn (fun y : ℝ ↦ V i (c + y * I)) (Ici (1 / 2)) := fun c ↦
      (hVd i).continuousOn.comp (by fun_prop) fun y hy ↦ by
        have : (1 / 2 : ℝ) ≤ y := hy
        exact him (by linarith)
    have h2 := (h1 1).sub (h1 (-1))
    simp only [ofReal_one, ofReal_neg] at h2
    exact h2
  have hD : ∀ i y, 1 / 2 ≤ y → ‖D i y‖ ≤ A * size (ofComplex (-1 + y * I)) ^ m := by
    intro i y hy
    have hy0 : 0 < y := by linarith
    have h0 : 0 < (-1 + y * I : ℂ).im := by simpa using hy0
    have h1 := hdiff i (ofComplex (-1 + y * I)) (by
      have := im_ofComplex (x := -1) hy0
      push_cast at this
      rw [this]; exact hy)
    have h2 : ModularGroup.T • ModularGroup.T • (ofComplex (-1 + y * I)) =
        ofComplex (1 + y * I) := by
      have h3 : 0 < (1 + y * I : ℂ).im := by simpa using hy0
      ext
      rw [coe_T_smul, coe_T_smul, UpperHalfPlane.ofComplex_apply_of_im_pos h0,
        UpperHalfPlane.ofComplex_apply_of_im_pos h3]
      ring
    rw [h2] at h1
    exact h1
  -- the values on the bottom
  set A' := A * 5 ^ m * Real.exp (π * M) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  have hbot : ∀ i, ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → ‖V i (x + (1 / 2 : ℝ) * I)‖ ≤ A' := by
    intro i x hx
    have h1 := im_ofComplex (x := x) (y := 1 / 2) (by norm_num)
    have h2 : size (ofComplex (x + (1 / 2 : ℝ) * I)) ≤ 5 := by
      rw [size_ofComplex (by norm_num)]
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    refine (hgrow i (ofComplex (x + (1 / 2 : ℝ) * I)) (by rw [h1])).trans ?_
    rw [h1, hA']
    have h3 : Real.exp (π * M * (1 / 2)) ≤ Real.exp (π * M) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) M)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg _) h2 m) hA) h3
      (Real.exp_pos _).le (by positivity)
  set c : ι → ℕ → ℂ := fun i j ↦ 1 / 2 * singCoeff (V i) j with hc
  -- the kernels on the side
  have hkj : ∀ j : ℕ, 1 ≤ j → ∀ y : ℝ, 1 / 2 ≤ y →
      ‖exp (π * I * j * (-1 + y * I))‖ ≤ 1 * min 1 (Real.exp (-π * (y - 0))) := by
    intro j hj y hy
    have h1 : ‖exp (π * I * j * (-1 + y * I))‖ = Real.exp (-π * j * y) := by
      rw [Complex.norm_exp]; congr 1; simp
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [h1, one_mul, sub_zero]
    refine le_min (Real.exp_le_one_iff.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · have : 0 ≤ π * j * y := by positivity
      linarith
    · have : π * y ≤ π * j * y := by
        have h2 : 0 ≤ π * y := by positivity
        nlinarith
      linarith
  have hsj := fun i (j : ℕ) (hj : 1 ≤ j) ↦ side_integral (t := 0) hA zero_le_one le_rfl hside
    (hDc i) (k := fun y : ℝ ↦ exp (π * I * j * (-1 + y * I))) (by fun_prop) (hD i) (hkj j hj)
  obtain ⟨P, hP⟩ : ∃ P, P = A * 1 * C * (1 + 0) ^ (m + 2) * π := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A * 1 * C * 2 ^ (m + 2) * π := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set B := 6 * A' + P + Q with hB
  refine ⟨B, by positivity, m + 2, c, fun i j hj ↦ ?_, fun i z hz hy ↦ ?_⟩
  · -- the coefficients are bounded
    have h1 : ‖∫ x in (-1 : ℝ)..1, V i (x + (1 / 2 : ℝ) * I) *
        exp (π * I * j * (x + (1 / 2 : ℝ) * I))‖ ≤ A' * 1 * |1 - (-1)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [norm_mul]
      gcongr
      · exact hbot i x ⟨hx.1.le, hx.2⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          natCast_re, zero_mul, mul_im, add_zero, natCast_im, add_re, add_im, zero_add, zero_sub]
        have : 0 ≤ π * j * (1 / 2) := by positivity
        linarith
    have h2 := (hsj i j hj).2
    rw [← hP] at h2
    have h3 : ‖c i j‖ ≤ 1 / 2 * (A' * 1 * |1 - (-1)| + P) := by
      simp only [hc, singCoeff]
      rw [norm_mul]
      gcongr
      · norm_num
      · refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, norm_I, one_mul]
        exact h2
    refine h3.trans ?_
    rw [hB, show |(1 : ℝ) - (-1)| = 2 by norm_num]
    linarith
  · -- the Cauchy formula on the rectangles of height tending to infinity
    set t := z.im with ht
    have ht0 : 0 < t := z.im_pos
    have hz' : |(z : ℂ).re| ≤ 1 / 2 := hz
    have hz1 : |(z : ℂ).re| < 1 := by linarith
    have hzim : (z : ℂ).im = t := rfl
    set f : ℂ → ℂ := fun ζ ↦ V i ζ * expo z ζ ^ (M + 1) with hf
    have hfd : DifferentiableOn ℂ f {w | 0 < w.im} :=
      (hVd i).mul ((differentiable_expo z).pow (M + 1)).differentiableOn
    have hfz : f z = U i z := by
      simp only [hf, expo_self, one_pow, mul_one, hV, Function.comp_apply,
        UpperHalfPlane.ofComplex_apply]
    set K : ℝ → ℂ := fun y ↦ expo z (-1 + y * I) * (expo z (-1 + y * I) - 1)⁻¹ with hK
    have hK1 : ∀ y : ℝ, expo z (-1 + y * I) - 1 ≠ 0 := by
      intro y
      refine sub_ne_zero.mpr (expo_ne_one hz1 (by simp) fun h ↦ ?_)
      rw [← h] at hz1; simp at hz1
    have hKc : Continuous K := by
      have h1 : Continuous fun y : ℝ ↦ expo z (-1 + y * I) :=
        (differentiable_expo z).continuous.comp (by fun_prop)
      exact h1.mul ((h1.sub continuous_const).inv₀ hK1)
    have hKb : ∀ y : ℝ, 1 / 2 ≤ y → ‖K y‖ ≤ 1 * min 1 (Real.exp (-π * (y - t))) := fun y _ ↦ by
      rw [one_mul]; exact norm_kernel_side_le hz' y
    have hKs := side_integral (t := t) hA zero_le_one ht0.le hside (hDc i) hKc.continuousOn
      (hD i) hKb
    -- the powers of `X`
    set E : ℕ → ℂ := fun j ↦ exp (-(π * I * j * z)) with hE
    have hXj : ∀ (j : ℕ) (ζ : ℂ), expo z ζ ^ j = E j * exp (π * I * j * ζ) := fun j ζ ↦
      expo_pow_eq z ζ j
    -- the integral over the side
    have hid : ∀ y : ℝ, (f (1 + y * I) - f (-1 + y * I)) * (expo z (-1 + y * I) - 1)⁻¹ =
        ∑ j ∈ Finset.Icc 1 M, E j * (D i y * exp (π * I * j * (-1 + y * I))) + D i y * K y := by
      intro y
      have h1 : f (1 + y * I) - f (-1 + y * I) = D i y * expo z (-1 + y * I) ^ (M + 1) := by
        simp only [hf, hDdef, expo_right]; ring
      rw [h1, mul_assoc, expo_pow_identity (hK1 y), mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hXj]; ring
    have hij : ∀ j ∈ Finset.Icc 1 M, IntegrableOn
        (fun y ↦ E j * (D i y * exp (π * I * j * (-1 + y * I)))) (Ioi (1 / 2)) := fun j hj ↦
      (hsj i j (Finset.mem_Icc.mp hj).1).1.const_mul _
    have hside1 : IntegrableOn (fun y : ℝ ↦ (f (1 + y * I) - f (-1 + y * I)) *
        (expo z (-1 + y * I) - 1)⁻¹) (Ioi (1 / 2)) := by
      simp only [hid]
      exact (integrable_finsetSum _ hij).add hKs.1
    have hside2 : ∫ y in Ioi (1 / 2 : ℝ), (f (1 + y * I) - f (-1 + y * I)) *
        (expo z (-1 + y * I) - 1)⁻¹ =
        ∑ j ∈ Finset.Icc 1 M,
          E j * (∫ y in Ioi (1 / 2 : ℝ), D i y * exp (π * I * j * (-1 + y * I))) +
          ∫ y in Ioi (1 / 2 : ℝ), D i y * K y := by
      simp only [hid]
      rw [integral_add (integrable_finsetSum _ hij) hKs.1, integral_finsetSum _ hij]
      simp only [integral_const_mul]
    -- the top side tends to zero
    have htop : Tendsto (fun Y : ℝ ↦ ∫ x in (-1 : ℝ)..1, f (x + Y * I) *
        (expo z (x + Y * I) - 1)⁻¹) atTop (𝓝 0) := by
      have h1 := (tendsto_top_aux m).const_mul (2 * A * Real.exp (π * (M + 1) * t) * |1 - (-1)|)
      rw [mul_zero] at h1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop (t + 1)] with Y hY
      have hY0 : 0 < Y := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * A * Real.exp (π * (M + 1) * t) * ((2 + Y) ^ m * Real.exp (-π * Y)))
        fun x hx ↦ ?_).trans (le_of_eq (by ring))
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have h2 : ‖expo z (x + Y * I)‖ = Real.exp (-π * (Y - t)) := by
        rw [norm_expo, hzim]; simp
      have h3 : ‖(expo z (x + Y * I) - 1)⁻¹‖ ≤ 2 := by
        have h4 : Real.exp (-π * (Y - t)) ≤ 1 / 2 := by
          have h5 : Real.exp (-π * (Y - t)) ≤ Real.exp (-1) := by
            apply Real.exp_le_exp.mpr; nlinarith [Real.pi_gt_three]
          linarith [Real.exp_neg_one_lt_half]
        have h5 : 1 / 2 ≤ ‖expo z (x + Y * I) - 1‖ := by
          have h6 := norm_sub_norm_le (1 : ℂ) (expo z (x + Y * I))
          rw [norm_one, h2, norm_sub_rev] at h6
          linarith
        rw [norm_inv, inv_le_comm₀ (by linarith) two_pos]
        linarith
      have h4 : ‖V i (x + Y * I)‖ ≤ A * (2 + Y) ^ m * Real.exp (π * M * Y) := by
        have h5 := im_ofComplex (x := x) hY0
        have h6 : size (ofComplex (x + Y * I)) ≤ 2 + Y := by
          rw [size_ofComplex hY0, div_le_iff₀ hY0]
          have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          nlinarith
        refine (hgrow i (ofComplex (x + Y * I)) (by rw [h5]; linarith)).trans ?_
        rw [h5]
        gcongr
        exact size_nonneg _
      simp only [hf]
      rw [norm_mul, norm_mul, norm_pow, h2, ← Real.exp_nat_mul]
      calc ‖V i (x + Y * I)‖ * Real.exp (((M + 1 : ℕ) : ℝ) * (-π * (Y - t))) *
            ‖(expo z (x + Y * I) - 1)⁻¹‖
          ≤ A * (2 + Y) ^ m * Real.exp (π * M * Y) *
            Real.exp (((M + 1 : ℕ) : ℝ) * (-π * (Y - t))) * 2 := by gcongr
        _ = 2 * A * (2 + Y) ^ m * (Real.exp (π * M * Y) *
            Real.exp (((M + 1 : ℕ) : ℝ) * (-π * (Y - t)))) := by ring
        _ = 2 * A * (2 + Y) ^ m * (Real.exp (π * (M + 1) * t) * Real.exp (-π * Y)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            push_cast; ring
        _ = _ := by ring
    -- the formula in the limit
    have hcauchy : (∫ x in (-1 : ℝ)..1, f (x + (1 / 2 : ℝ) * I) *
        (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹) + I * ∫ y in Ioi (1 / 2 : ℝ),
        (f (1 + y * I) - f (-1 + y * I)) * (expo z (-1 + y * I) - 1)⁻¹ = 2 * U i z := by
      have h1 := intervalIntegral_tendsto_integral_Ioi (1 / 2 : ℝ) hside1 tendsto_id
      have h2 := (htop.const_sub (∫ x in (-1 : ℝ)..1, f (x + (1 / 2 : ℝ) * I) *
        (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹)).add (h1.const_mul I)
      rw [sub_zero] at h2
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop t] with Y hY
      rw [← hfz]
      exact (cauchy_expo hfd hz1 (by norm_num) (by rw [hzim]; linarith)
        (by rw [hzim]; exact hY)).symm
    -- the integral over the bottom
    have hXb : ∀ x : ℝ, 2 ≤ ‖expo z (x + (1 / 2 : ℝ) * I)‖ := by
      intro x
      rw [norm_expo, hzim]
      have h1 : (x + (1 / 2 : ℝ) * I : ℂ).im = 1 / 2 := by simp
      rw [h1]
      have h2 : Real.exp 1 ≤ Real.exp (-π * (1 / 2 - t)) := by
        apply Real.exp_le_exp.mpr; nlinarith [Real.pi_gt_three]
      linarith [Real.exp_one_gt_d9]
    have hXb1 : ∀ x : ℝ, expo z (x + (1 / 2 : ℝ) * I) - 1 ≠ 0 := by
      intro x h
      have := hXb x
      rw [sub_eq_zero.mp h, norm_one] at this
      linarith
    have hbid : ∀ x : ℝ, f (x + (1 / 2 : ℝ) * I) * (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹ =
        ∑ j ∈ Finset.Icc 1 M, E j * (V i (x + (1 / 2 : ℝ) * I) *
          exp (π * I * j * (x + (1 / 2 : ℝ) * I))) +
        V i (x + (1 / 2 : ℝ) * I) * (expo z (x + (1 / 2 : ℝ) * I) *
          (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹) := by
      intro x
      simp only [hf]
      rw [mul_assoc, expo_pow_identity (hXb1 x), mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hXj]; ring
    have hVc : Continuous fun x : ℝ ↦ V i (x + (1 / 2 : ℝ) * I) :=
      continuous_level (hVd i) (by norm_num)
    have hXc : Continuous fun x : ℝ ↦ expo z (x + (1 / 2 : ℝ) * I) :=
      (differentiable_expo z).continuous.comp (by fun_prop)
    have hbottom : ∫ x in (-1 : ℝ)..1, f (x + (1 / 2 : ℝ) * I) *
        (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹ =
        ∑ j ∈ Finset.Icc 1 M, E j * (∫ x in (-1 : ℝ)..1, V i (x + (1 / 2 : ℝ) * I) *
          exp (π * I * j * (x + (1 / 2 : ℝ) * I))) +
        ∫ x in (-1 : ℝ)..1, V i (x + (1 / 2 : ℝ) * I) * (expo z (x + (1 / 2 : ℝ) * I) *
          (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹) := by
      simp only [hbid]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_const_mul]
      · intro j _
        exact (continuous_const.mul (hVc.mul (by fun_prop))).intervalIntegrable _ _
      · refine (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (hVc.mul (by fun_prop))).intervalIntegrable _ _
      · exact (hVc.mul (hXc.mul ((hXc.sub continuous_const).inv₀ hXb1))).intervalIntegrable _ _
    set R₁ := ∫ x in (-1 : ℝ)..1, V i (x + (1 / 2 : ℝ) * I) * (expo z (x + (1 / 2 : ℝ) * I) *
          (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹) with hR₁
    set R₂ := ∫ y in Ioi (1 / 2 : ℝ), D i y * K y with hR₂
    have hfinal : U i z - ∑ j ∈ Finset.Icc 1 M, c i j * exp (-(π * I * j * z)) =
        1 / 2 * (R₁ + I * R₂) := by
      have h1 : ∑ j ∈ Finset.Icc 1 M, c i j * exp (-(π * I * j * z)) =
          1 / 2 * (∑ j ∈ Finset.Icc 1 M, E j * (∫ x in (-1 : ℝ)..1, V i (x + (1 / 2 : ℝ) * I) *
            exp (π * I * j * (x + (1 / 2 : ℝ) * I))) + I * ∑ j ∈ Finset.Icc 1 M, E j *
            (∫ y in Ioi (1 / 2 : ℝ), D i y * exp (π * I * j * (-1 + y * I)))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hc, singCoeff, hE, hDdef]
        ring
      rw [h1]
      rw [hbottom, hside2] at hcauchy
      linear_combination (-1 / 2 : ℂ) * hcauchy
    have hR₁b : ‖R₁‖ ≤ A' * 2 * |1 - (-1)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [norm_mul]
      have h1 := hXb x
      have h2 : ‖expo z (x + (1 / 2 : ℝ) * I) * (expo z (x + (1 / 2 : ℝ) * I) - 1)⁻¹‖ ≤ 2 := by
        have h3 := norm_sub_norm_le (expo z (x + (1 / 2 : ℝ) * I)) 1
        rw [norm_one] at h3
        rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith
      exact mul_le_mul (hbot i x ⟨hx.1.le, hx.2⟩) h2 (norm_nonneg _) hA'0
    have hs1 := one_le_size z
    have hts : 1 + t ≤ 2 * size z := by linarith [im_le_size z]
    have hR₂b : ‖R₂‖ ≤ Q * size z ^ (m + 2) := by
      refine hKs.2.trans ?_
      calc A * 1 * C * (1 + t) ^ (m + 2) * π ≤ A * 1 * C * (2 * size z) ^ (m + 2) * π := by gcongr
        _ = _ := by rw [mul_pow, hQ]; ring
    rw [hfinal, norm_mul]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 : ‖R₁ + I * R₂‖ ≤ ‖R₁‖ + ‖R₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
    have h3 : (1 : ℝ) ≤ size z ^ (m + 2) := one_le_size_pow z _
    rw [h1, hB]
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hR₁b
    have h4 : 2 * A' ≤ 6 * A' * size z ^ (m + 2) := by nlinarith
    have h5 : 0 ≤ P * size z ^ (m + 2) := by positivity
    have h6 : 0 ≤ Q * size z ^ (m + 2) := by positivity
    calc 1 / 2 * ‖R₁ + I * R₂‖ ≤ 1 / 2 * (A' * 2 * 2 + Q * size z ^ (m + 2)) := by
          gcongr; linarith
      _ ≤ (6 * A' + P + Q) * size z ^ (m + 2) := by nlinarith

end Estimates

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
