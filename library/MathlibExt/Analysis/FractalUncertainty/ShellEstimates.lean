/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.LineHessian
public import MathlibExt.Analysis.FractalUncertainty.ScaleError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates on translates of a shell

The third derivative controls the change of the integrated Hessian under translation.
For a line outside the shell, the integral is zero instead.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff

namespace FractalUncertainty.Shell

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R D m : ℝ} {f : E → ℝ} {θ : E}

/-- A shell of scale `R` has support in the closed ball of radius `3R` about zero. -/
public lemma outer (h : Shell R D m f) : tsupport f ⊆ closedBall 0 (3 * R) :=
  fun _ hx ↦ mem_closedBall_zero_iff.mpr (h.support hx).2

/-- A shell of scale `R` and bound `D` has absolute value at most `R * D`. -/
public lemma size (h : Shell R D m f) (x : E) : |f x| ≤ R * D := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] using h.bound 0
    (by decide) x

/-- For a shell of positive scale, the first derivative has norm at most `D`. -/
public lemma grad (h : Shell R D m f) (hR : 0 < R) (x : E) : ‖fderiv ℝ f x‖ ≤ D := by
  simpa only [norm_iteratedFDeriv_one, pow_one, mul_inv_cancel_left₀ hR.ne'] using h.bound 1
    (by decide) x

/-- The second derivative of a shell of scale `R > 0` has norm at most `D / R`. -/
public lemma hess (h : Shell R D m f) (hR : 0 < R) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ D / R := by
  have hb := h.bound 2 (by decide) x
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hb
  exact hb.trans_eq (by field_simp)

private lemma third (h : Shell R D m f) (hR : 0 < R) (x : E) :
    ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ ≤ D / R ^ 2 := by
  rw [norm_fderiv_iteratedFDeriv]
  exact (h.bound 3 (by decide) x).trans_eq (by field_simp)

/-- A shell of positive scale changes by at most `D` times the length of a displacement. -/
public lemma sub_le (h : Shell R D m f) (hR : 0 < R) (x y : E) :
    |f y - f x| ≤ D * ‖y - x‖ := by
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.smooth.differentiable (by simp) z) (fun z _ ↦ h.grad hR z)
    (mem_univ x) (mem_univ y)

/-- For a shell with `R > 0` and `D ≥ 0`, the symmetric second difference is bounded
by `2D/R` times the squared step length. -/
public lemma second_difference (h : Shell R D m f) (hR : 0 < R) (hD : 0 ≤ D) (x u : E) :
    |f (x + u) + f (x - u) - 2 * f x| ≤ 2 * (D / R) * ‖u‖ ^ 2 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  have hgrad (y : E) (_ : y ∈ closedBall x ‖u‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ D / R * ‖u‖ := by
    rename_i hy
    refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hd.differentiable (by simp) z) (fun z _ ↦ h.hess hR z)
      (mem_univ x) (mem_univ y)).trans ?_
    exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (by positivity)
  have hstep (y : E) (hy : ‖y - x‖ = ‖u‖) :
      |f y - f x - fderiv ℝ f x (y - x)| ≤ D / R * ‖u‖ ^ 2 := by
    have hm : y ∈ closedBall x ‖u‖ := mem_closedBall.mpr (by rw [dist_eq_norm, hy])
    have he := (convex_closedBall x ‖u‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ h.smooth.differentiable (by simp) z) hgrad (mem_closedBall_self (norm_nonneg _)) hm
    rwa [Real.norm_eq_abs, hy, mul_assoc, ← sq] at he
  have hp := hstep (x + u) (by simp)
  have hn := hstep (x - u) (by rw [sub_right_comm, sub_self, zero_sub, norm_neg])
  rw [add_sub_cancel_left] at hp
  rw [sub_right_comm x u x, sub_self, zero_sub, map_neg] at hn
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp).1, (abs_le.mp hn).1],
    by linarith [(abs_le.mp hp).2, (abs_le.mp hn).2]⟩

private lemma second_change (h : Shell R D m f) (hR : 0 < R) (x y v : E) :
    |second f y v v - second f x v v| ≤ D / R ^ 2 * ‖y - x‖ * ‖v‖ ^ 2 := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 f) :=
    (h.smooth.iteratedFDeriv_right (m := 1) (by simp)).differentiable_one
  have hl := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd z) (fun z _ ↦ h.third hR z) (mem_univ x) (mem_univ y)
  have he := (iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ ↦ v)
  rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, Fin.prod_univ_two,
    Real.norm_eq_abs, ← sq] at he
  exact he.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

private lemma second_central (h : Shell R D m f) (hR : 0 < R) (hθ : ‖θ‖ = 1)
    (v : E) (hv : ⟪θ, v⟫ = 0) : (∫ t : ℝ, second f (t • θ) v v) = -m * ‖v‖ ^ 2 := by
  have hc := integral_secondDeriv_of_radialMoment (half_pos hR)
    (h.smooth.of_le (by simp)) h.support h.moment hθ v
  rw [hv, sq (0 : ℝ), mul_zero, sub_zero] at hc
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)) hc
  exact second_eq (h.smooth.contDiffAt.of_le (by simp)) v v

private lemma second_zero (h : Shell R D m f) {y : E} (hy : 3 * R < ‖y‖) (v : E) :
    second f y v v = 0 := by
  have hn : y ∉ tsupport f := fun hmem ↦ hy.not_ge (h.support hmem).2
  rw [second, fderiv_of_notMem_tsupport ℝ (fun h ↦ hn (tsupport_fderiv_subset ℝ h))]
  simp

private lemma line_norm (hθ : ‖θ‖ = 1) {x : E} (hx : ⟪θ, x⟫ = 0) (t : ℝ) :
    ‖x + t • θ‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm θ x, hx, norm_smul, hθ,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Let `R > 0`, `D,m ≥ 0`, and let `x,v` be perpendicular to the unit line direction `θ`.
Moving the central line of a shell to base point `x` costs at most `6 D scaleError ‖x‖ R`
per squared length of `v` in the lower bound for the integrated Hessian along `v`. -/
public lemma line_lower (h : Shell R D m f) (hR : 0 < R) (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hθ : ‖θ‖ = 1) {x v : E} (hx : ⟪θ, x⟫ = 0) (hv : ⟪θ, v⟫ = 0) :
    -(m + 6 * D * scaleError ‖x‖ R) * ‖v‖ ^ 2 ≤
      ∫ t : ℝ, second f (x + t • θ) v v := by
  have hbig (t : ℝ) (ht : 3 * R < |t|) : 3 * R < ‖x + t • θ‖ := by
    refine ht.trans_le ?_
    have ht' : t ^ 2 ≤ ‖x + t • θ‖ ^ 2 := by
      rw [line_norm hθ hx]
      exact le_add_of_nonneg_left (sq_nonneg _)
    simpa only [abs_norm] using sq_le_sq.mp ht'
  by_cases hxR : 3 * R < ‖x‖
  · have hz (t : ℝ) : second f (x + t • θ) v v = 0 := by
      apply h.second_zero _ v
      have hsq : ‖x‖ ^ 2 ≤ ‖x + t • θ‖ ^ 2 := by
        rw [line_norm hθ hx]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact hxR.trans_le (by simpa only [abs_norm] using sq_le_sq.mp hsq)
    simp_rw [hz, integral_zero]
    have he := scaleError_nonneg (norm_nonneg x) hR.le
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  let F := fun t : ℝ ↦ second f (x + t • θ) v v
  let G := fun t : ℝ ↦ second f (t • θ) v v
  have hi : Integrable F := integrable_line_second h.smooth h.outer hθ x v v
  have hj : Integrable G := by
    simpa only [G, zero_add] using integrable_line_second h.smooth h.outer hθ 0 v v
  let I := Icc (-(3 * R)) (3 * R)
  have hdiff (t : ℝ) (_ : t ∈ I) : ‖F t - G t‖ ≤ D / R ^ 2 * ‖x‖ * ‖v‖ ^ 2 := by
    simpa only [F, G, Real.norm_eq_abs, add_sub_cancel_right] using
      h.second_change hR (t • θ) (x + t • θ) v
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hdiff
  have hz (t : ℝ) (ht : t ∉ I) : F t - G t = 0 := by
    have ht' : 3 * R < |t| := lt_of_not_ge (fun h ↦ ht (abs_le.mp h))
    have hn : 3 * R < ‖t • θ‖ := by simpa only [norm_smul, Real.norm_eq_abs, hθ, mul_one]
    unfold F G
    rw [h.second_zero (hbig t ht') v, h.second_zero hn v, sub_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_sub hi hj,
    show (∫ t, G t) = _ from h.second_central hR hθ v hv, Real.norm_eq_abs,
    Real.volume_real_Icc_of_le (by linarith : -(3 * R) ≤ 3 * R)] at hb
  rw [scaleError, ite_eq_left (by linarith : ‖x‖ ≤ 6 * R)]
  have he : D / R ^ 2 * ‖x‖ * ‖v‖ ^ 2 * (3 * R - -(3 * R)) =
      6 * D * (‖x‖ / R) * ‖v‖ ^ 2 := by field_simp; ring
  change _ ≤ ∫ t, F t
  linarith [(abs_le.mp hb).1]

end FractalUncertainty.Shell
