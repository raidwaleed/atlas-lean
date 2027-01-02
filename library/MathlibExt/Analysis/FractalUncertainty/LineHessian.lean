/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.DyadicShell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a Hessian along a line

Removing the component of a test vector parallel to the integration line does not change
the integral. An affine line can also be parametrized from its point nearest the origin.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second derivative at `x` applied to the pair of directions `v,w`. -/
@[expose] public noncomputable def second {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℝ) (x v w : F) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v w

/-- Subtract the component in the direction `θ`. This is the orthogonal projection onto
its perpendicular hyperplane when `θ` is a unit vector. -/
@[expose] public noncomputable def transverse (θ x : E) : E := x - ⟪θ, x⟫ • θ

variable {θ : E} {f : E → ℝ} {R : ℝ}

/-- Squared length of the component orthogonal to a unit vector `θ`. -/
public theorem transverse_norm_sq (hθ : ‖θ‖ = 1) (v : E) :
    ‖transverse θ v‖ ^ 2 = ‖v‖ ^ 2 - ⟪θ, v⟫ ^ 2 := by
  rw [transverse, norm_sub_sq_real, real_inner_smul_right, real_inner_comm v θ,
    norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
  ring

/-- The transverse component is perpendicular to the given unit direction. -/
public lemma transverse_orthogonal (hθ : ‖θ‖ = 1) (x : E) : ⟪θ, transverse θ x⟫ = 0 := by
  rw [transverse, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ]
  ring

private lemma line_bounded (hθ : ‖θ‖ = 1) (x : E) (t : ℝ) (h : ‖x + t • θ‖ ≤ R) :
    |t| ≤ R + ‖x‖ := by
  have h' := norm_sub_le (x + t • θ) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hθ, mul_one] at h'
  exact h'.trans (add_le_add_left h _)

private lemma line_compact (hθ : ‖θ‖ = 1) (x : E) (hs : tsupport f ⊆ closedBall 0 R) :
    HasCompactSupport (fun t : ℝ ↦ f (x + t • θ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(R + ‖x‖)) (b := R + ‖x‖)) ?_
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  exact ht (abs_le.mp (line_bounded hθ x t (mem_closedBall_zero_iff.mp (hs hx))))

/-- For a twice continuously differentiable function at `x`, differentiating the first
partial in direction `w` along `v` gives the Hessian on `v,w`. -/
public lemma second_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 g x) (v w : F) :
    second g x v w = fderiv ℝ (fun z ↦ fderiv ℝ g z w) x v := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) x := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiableAt one_ne_zero) (differentiableAt_const w)]
  simp [second]

private lemma second_support (hf : ContDiff ℝ ∞ f) (v w : E) :
    tsupport (fun x ↦ second f x v w) ⊆ tsupport f := by
  have he (x : E) := second_eq (hf.contDiffAt.of_le (x := x) (by simp)) v w
  simp_rw [he]
  exact (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ w)

/-- For a smooth real function supported in a closed ball, every component of its
Hessian is integrable on any affine line parametrized with unit speed. -/
public lemma integrable_line_second (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R)
    (hθ : ‖θ‖ = 1) (x v w : E) : Integrable fun t : ℝ ↦ second f (x + t • θ) v w := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc : Continuous (fun z ↦ second f z v w) :=
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const
  exact (hc.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • θ)).integrable_of_hasCompactSupport
    (line_compact hθ x ((second_support hf v w).trans hs))

private lemma integral_second_parallel (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R)
    (hθ : ‖θ‖ = 1) (x w : E) : (∫ t : ℝ, second f (x + t • θ) θ w) = 0 := by
  let g := fun t : ℝ ↦ fderiv ℝ f (x + t • θ) w
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hder (t : ℝ) : HasDerivAt g (second f (x + t • θ) θ w) t := by
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • θ) θ t := by
      simpa using ((hasDerivAt_id' t).smul_const θ).const_add x
    have h := ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline).clm_apply
      (hasDerivAt_const t w)
    simpa only [g, second, Function.comp_apply, map_zero, add_zero] using h
  have hz (l : Filter ℝ) (hl : Tendsto abs l atTop) : Tendsto g l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop (R + ‖x‖))] with t ht
    have hx : x + t • θ ∉ tsupport f := fun h ↦
      ht.not_ge (line_bounded hθ x t (mem_closedBall_zero_iff.mp (hs h)))
    simp only [g, fderiv_of_notMem_tsupport ℝ hx, zero_apply]
  exact (integral_of_hasDerivAt_of_tendsto hder (integrable_line_second hf hs hθ x θ w)
    (hz _ tendsto_abs_atBot_atTop) (hz _ tendsto_abs_atTop_atTop)).trans (sub_zero _)

/-- Integrating the quadratic Hessian of a smooth real function supported in a closed ball
along a unit-speed line only sees the components of the base point and test vector
orthogonal to the line. -/
public lemma integral_second_transverse (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ closedBall 0 R) (hθ : ‖θ‖ = 1) (x v : E) :
    (∫ t : ℝ, second f (x + t • θ) v v) =
      ∫ t : ℝ, second f (transverse θ x + t • θ) (transverse θ v) (transverse θ v) := by
  have h (w : E) : (∫ t : ℝ, second f (x + t • θ) (transverse θ v) w) =
      ∫ t : ℝ, second f (x + t • θ) v w := by
    have he (z : E) : second f z (transverse θ v) w =
        second f z v w - ⟪θ, v⟫ * second f z θ w := by
      simp only [second, transverse, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    simp_rw [he]
    rw [integral_sub (integrable_line_second hf hs hθ x v w)
      ((integrable_line_second hf hs hθ x θ w).const_mul _), integral_const_mul,
      integral_second_parallel hf hs hθ x w, mul_zero, sub_zero]
  have he (z : E) : second f z (transverse θ v) v = second f z v (transverse θ v) :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [← h v]
  simp_rw [he]
  rw [← h (transverse θ v)]
  let g := fun t : ℝ ↦ second f (x + t • θ) (transverse θ v) (transverse θ v)
  have hshift (t : ℝ) : transverse θ x + t • θ = x + (t - ⟪θ, x⟫) • θ := by
    rw [transverse, sub_smul]
    abel
  simp_rw [hshift]
  exact (integral_sub_right_eq_self g ⟪θ, x⟫).symm

end FractalUncertainty
