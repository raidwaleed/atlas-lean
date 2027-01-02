/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSliceDescent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# A transverse chart near a free circle orbit

The squared distance for the sum of the two squared norms has a formula in terms of the modulus of a
single inner product. It is differentiable wherever that inner product is nonzero. Rotating the
second coordinate by the conjugate phase chooses the representative in the slice.
-/

@[expose] public noncomputable section

open Set Metric Module Filter
open scoped Topology ComplexConjugate ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

namespace OrbitSlice

variable (x : U × W)

/- The complex coordinate whose positive ray cuts out the slice. -/
def coord : U × W →L[ℝ] ℂ := ((innerSL ℂ x.2).restrictScalars ℝ).comp
  (ContinuousLinearMap.snd ℝ U W)

/- The imaginary part of `coord x`. For `x.2 ≠ 0` its kernel is the transverse hyperplane. -/
def equation : U × W →L[ℝ] ℝ := Complex.imCLM.comp (coord x)

/- Unit phase where the complex coordinate is nonzero. -/
def angle (y : U × W) := coord x y / (‖coord x y‖ : ℂ)

/- The point `y`, rotated by the conjugate of `angle x y`. Where `coord x y ≠ 0` it is the
representative in the slice of the orbit of `y`. -/
def rep (y : U × W) := phaseMul (conj (angle x y)) y

/- Squared orbit distance for the Euclidean sum of squares. -/
def radius (y : U × W) := ‖y.1 - x.1‖ ^ 2 + ‖y.2‖ ^ 2 + ‖x.2‖ ^ 2 - 2 * ‖coord x y‖

/- The square of the distance from `y` to the centre `x`, for the Euclidean sum of squares. -/
def square (y : U × W) := ‖y.1 - x.1‖ ^ 2 + ‖y.2 - x.2‖ ^ 2

private lemma coord_self : coord x x = ((‖x.2‖ ^ 2 : ℝ) : ℂ) := by
  change inner ℂ x.2 x.2 = _
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

/- The centre satisfies its own transverse equation. -/
lemma equation_self : equation x x = 0 := by
  change (coord x x).im = 0
  rw [coord_self, Complex.ofReal_im]

private lemma coord_phase (y : U × W) (z : ℂ) : coord x (phaseMul z y) = z * coord x y := by
  change inner ℂ x.2 (z • y.2) = _
  rw [inner_smul_right]; rfl

/- The squared orbit distance is invariant under the action of a unit complex scalar. -/
lemma radius_phase (y : U × W) (z : ℂ) (hz : ‖z‖ = 1) :
    radius x (phaseMul z y) = radius x y := by
  unfold radius
  rw [coord_phase, norm_mul, hz, one_mul]
  simp [phaseMul, norm_smul, hz]

/- Acting by a unit complex scalar multiplies the angular coordinate by that scalar. -/
lemma angle_phase (y : U × W) (z : ℂ) (hz : ‖z‖ = 1) :
    angle x (phaseMul z y) = z * angle x y := by
  unfold angle
  rw [coord_phase, norm_mul, hz, one_mul, mul_div_assoc]

/- The representative in the slice does not change under the circle action. -/
lemma rep_phase (y : U × W) (z : ℂ) (hz : ‖z‖ = 1) : rep x (phaseMul z y) = rep x y := by
  unfold rep
  rw [angle_phase _ _ _ hz, phaseMul_phaseMul, map_mul, mul_right_comm,
    conj_mul_self_of_norm hz, one_mul]

/- The squared orbit distance is continuous in the variable point, even where its angle is
undefined. -/
lemma continuous_radius : Continuous (radius x) := by unfold radius; fun_prop

omit [InnerProductSpace ℝ U] [InnerProductSpace ℂ W] in
/- The sum of the squared coordinate distances is continuous in the variable point. -/
lemma continuous_square : Continuous (square x) := by unfold square; fun_prop

/- The squared orbit distance from the centre to itself is zero. -/
lemma radius_self : radius x x = 0 := by
  unfold radius
  rw [coord_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sub_self, norm_zero]
  ring

omit [InnerProductSpace ℝ U] [InnerProductSpace ℂ W] in
/- The squared product distance is bounded by the sum of the squared coordinate distances. -/
lemma square_le (y : U × W) : dist y x ^ 2 ≤ square x y := by
  rw [dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, square]
  rcases le_total ‖y.1 - x.1‖ ‖y.2 - x.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

/- If the squared orbit distance is less than the squared norm of the complex component of the
centre, the complex slice coordinate is nonzero. -/
lemma coord_ne {y : U × W} (hy : radius x y < ‖x.2‖ ^ 2) : coord x y ≠ 0 := by
  intro he
  unfold radius at hy
  rw [he, norm_zero] at hy
  nlinarith [sq_nonneg ‖y.1 - x.1‖, sq_nonneg ‖y.2‖]

/- The angular coordinate has norm one wherever the defining complex coordinate is nonzero. -/
lemma angle_unit {y : U × W} (hy : coord x y ≠ 0) : ‖angle x y‖ = 1 := by simp [angle, hy]

/- At a nonzero complex slice coordinate the angular action recovers the point from its
representative. -/
lemma unrotate {y : U × W} (hy : coord x y ≠ 0) : phaseMul (angle x y) (rep x y) = y := by
  rw [rep, phaseMul_phaseMul, mul_conj_self_of_norm (angle_unit _ hy), phaseMul_one]

private lemma coord_rep {y : U × W} (hy : coord x y ≠ 0) :
    coord x (rep x y) = (‖coord x y‖ : ℂ) := by
  rw [rep, coord_phase, angle, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
    div_eq_iff (by simpa using hy : (‖coord x y‖ : ℂ) ≠ 0), mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

/- The representative satisfies the transverse equation at points with nonzero complex slice
coordinate. -/
lemma equation_rep {y : U × W} (hy : coord x y ≠ 0) : equation x (rep x y) = 0 := by
  change (coord x (rep x y)).im = 0
  rw [coord_rep _ hy, Complex.ofReal_im]

/- Where the complex slice coordinate is nonzero, the squared orbit distance is the sum of the
squared coordinate distances of the representative from the centre. -/
lemma square_rep {y : U × W} (hy : coord x y ≠ 0) : square x (rep x y) = radius x y := by
  have h : inner ℂ x.2 (rep x y).2 = (‖coord x y‖ : ℂ) := coord_rep x hy
  have hn : ‖(rep x y).2‖ = ‖y.2‖ := by simp [rep, phaseMul, norm_smul, angle_unit _ hy]
  unfold square radius
  rw [norm_sub_rev (rep x y).2, norm_sub_sq (𝕜 := ℂ) x.2 (rep x y).2, hn, h]
  change ‖y.1 - x.1‖ ^ 2 + (‖x.2‖ ^ 2 - 2 * (‖coord x y‖ : ℂ).re + ‖y.2‖ ^ 2) = _
  rw [Complex.ofReal_re]
  ring

/- The squared orbit distance, angle and representative are real differentiable wherever the
complex slice coordinate is nonzero. -/
lemma diff_near {y : U × W} (hy : coord x y ≠ 0) : DifferentiableAt ℝ (radius x) y ∧
    DifferentiableAt ℝ (angle x) y ∧ DifferentiableAt ℝ (rep x) y := by
  have h := (coord x).differentiableAt (x := y)
  have hd := h.norm ℂ hy
  have ha : DifferentiableAt ℝ (angle x) y := by
    unfold angle
    simp only [div_eq_mul_inv]
    exact h.mul ((Complex.ofRealCLM.differentiableAt.comp y hd).inv (by simpa using hy))
  refine ⟨?_, ha, ?_⟩
  · unfold radius
    have h₁ : DifferentiableAt ℝ (fun y : U × W => ‖y.1 - x.1‖ ^ 2) y :=
      (differentiableAt_fst.sub_const _).norm_sq ℝ
    have h₂ : DifferentiableAt ℝ (fun y : U × W => ‖y.2‖ ^ 2) y :=
      differentiableAt_snd.norm_sq ℂ
    exact ((h₁.add h₂).add_const _).sub (hd.const_mul _)
  · unfold rep phaseMul
    exact differentiableAt_fst.prodMk ((Complex.conjCLE.differentiableAt.comp y ha).smul
      differentiableAt_snd)

/- The squared orbit distance to a point fixed by the action is at least the squared norm of the
complex component of the centre. -/
lemma radius_fixed (y : U × W) (h : y.2 = 0) : ‖x.2‖ ^ 2 ≤ radius x y := by
  have hn : coord x y = 0 := by change inner ℂ x.2 y.2 = 0; rw [h]; simp
  unfold radius
  rw [hn, norm_zero]
  nlinarith [sq_nonneg ‖y.1 - x.1‖, sq_nonneg ‖y.2‖]

/- At a centre with nonzero complex component, the tangent line of the orbit meets the kernel of
the slice equation only at zero. -/
lemma kill_tangent (hx : x.2 ≠ 0) {v : U × W} (h : ∃ a : ℝ, v = a • ((0 : U), Complex.I • x.2))
    (hv : equation x v = 0) : v = 0 := by
  obtain ⟨r, rfl⟩ := h
  have he : equation x (0, Complex.I • x.2) = ‖x.2‖ ^ 2 := by
    change (coord x (phaseMul Complex.I x)).im = _
    rw [coord_phase, coord_self, Complex.I_mul_im, Complex.ofReal_re]
  rw [map_smul, he, smul_eq_mul] at hv
  rw [(mul_eq_zero.mp hv).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne', zero_smul]

end OrbitSlice

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
