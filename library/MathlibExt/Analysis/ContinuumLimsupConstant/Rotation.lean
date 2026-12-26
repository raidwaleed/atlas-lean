/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# A rotating product in logarithmic coordinates

Integrate the product of two translates, one full parameter step apart. Differentiating in the
base point converts to a derivative along the integration interval. For an exponential pullback
a full turn gives the circular mean of a square.
-/

open Complex MeasureTheory Set Metric Filter Topology
open scoped Real
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

/-- The parameter `t` times the integral over `0 ≤ u ≤ 1` of the product of `g` at the two
points `w + u t i` and `w + (u-1) t i`. -/
@[expose] public def rotation (g : ℂ → ℂ) (w t : ℂ) :=
  t * ∫ u : ℝ in (0 : ℝ)..1, g (w + u * t * I) * g (w + (u - 1) * t * I)

variable {g : ℂ → ℂ}

private lemma parametric {f f' : ℂ → ℝ → ℂ}
    (hc : Continuous (Function.uncurry f)) (hc' : Continuous (Function.uncurry f'))
    (hd : ∀ z u, HasDerivAt (fun x => f x u) (f' z u) z) (w : ℂ) :
    HasDerivAt (fun x => ∫ u in (0 : ℝ)..1, f x u) (∫ u in (0 : ℝ)..1, f' w u) w := by
  have h (x : ℂ) : Continuous (f x) := hc.comp (continuous_const.prodMk continuous_id)
  have h' (x : ℂ) : Continuous (f' x) := hc'.comp (continuous_const.prodMk continuous_id)
  have hk := (isCompact_closedBall w 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := 1))
  obtain ⟨M, hM⟩ := hk.bddAbove_image hc'.norm.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f')
    (bound := fun _ => M) (closedBall_mem_nhds w zero_lt_one)
    (Eventually.of_forall fun x => (h x).aestronglyMeasurable) ((h w).intervalIntegrable _ _)
    (h' w).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun u hu x hx => hM ⟨(x, u), ⟨hx, uIoc_subset_uIcc hu⟩, rfl⟩
  · exact Eventually.of_forall fun u _ x _ => hd x u

private def pair (g : ℂ → ℂ) (w t : ℂ) (u : ℝ) :=
  g (w + u * t * I) * g (w + (u - 1) * t * I)

private def slope (g : ℂ → ℂ) (w t : ℂ) (u : ℝ) :=
  deriv g (w + u * t * I) * g (w + (u - 1) * t * I) +
    g (w + u * t * I) * deriv g (w + (u - 1) * t * I)

private lemma base_deriv (hg : Differentiable ℂ g) (w t : ℂ) :
    HasDerivAt (fun x => rotation g x t) (t * ∫ u in (0 : ℝ)..1, slope g w t u) w := by
  have hc := hg.continuous
  have hc' := hg.deriv.continuous
  refine (parametric (f := fun w => pair g w t) (f' := fun w => slope g w t) ?_ ?_ ?_ w).const_mul t
  · unfold Function.uncurry pair
    fun_prop
  · unfold Function.uncurry slope
    fun_prop
  · intro x u
    have h (c : ℂ) : HasDerivAt (fun y => g (y + c)) (deriv g (x + c)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hg (x + c)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const c)
    exact (h (u * t * I)).mul (h ((u - 1) * t * I))

private lemma sweep (hg : Differentiable ℂ g) (w t : ℂ) :
    t * I * (∫ u in (0 : ℝ)..1, slope g w t u) =
      g (w + t * I) * g w - g w * g (w - t * I) := by
  have hd (u : ℝ) : HasDerivAt (pair g w t) (t * I * slope g w t u) u := by
    have h₁ := (hg (w + u * t * I)).hasDerivAt.comp (u : ℂ)
      ((((hasDerivAt_id' (u : ℂ)).mul_const t).mul_const I).const_add w)
    have h₂ := (hg (w + (u - 1) * t * I)).hasDerivAt.comp (u : ℂ)
      (((((hasDerivAt_id' (u : ℂ)).sub_const 1).mul_const t).mul_const I).const_add w)
    convert (h₁.comp_ofReal.mul h₂.comp_ofReal) using 1
    · rfl
    · simp only [slope, Function.comp_apply]
      ring
  have h : Continuous (fun u => t * I * slope g w t u) := by
    have hc := hg.continuous
    have hc' := hg.deriv.continuous
    unfold slope
    fun_prop
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (h.intervalIntegrable _ _)]
  simp [pair, sub_eq_add_neg]

/-- For entire `g`, the rotating product is entire in its parameter at each base point. -/
public lemma rotation_entire (hg : Differentiable ℂ g) (w : ℂ) :
    Differentiable ℂ (rotation g w) := by
  let P := fun (t : ℂ) (u : ℝ) =>
    deriv g (w + u * t * I) * (u * I) * g (w + (u - 1) * t * I) +
      g (w + u * t * I) * (deriv g (w + (u - 1) * t * I) * ((u - 1) * I))
  have hc := hg.continuous
  have hc' := hg.deriv.continuous
  refine differentiable_id.mul (show Differentiable ℂ
    (fun t => ∫ u in (0 : ℝ)..1, pair g w t u) from fun t =>
      (parametric (f := pair g w) (f' := P) ?_ ?_ ?_ t).differentiableAt)
  · unfold Function.uncurry pair
    fun_prop
  · unfold Function.uncurry P
    fun_prop
  · intro t u
    have h (c : ℂ) : HasDerivAt (fun y => g (w + c * y * I))
        (deriv g (w + c * t * I) * (c * I)) t := by
      simpa only [Function.comp_def, mul_one] using (hg (w + c * t * I)).hasDerivAt.comp t
        ((((hasDerivAt_id' t).const_mul c).mul_const I).const_add w)
    exact (h u).mul (h (u - 1))

/-- For entire `g`, the rotating product is entire in its base point for each parameter. -/
public lemma rotation_base (hg : Differentiable ℂ g) (t : ℂ) :
    Differentiable ℂ (fun w => rotation g w t) := fun w => (base_deriv hg w t).differentiableAt

/-- For entire `g`, the base derivative equals `i g(w) (g(w - ti) - g(w + ti))`. -/
public theorem rotation_deriv (hg : Differentiable ℂ g) (w t : ℂ) :
    deriv (fun z => rotation g z t) w = I * g w * (g (w - t * I) - g (w + t * I)) := by
  rw [(base_deriv hg w t).deriv]
  linear_combination -I * sweep hg w t + t * (∫ u in (0 : ℝ)..1, slope g w t u) * I_sq

/-- For a `2πi`-periodic function, the rotating product has the same period in its base point. -/
public lemma rotation_periodic (hg : Function.Periodic g (2 * π * I)) (t : ℂ) :
    Function.Periodic (fun w => rotation g w t) (2 * π * I) := by
  intro w
  simp only [rotation, add_right_comm w (2 * π * I), hg _]

/-- For `g = F ∘ exp` with `F` entire, a full turn gives `2π F(0)²` at every base point. -/
public theorem rotation_turn {F : ℂ → ℂ} (hF : Differentiable ℂ F) (w : ℂ) :
    rotation (F ∘ exp) w (2 * π) = 2 * π * F 0 ^ 2 := by
  let G := fun z => F (exp w * z) ^ 2
  have hd : Differentiable ℂ G := by unfold G; fun_prop
  have hm : Real.circleAverage G 0 1 = G 0 := hd.differentiableOn.diffContOnCl.circleAverage
  have hh (u : ℝ) : pair (F ∘ exp) w (2 * π) u = G (circleMap 0 1 (u * (2 * π))) := by
    unfold pair G
    rw [show w + ((u : ℂ) - 1) * (2 * π) * I = w + u * (2 * π) * I - 2 * π * I by ring]
    simp only [Function.comp_apply, exp_sub, exp_two_pi_mul_I, div_one, exp_add, circleMap_zero,
      ofReal_one, one_mul, ofReal_mul, ofReal_ofNat, sq]
  change 2 * (π : ℂ) * (∫ u in (0 : ℝ)..1, pair (F ∘ exp) w (2 * π) u) = _
  simp_rw [hh]
  rw [intervalIntegral.integral_comp_mul_right (fun x => G (circleMap 0 1 x)) (by positivity),
    zero_mul, one_mul, ← Real.circleAverage_def, hm]
  simp [G]

/-- If the modulus of `g` is at most `M` on the segment parametrized by `w + u t i` for
`-1 ≤ u ≤ 1`, the modulus of the rotating product is at most `‖t‖ M²`. -/
public theorem rotation_bound {M : ℝ} {w t : ℂ}
    (h : ∀ u : ℝ, u ∈ Icc (-1 : ℝ) 1 → ‖g (w + u * t * I)‖ ≤ M) :
    ‖rotation g w t‖ ≤ ‖t‖ * M ^ 2 := by
  rw [rotation, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h' (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) : ‖pair g w t u‖ ≤ M ^ 2 := by
    rw [uIoc_of_le zero_le_one] at hu
    have ha := h u ⟨by linarith [hu.1], hu.2⟩
    have hb := h (u - 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [pair, norm_mul, sq]
    simpa only [ofReal_sub, ofReal_one] using
      mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  simpa only [pair, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const h'

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
