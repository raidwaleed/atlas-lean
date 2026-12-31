/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Smooth cutoffs of an arbitrary set at a prescribed scale

The constants in the derivative bounds are the integrals of the norms of the derivatives
of one fixed normalized bump. Neither the number of components nor the size of the set
enters the estimates.
-/

open MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Convolution

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma convolution_deriv_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → ℝ} (hg : LocallyIntegrable g volume) (hg' : ∀ y, ‖g y‖ ≤ 1)
    {k : E → F} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (g ⋆[lsmul ℝ ℝ] k) x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ n k y‖ := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, convolution_def, lsmul_apply]
    rw [← integral_sub_left_eq_self (fun y ↦ ‖k y‖) volume x]
    apply norm_integral_le_of_norm_le
      ((hk.continuous.integrable_of_hasCompactSupport hc).norm.comp_sub_left x)
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg' y)
  | succ n ih =>
    have h : fderiv ℝ (g ⋆[lsmul ℝ ℝ] k) = g ⋆[lsmul ℝ ℝ] (fderiv ℝ k) := by
      funext y
      exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hg (hk.of_le (by simp)) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h]
    simpa only [norm_iteratedFDeriv_fderiv] using
      ih (hk.fderiv_right (by simp)) (hc.fderiv ℝ)

private lemma kernel_on_constant {g k : E → ℝ} {r : ℝ} (x : E)
    (hk : Function.support k ⊆ ball 0 r) (hg : ∀ y ∈ ball x r, g y = g x) :
    (g ⋆[lsmul ℝ ℝ] k) x = g x * ∫ y, k y := by
  rw [convolution_def, ← integral_sub_left_eq_self k volume x, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y ↦ ?_
  simp only [lsmul_apply, smul_eq_mul]
  by_cases hy : k (x - y) = 0
  · simp [hy]
  have hd : x - y ∈ ball 0 r := hk hy
  rw [hg y (by simpa only [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm x y] using hd)]

private lemma dilate_integral_deriv {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ y : E, ‖iteratedFDeriv ℝ n (fun z ↦ k (s⁻¹ • z)) y‖) =
      s⁻¹ ^ n * (s ^ Module.finrank ℝ E * ∫ y, ‖iteratedFDeriv ℝ n k y‖) := by
  rw [iteratedFDeriv_comp_const_smul _ (hk.of_le (by simp))]
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) n)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y ↦ ‖iteratedFDeriv ℝ n k y‖) hs.le, smul_eq_mul]

/-- On a finite-dimensional real inner product space, for each set `S` and radius `s > 0`
there is a smooth function into `[0,1]` equal to one on `S` and zero outside its open
`s`-neighborhood. For every order `n`, the derivative norm is bounded by `C n / s ^ n`,
with the same constants for all sets and all radii. -/
public theorem exists_smooth_neighborhood_cutoff (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (S : Set E) (s : ℝ), 0 < s →
      ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ S, f x = 1) ∧ Function.support f ⊆ thickening s S ∧
        ∀ (n : ℕ) (x : E), ‖iteratedFDeriv ℝ n f x‖ ≤ C n / s ^ n := by
  let b : ContDiffBump (0 : E) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let k := b.normed volume
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  refine ⟨fun n ↦ ∫ y, ‖iteratedFDeriv ℝ n k y‖, fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _, ?_⟩
  intro S s hs
  let g := (thickening (s/2) S).indicator (fun _ ↦ (1 : ℝ))
  let w := fun y : E ↦ k (s⁻¹ • y)
  let d := Module.finrank ℝ E
  have hsd : 0 < s ^ d := by positivity
  have hg : LocallyIntegrable g volume :=
    (locallyIntegrable_const _).indicator isOpen_thickening.measurableSet
  have hg' (x : E) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ thickening (s/2) S <;> simp [g, hx]
  have hw : ContDiff ℝ ∞ w := hk.comp (contDiff_const.smul contDiff_id)
  have hwc : HasCompactSupport w := b.hasCompactSupport_normed.comp_smul (inv_ne_zero hs.ne')
  have hw0 (x : E) : 0 ≤ w x := b.nonneg_normed _
  have hw1 : (∫ x, w x) = s ^ d := by
    rw [show (∫ x, w x) = _ from Measure.integral_comp_inv_smul_of_nonneg volume k hs.le,
      show (∫ x, k x) = 1 from b.integral_normed, smul_eq_mul, mul_one]
  have hws : Function.support w ⊆ ball 0 (s/2) := by
    intro x hx
    have hx' : s⁻¹ • x ∈ Function.support (b.normed volume) := hx
    rw [b.support_normed_eq, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_eq_div] at hx'
    rw [mem_ball, dist_zero_right]
    change ‖x‖ / s < 1 / 4 at hx'
    linarith [(div_lt_iff₀ hs).mp hx']
  let F := g ⋆[lsmul ℝ ℝ] w
  have hF : ContDiff ℝ ∞ F := hwc.contDiff_convolution_right _ hg hw
  have hloc (x : E) (hx : ∀ y ∈ ball x (s/2), g y = g x) :
      (s ^ d)⁻¹ • F x = g x := by
    unfold F
    rw [kernel_on_constant x hws hx, hw1, smul_eq_mul]
    field_simp
  refine ⟨fun x ↦ (s ^ d)⁻¹ • F x, (contDiff_const (c := (s ^ d)⁻¹)).smul hF,
    ?_, ?_, ?_, ?_⟩
  · intro x
    have hb := convolution_deriv_bound hg hg' hw hwc x 0
    simp only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hw0 _), hw1] at hb
    have hpos : 0 ≤ F x := by
      apply integral_nonneg
      intro y
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hw0 _)
    change (s ^ d)⁻¹ * F x ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg (inv_nonneg.mpr hsd.le) hpos, (inv_mul_le_iff₀ hsd).mpr
      (by rw [mul_one]; exact le_trans (le_abs_self _) hb)⟩
  · intro x hx
    have h1 (y : E) (hy : y ∈ ball x (s/2)) : g y = 1 :=
      indicator_of_mem (mem_thickening_iff.mpr ⟨x, hx, hy⟩) _
    have h := h1 x (mem_ball_self (half_pos hs))
    exact (hloc x (fun y hy ↦ (h1 y hy).trans h.symm)).trans h
  · intro x hx
    by_contra hout
    have h0 (y : E) (hy : y ∈ ball x (s/2)) : g y = 0 := by
      apply indicator_of_notMem
      intro h
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp h
      apply hout
      refine mem_thickening_iff.mpr ⟨z, hz, ?_⟩
      linarith [dist_triangle x y z, dist_comm x y, mem_ball.mp hy]
    have h := h0 x (mem_ball_self (half_pos hs))
    exact hx ((hloc x (fun y hy ↦ (h0 y hy).trans h.symm)).trans h)
  · intro n x
    rw [iteratedFDeriv_const_smul_apply' (hF.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hsd.le)]
    refine (mul_le_mul_of_nonneg_left (convolution_deriv_bound hg hg' hw hwc x n)
      (inv_nonneg.mpr hsd.le)).trans_eq ?_
    unfold w
    rw [dilate_integral_deriv hk hs, inv_pow]
    unfold d
    field_simp

end FractalUncertainty
