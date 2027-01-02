/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.TraceCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joining two functions with nonnegative complex line traces

The primitive of a smooth monotone transition is a convex replacement of the positive
part. It vanishes on the negative axis and is affine with slope one beyond one.
-/

open Filter Topology Set Real
open scoped ContDiff

namespace FractalUncertainty

private noncomputable def ramp (x : ℝ) := ∫ t in (0 : ℝ)..x, Real.smoothTransition t

private lemma ramp_deriv (x : ℝ) : HasDerivAt ramp (smoothTransition x) x := by
  have hc := smoothTransition.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma ramp_smooth : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (ramp_deriv x).differentiableAt, ?_⟩
  rw [show deriv ramp = smoothTransition from funext fun x ↦ (ramp_deriv x).deriv]
  exact smoothTransition.contDiff

private lemma ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  have he : EqOn smoothTransition (fun _ ↦ 0) (uIcc (0 : ℝ) x) := by
    rw [uIcc_of_ge hx]
    exact fun _ ht ↦ smoothTransition.zero_of_nonpos ht.2
  rw [ramp, intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_zero]

private lemma ramp_affine {x : ℝ} (hx : 1 ≤ x) : ramp x = ramp 1 + (x - 1) := by
  have he : EqOn smoothTransition (fun _ ↦ 1) (uIcc (1 : ℝ) x) := by
    rw [uIcc_of_le hx]
    exact fun _ ht ↦ smoothTransition.one_of_one_le ht.1
  have hc := smoothTransition.continuous
  unfold ramp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 x), intervalIntegral.integral_congr he,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma ramp_bounds (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ max 0 x := by
  rcases le_total x 0 with hx | hx
  · rw [ramp_zero hx]; exact ⟨le_rfl, le_max_left _ _⟩
  refine ⟨intervalIntegral.integral_nonneg_of_forall hx smoothTransition.nonneg, ?_⟩
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (smoothTransition.continuous.intervalIntegrable _ _)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _) (fun t _ ↦ smoothTransition.le_one t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  exact h.trans (le_max_right _ _)

/-- A smooth approximation to `max x y`, equal to `x` for `y ≤ x`, with slope one in
the second argument for `x+1 ≤ y`. -/
public noncomputable def smoothJoin (x y : ℝ) := x + ramp (y - x)

/-- The join lies between its first argument and the maximum of its two arguments. -/
public lemma smoothJoin_bounds (x y : ℝ) : x ≤ smoothJoin x y ∧ smoothJoin x y ≤ max x y := by
  obtain ⟨h₁, h₂⟩ := ramp_bounds (y - x)
  rw [smoothJoin]
  refine ⟨le_add_of_nonneg_right h₁, (add_le_add_right h₂ x).trans_eq ?_⟩
  rw [← max_add_add_left, add_zero, add_sub_cancel]

/-- The join equals the first argument whenever that argument is the larger one. -/
public lemma smoothJoin_left {x y : ℝ} (h : y ≤ x) : smoothJoin x y = x := by
  rw [smoothJoin, ramp_zero (sub_nonpos.mpr h), add_zero]

/-- Past a gap of one, the join is the second argument plus a fixed constant. -/
public lemma smoothJoin_right {x y : ℝ} (h : x + 1 ≤ y) :
    smoothJoin x y = y + (smoothJoin 0 1 - 1) := by
  unfold smoothJoin
  rw [ramp_affine (show 1 ≤ y - x by linarith), sub_zero]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : E × E} {f g : E × E → ℝ}

/-- Composing two smooth functions with the join is smooth at their common point. -/
public lemma smoothJoin_contDiffAt (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun w ↦ smoothJoin (f w) (g w)) z :=
  hf.add (ramp_smooth.contDiffAt.comp z (hg.sub hf))

/-- If both functions are `C²` at `z` and have nonnegative trace in the given complex
line, their smooth join also has nonnegative trace in that line. -/
public lemma smoothJoin_trace (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (v : E × E) (hf' : 0 ≤ tracePair f z v) (hg' : 0 ≤ tracePair g z v) :
    0 ≤ tracePair (fun w ↦ smoothJoin (f w) (g w)) z v := by
  let k := fun w ↦ g w - f w
  have hk : ContDiffAt ℝ 2 k z := hg.sub hf
  have hr : ContDiffAt ℝ 2 ramp (k z) := ramp_smooth.contDiffAt.of_le (by simp)
  have hd : HasDerivAt smoothTransition (deriv smoothTransition (k z)) (k z) :=
    (smoothTransition.contDiff (n := 1)).differentiable_one _ |>.hasDerivAt
  have h (w : E × E) := second_comp hk hr (Eventually.of_forall ramp_deriv) hd w
  have he : tracePair (ramp ∘ k) z v = smoothTransition (k z) * (tracePair g z v - tracePair f z v)
      + deriv smoothTransition (k z) * ((fderiv ℝ k z v) ^ 2 + (fderiv ℝ k z (turn v)) ^ 2) := by
    rw [← tracePair_sub hg hf]
    change tracePair (ramp ∘ k) z v = smoothTransition (k z) * tracePair k z v + _
    simp only [tracePair, h]
    ring
  rw [show (fun w ↦ smoothJoin (f w) (g w)) = (fun w ↦ f w + (ramp ∘ k) w) by rfl,
    tracePair_add hf (hr.comp z hk), he]
  have h0 := mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one (k z))) hf'
  have h1 := mul_nonneg (smoothTransition.nonneg (k z)) hg'
  have h2 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := k z))
    (add_nonneg (sq_nonneg (fderiv ℝ k z v)) (sq_nonneg (fderiv ℝ k z (turn v))))
  linarith

end FractalUncertainty
