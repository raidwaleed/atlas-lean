/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SmoothJoin
import MathlibExt.Analysis.InnerProductSpace.NormSqHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth extension of real weights with nonnegative Levi form

The Poisson extension plus a multiple of the imaginary height has nonnegative complex
line traces off the real locus. In a strip around the real locus, join it to a smooth
quadratic barrier. The resulting bounds do not involve the support radius.
-/

open Filter Topology
open scoped Real RealInnerProductSpace ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {C : ℝ}

private lemma trace_congr {u v : E × E → ℝ} {z : E × E} (h : u =ᶠ[𝓝 z] v) (w : E × E) :
    tracePair u z w = tracePair v z w := by
  rw [tracePair, second_congr h, second_congr h, tracePair]

private lemma trace_fst_bound (h : RealWeight C f) (z v : E × E) :
    -C * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ≤ tracePair (fun p : E × E ↦ f p.1) z v := by
  let L := ContinuousLinearMap.fst ℝ E E
  have ht (u : E × E) : -C * ‖u.1‖ ^ 2 ≤ second (f ∘ L) z u u := by
    rw [second_linear L z u (h.smooth.contDiffAt.of_le (by simp))]
    let A := fderiv ℝ (fderiv ℝ f) z.1
    have hb : |A u.1 u.1| ≤ C * ‖u.1‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact ((A u.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.hess _) (norm_nonneg _)))
        (norm_nonneg _))
    rw [neg_mul]
    exact (abs_le.mp hb).1
  rw [mul_add]
  have hturn := ht (turn v)
  rw [show (turn v).1 = -v.2 from rfl, norm_neg] at hturn
  exact add_le_add (ht v) hturn

private lemma trace_outer (h : RealWeight C f) {A : ℝ} (hA : C ≤ A)
    {z : E × E} (hz : z.2 ≠ 0) (v : E × E) :
    0 ≤ tracePair (fun w : E × E ↦ lineAverage f w.1 w.2 + A * ‖w.2‖ + 1) z v := by
  have hp : ContDiffAt ℝ 2 (fun w : E × E ↦ lineAverage f w.1 w.2) z :=
    (smooth_lineAverage h.smooth h.compact hz).of_le (by simp)
  have hn : ContDiffAt ℝ 2 (fun w : E × E ↦ ‖w.2‖) z := contDiffAt_snd.norm ℝ hz
  have ha : ContDiffAt ℝ 2 (fun w : E × E ↦ A * ‖w.2‖) z := contDiffAt_const.mul hn
  rw [tracePair_add (hp.add ha) contDiffAt_const, tracePair_const, add_zero,
    tracePair_add hp ha, tracePair_mul hn, tracePair_height hz]
  let s := ‖transverse (‖z.2‖⁻¹ • z.2) v.1‖ ^ 2 + ‖transverse (‖z.2‖⁻¹ • z.2) v.2‖ ^ 2
  have hs : 0 ≤ s / ‖z.2‖ := by unfold s; positivity
  have hl := h.trace_lower hz v
  change -C * s / ‖z.2‖ ≤ _ at hl
  rw [mul_div_assoc] at hl
  change 0 ≤ tracePair (Function.uncurry (lineAverage f)) z v + A * (s / ‖z.2‖)
  linarith [mul_le_mul_of_nonneg_right hA hs]

private lemma trace_inner (h : RealWeight C f) (hC : 0 < C) (z v : E × E) :
    0 ≤ tracePair (fun w : E × E ↦ π * f w.1 + 2 + π * C * ‖w.2‖ ^ 2) z v := by
  have hf : ContDiffAt ℝ 2 (fun w : E × E ↦ f w.1) z :=
    (h.smooth.comp contDiff_fst).contDiffAt.of_le (by simp)
  have ha : ContDiffAt ℝ 2 (fun w : E × E ↦ π * f w.1) z := contDiffAt_const.mul hf
  have hn : ContDiffAt ℝ 2 (fun w : E × E ↦ ‖w.2‖ ^ 2) z := contDiffAt_snd.norm_sq ℝ
  have hb : ContDiffAt ℝ 2 (fun w : E × E ↦ π * C * ‖w.2‖ ^ 2) z := contDiffAt_const.mul hn
  rw [tracePair_add (ha.add contDiffAt_const) hb, tracePair_add ha contDiffAt_const,
    tracePair_const, tracePair_mul hf, tracePair_mul hn, tracePair_height_sq]
  have ht := mul_le_mul_of_nonneg_left (trace_fst_bound h z v) Real.pi_pos.le
  linarith [show 0 ≤ π * C * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) by positivity]

/-- A real weight with positive constant `C` has a smooth extension to pairs of real
vectors with nonnegative trace on every complex line. At `(x,y)` its value lies between
`π * f x` and `π * f x + 2 + (2*C + π*C + 5) * ‖y‖`. -/
public theorem RealWeight.exists_extension (h : RealWeight C f) (hC : 0 < C) :
    ∃ Ψ : E × E → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ z v, 0 ≤ tracePair Ψ z v) ∧
      ∀ z : E × E, π * f z.1 ≤ Ψ z ∧ Ψ z ≤ π * f z.1 + 2 + (2*C + π*C + 5) * ‖z.2‖ := by
  let A := C + π * C + 5
  let U := fun z : E × E ↦ lineAverage f z.1 z.2 + A * ‖z.2‖ + 1
  let V := fun z : E × E ↦ π * f z.1 + 2 + π * C * ‖z.2‖ ^ 2
  let W := fun z : E × E ↦ smoothJoin (V z) (U z)
  let c := smoothJoin 0 1 - 1
  let Ψ := fun z : E × E ↦ if ‖z.2‖ ≤ 1 then W z else U z + c
  have hA : C ≤ A := by unfold A; linarith [mul_pos Real.pi_pos hC]
  have hU (z : E × E) (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ U z :=
    ((smooth_lineAverage h.smooth h.compact hz).add
      (contDiffAt_const.mul (contDiffAt_snd.norm ℝ hz))).add contDiffAt_const
  have hV : ContDiff ℝ ∞ V :=
    ((contDiff_const.mul (h.smooth.comp contDiff_fst)).add contDiff_const).add
      (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
  have hglue (z : E × E) (hz : ‖z.2‖ = 1) : V z + 1 < U z := by
    have he := (abs_le.mp (h.average z.1 z.2)).1
    unfold V U A
    rw [hz] at he ⊢
    linarith
  have hnear (z : E × E) (hz : z.2 = 0) : Ψ =ᶠ[𝓝 z] V := by
    have he : Continuous (fun w : E × E ↦ (C + A) * ‖w.2‖) := by fun_prop
    have hsmall : ∀ᶠ w : E × E in 𝓝 z, (C + A) * ‖w.2‖ < 1 :=
      he.continuousAt.eventually_lt continuousAt_const (by simp [hz])
    filter_upwards [hsmall, (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (show ‖z.2‖ < 1 by simp [hz]))] with w hw hw'
    rw [show Ψ w = W w from ite_eq_left hw'.le]
    apply smoothJoin_left
    unfold U V
    linarith [(abs_le.mp (h.average w.1 w.2)).2,
      show 0 ≤ π * C * ‖w.2‖ ^ 2 by positivity]
  have hfar (z : E × E) (hz : 1 ≤ ‖z.2‖) : Ψ =ᶠ[𝓝 z] fun w ↦ U w + c := by
    rcases hz.eq_or_lt with he | ht
    · have hne : z.2 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hc := (hV.continuous.continuousAt.add (continuousAt_const (y := 1))).eventually_lt
        (hU z hne).continuousAt (hglue z he.symm)
      filter_upwards [hc] with w hw
      unfold Ψ W
      split
      · exact smoothJoin_right hw.le
      · rfl
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.norm.continuousAt ht] with w hw
    exact ite_eq_right (not_le.mpr hw)
  have hmid (z : E × E) (hz : ‖z.2‖ < 1) : Ψ =ᶠ[𝓝 z] W := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hz] with w hw
    exact ite_eq_left hw.le
  refine ⟨Ψ, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z.2 = 0
    · exact hV.contDiffAt.congr_of_eventuallyEq (hnear z hz)
    rcases lt_or_ge ‖z.2‖ 1 with ht | ht
    · exact (smoothJoin_contDiffAt hV.contDiffAt (hU z hz)).congr_of_eventuallyEq (hmid z ht)
    exact ((hU z hz).add contDiffAt_const).congr_of_eventuallyEq (hfar z ht)
  · intro z v
    by_cases hz : z.2 = 0
    · rw [trace_congr (hnear z hz)]
      exact trace_inner h hC z v
    have hu : ContDiffAt ℝ 2 U z := (hU z hz).of_le (by simp)
    rcases lt_or_ge ‖z.2‖ 1 with ht | ht
    · rw [trace_congr (hmid z ht)]
      exact smoothJoin_trace (hV.contDiffAt.of_le (by simp)) hu v (trace_inner h hC z v)
        (trace_outer h hA hz v)
    rw [trace_congr (hfar z ht), tracePair_add hu contDiffAt_const, tracePair_const, add_zero]
    exact trace_outer h hA hz v
  · intro z
    have hp : 0 ≤ π * C := by positivity
    have ha := abs_le.mp (h.average z.1 z.2)
    have hm : π * f z.1 + 1 ≤ U z := by
      unfold U
      linarith [ha.1, mul_le_mul_of_nonneg_right hA (norm_nonneg z.2)]
    have hc : U z ≤ π * f z.1 + 2 + (2*C + π*C + 5) * ‖z.2‖ := by
      unfold U A
      linarith [ha.2]
    unfold Ψ
    split
    next hz =>
      have hv := smoothJoin_bounds (V z) (U z)
      refine ⟨le_trans ?_ hv.1, hv.2.trans (max_le ?_ hc)⟩
      · unfold V
        linarith [mul_nonneg hp (sq_nonneg ‖z.2‖)]
      · unfold V
        have hl : ‖z.2‖ ^ 2 ≤ ‖z.2‖ := by
          rw [sq]
          exact mul_le_of_le_one_right (norm_nonneg z.2) hz
        linarith [mul_le_mul_of_nonneg_left hl hp, mul_nonneg hC.le (norm_nonneg z.2),
          norm_nonneg z.2]
    have ha' := smoothJoin_bounds 0 1
    rw [max_eq_right zero_le_one] at ha'
    unfold c
    exact ⟨by linarith [ha'.1], by linarith [ha'.2]⟩

end FractalUncertainty
