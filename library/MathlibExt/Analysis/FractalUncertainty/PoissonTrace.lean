/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.RealWeight
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex lines in the Poisson extension

In real coordinates the two directions of a complex line are `(v,w)` and `(-w,v)`.
The sum of the two second derivatives cancels the denominator of the Poisson kernel.
-/

open MeasureTheory Set Filter Metric Topology
open scoped RealInnerProductSpace ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E]

/-- Rotation by a quarter turn on pairs of real vectors. -/
@[expose] public def turn (v : E × E) : E × E := (-v.2, v.1)

section Calculus

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two successive derivatives at a point only depend on the function near the point. -/
public lemma second_congr {f g : F → ℝ} {x : F} (h : f =ᶠ[𝓝 x] g) (v w : F) :
    second f x v w = second g x v w := by
  unfold second
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

private lemma eval_integral {G : F → ℝ → ℝ} (hg : ContDiff ℝ ∞ G.uncurry)
    {K : Set ℝ} (hK : IsCompact K) (x v : F) :
    fderiv ℝ (fun z ↦ ∫ t in K, G z t) x v = ∫ t in K, fderiv ℝ (fun z ↦ G z t) x v := by
  have h1 : ContDiffOn ℝ 1 G.uncurry (univ ×ˢ K) := (hg.of_le (by simp)).contDiffOn
  have hi : IntegrableOn (fun t ↦ fderiv ℝ (fun z ↦ G z t) x) K :=
    (ContinuousOn.uncurry_left (f := fun y t ↦ fderiv ℝ (fun z ↦ G z t) y) x (mem_univ _)
      (h1.fderiv_left (f := G) isOpen_univ (n := 0)).continuousOn).integrableOn_compact hK
  rw [(hasFDerivAt_integral_of_contDiffOn (μ := volume) (𝕜 := ℝ) (f := G)
    (univ_mem : univ ∈ 𝓝 x) hK hK.measure_ne_top Subset.rfl h1).fderiv,
    ContinuousLinearMap.integral_apply hi]

private lemma second_integral {G : F → ℝ → ℝ} (hg : ContDiff ℝ ∞ G.uncurry)
    {K : Set ℝ} (hK : IsCompact K) (x v : F) :
    second (fun z ↦ ∫ t in K, G z t) x v v = ∫ t in K, second (fun z ↦ G z t) x v v := by
  let G' := fun z t ↦ fderiv ℝ (fun w ↦ G w t) z v
  have hg' : ContDiff ℝ ∞ G'.uncurry := by
    have h : ContDiffOn ℝ (∞ + 1) G.uncurry (univ ×ˢ univ) := hg.contDiffOn
    have hc := (h.fderiv_left (f := G) isOpen_univ (n := ∞)).clm_apply (contDiffOn_const (c := v))
    rw [univ_prod_univ] at hc
    exact contDiffOn_univ.mp hc
  have hi : ContDiff ℝ ∞ (fun z ↦ ∫ t in K, G z t) :=
    hg.parametric_integral (f := G) hK Subset.rfl hK.measure_ne_top
  have ht (t : ℝ) : ContDiff ℝ ∞ (fun z ↦ G z t) := hg.comp (contDiff_id.prodMk contDiff_const)
  rw [second_eq (hi.contDiffAt.of_le (by simp))]
  simp_rw [eval_integral hg hK _ v]
  rw [eval_integral (G := G') hg' hK]
  refine setIntegral_congr_fun hK.measurableSet fun t _ ↦ ?_
  exact (second_eq ((ht t).contDiffAt.of_le (by simp)) v v).symm

end Calculus

variable [InnerProductSpace ℝ E] {f : E → ℝ}

/-- Four times the Levi form in a complex direction, written in pairs of real coordinates. -/
@[expose] public noncomputable def tracePair (g : E × E → ℝ) (z v : E × E) : ℝ :=
  second g z v v + second g z (turn v) (turn v)

private noncomputable def slice (f : E → ℝ) (z : E × E) (t : ℝ) : ℝ :=
  f (z.1 + t • z.2) * (1 + t ^ 2)⁻¹

private lemma smooth_slice (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slice f).uncurry := by
  change ContDiff ℝ ∞ (fun p : (E × E) × ℝ ↦ f (p.1.1 + p.2 • p.1.2) * (1 + p.2 ^ 2)⁻¹)
  exact (hf.comp (by fun_prop : ContDiff ℝ ∞
    (fun p : (E × E) × ℝ ↦ p.1.1 + p.2 • p.1.2))).mul
    ((contDiff_const.add (contDiff_snd.pow 2)).inv fun _ ↦ by positivity)

private lemma slice_window (hc : HasCompactSupport f) {z : E × E} (hz : z.2 ≠ 0) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ w : E × E in 𝓝 z, ∀ t ∉ K, w.1 + t • w.2 ∉ tsupport f := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let T := (R + (‖z.1‖ + 1)) / (‖z.2‖ / 2)
  have hp := norm_pos_iff.mpr hz
  refine ⟨Icc (-T) T, isCompact_Icc, ?_⟩
  filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖z.1‖ < ‖z.1‖ + 1 by linarith), continuousAt_const.eventually_lt
    continuous_snd.norm.continuousAt (half_lt_self hp)] with w hx hy
  intro t ht hmem
  apply ht
  apply abs_le.mp
  apply (le_div_iff₀ (half_pos hp)).mpr
  have hu := norm_sub_le (w.1 + t • w.2) w.1
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hu
  exact (mul_le_mul_of_nonneg_left hy.le (abs_nonneg t)).trans
    (hu.trans (add_le_add (mem_closedBall_zero_iff.mp (hR hmem)) hx.le))

/-- The Poisson extension of a compactly supported smooth function is smooth off the
real locus, that is, at each pair with nonzero second coordinate. -/
public lemma smooth_lineAverage (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {z : E × E} (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ (Function.uncurry (lineAverage f)) z := by
  obtain ⟨K, hK, h⟩ := slice_window hc hz
  have hi : ContDiff ℝ ∞ (fun w ↦ ∫ t in K, slice f w t) :=
    (smooth_slice hf).parametric_integral (f := slice f) hK Subset.rfl hK.measure_ne_top
  apply hi.contDiffAt.congr_of_eventuallyEq
  filter_upwards [h] with w hw
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun t ht ↦ by simp only [slice, image_eq_zero_of_notMem_tsupport (hw t ht), zero_mul]

private lemma second_slice (hf : ContDiff ℝ ∞ f) (z v : E × E) (t : ℝ) :
    second (fun w ↦ slice f w t) z v v =
      second f (z.1 + t • z.2) (v.1 + t • v.2) (v.1 + t • v.2) * (1 + t ^ 2)⁻¹ := by
  let L : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E
  have hc : ContDiff ℝ ∞ (fun w ↦ slice f w t) :=
    (hf.comp L.contDiff).mul contDiff_const
  have hd (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (y : E × E) :
      fderiv ℝ (fun w ↦ g (L w) * (1 + t ^ 2)⁻¹) y v =
        fderiv ℝ g (L y) (L v) * (1 + t ^ 2)⁻¹ := by
    have h := ((hg.differentiable (by simp) _).hasFDerivAt.comp y L.hasFDerivAt).mul_const
      ((1 + t ^ 2)⁻¹)
    simpa only [Function.comp_def, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      mul_comm] using
      congrArg (fun A : E × E →L[ℝ] ℝ ↦ A v) h.fderiv
  rw [second_eq (hc.contDiffAt.of_le (by simp)), second_eq (hf.contDiffAt.of_le (by simp))]
  change fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ f (L w) * (1 + t ^ 2)⁻¹) y v) z v = _
  simp_rw [hd f hf]
  have hd' : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f y (L v)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact hd _ hd' z

private lemma trace_slice (hf : ContDiff ℝ ∞ f) (z v : E × E) (t : ℝ) :
    tracePair (fun w ↦ slice f w t) z v =
      second f (z.1 + t • z.2) v.1 v.1 + second f (z.1 + t • z.2) v.2 v.2 := by
  rw [tracePair, second_slice hf, second_slice hf, ← add_mul, ← div_eq_mul_inv,
    div_eq_iff (by positivity : 1 + t ^ 2 ≠ 0)]
  simp only [turn, second, map_add, map_smul, map_neg, add_apply, smul_apply,
    neg_apply, smul_eq_mul]
  ring

private lemma second_slice_continuous (hf : ContDiff ℝ ∞ f) (z v : E × E) :
    Continuous (fun t ↦ second (fun w ↦ slice f w t) z v v) := by
  simp_rw [second_slice hf]
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hh := hd.continuous_fderiv (by simp)
  unfold second
  exact (((hh.comp (by fun_prop : Continuous fun t : ℝ ↦ z.1 + t • z.2)).clm_apply
    (by fun_prop : Continuous fun t : ℝ ↦ v.1 + t • v.2)).clm_apply
      (by fun_prop : Continuous fun t : ℝ ↦ v.1 + t • v.2)).mul
        ((continuous_const.add (continuous_id.pow 2)).inv₀
          (fun t : ℝ ↦ by change 1 + t ^ 2 ≠ (0 : ℝ); positivity))

/-- For a smooth compactly supported real function, the trace of the Hessian of its
Poisson extension along a complex line is the sum of the two real directional Hessian
integrals. The imaginary coordinate of the evaluation point must be nonzero. -/
public theorem tracePair_lineAverage (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {z : E × E} (hz : z.2 ≠ 0) (v : E × E) :
    tracePair (Function.uncurry (lineAverage f)) z v =
      ∫ t : ℝ, second f (z.1 + t • z.2) v.1 v.1 + second f (z.1 + t • z.2) v.2 v.2 := by
  obtain ⟨K, hK, h⟩ := slice_window hc hz
  have he : Function.uncurry (lineAverage f) =ᶠ[𝓝 z] fun w ↦ ∫ t in K, slice f w t := by
    filter_upwards [h] with w hw
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun t ht ↦ by simp only [slice, image_eq_zero_of_notMem_tsupport (hw t ht), zero_mul]
  rw [tracePair, second_congr he, second_congr he, second_integral (smooth_slice hf) hK,
    second_integral (smooth_slice hf) hK]
  have hi (a : E × E) : IntegrableOn (fun t ↦ second (fun w ↦ slice f w t) z a a) K :=
    (second_slice_continuous hf z a).continuousOn.integrableOn_compact hK
  rw [← integral_add (hi v) (hi (turn v))]
  refine (setIntegral_congr_fun hK.measurableSet (fun t _ ↦ trace_slice hf z v t)).trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hn := h.self_of_nhds t ht
  have hn' : z.1 + t • z.2 ∉ tsupport (fderiv ℝ f) := fun h ↦ hn (tsupport_fderiv_subset ℝ h)
  simp only [second, fderiv_of_notMem_tsupport ℝ hn', zero_apply, add_zero]

private lemma line_rescale (f : E → ℝ) (x y v : E)
    (hy : y ≠ 0) :
    (∫ t : ℝ, second f (x + t • y) v v) =
      ‖y‖⁻¹ * ∫ t : ℝ, second f (x + t • (‖y‖⁻¹ • y)) v v := by
  let g := fun t : ℝ ↦ second f (x + t • (‖y‖⁻¹ • y)) v v
  have he (t : ℝ) : second f (x + t • y) v v = g (t * ‖y‖) := by
    simp only [g, mul_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
  simp_rw [he]
  rw [Measure.integral_comp_mul_right, abs_of_nonneg (by positivity : 0 ≤ ‖y‖⁻¹), smul_eq_mul]

/-- At nonzero imaginary height, the negative part of the Poisson trace of a real weight
is controlled by the two transverse components and the inverse height. -/
public theorem RealWeight.trace_lower {C : ℝ} (h : RealWeight C f) {z : E × E} (hz : z.2 ≠ 0)
    (v : E × E) :
    let θ := ‖z.2‖⁻¹ • z.2;
    -C * (‖transverse θ v.1‖ ^ 2 + ‖transverse θ v.2‖ ^ 2) / ‖z.2‖ ≤
      tracePair (Function.uncurry (lineAverage f)) z v := by
  let θ := ‖z.2‖⁻¹ • z.2
  have hy := norm_pos_iff.mpr hz
  have hθ : ‖θ‖ = 1 := by
    unfold θ
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hy.ne']
  obtain ⟨R, hR⟩ := h.compact.isCompact.isBounded.subset_closedBall 0
  have hi (a : E) : Integrable (fun t : ℝ ↦ second f (z.1 + t • z.2) a a) := by
    have hh := (integrable_line_second h.smooth hR hθ z.1 a a).comp_mul_right' hy.ne'
    simpa only [θ, mul_smul, smul_inv_smul₀ hy.ne'] using hh
  dsimp only
  rw [tracePair_lineAverage h.smooth h.compact hz, integral_add (hi v.1) (hi v.2),
    line_rescale f _ _ _ hz, line_rescale f _ z.2 _ hz]
  rw [← mul_add, div_eq_inv_mul, mul_add (-C)]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.line θ hθ z.1 v.1) (h.line θ hθ z.1 v.2))
    (by positivity)

end FractalUncertainty
