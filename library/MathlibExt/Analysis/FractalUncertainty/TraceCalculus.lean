/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.PoissonTrace
import MathlibExt.Analysis.InnerProductSpace.NormSqHessian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Calculus of the real trace on complex lines

The trace obeys a scalar chain rule. In particular, the trace of the height function
cancels the possible negative part in the trace of the Poisson extension.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace FractalUncertainty

section Second

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : F} {f g : F → ℝ}

private lemma second_as_iterated (f : F → ℝ) (x v : F) :
    second f x v v = iteratedFDeriv ℝ 2 f x (fun _ ↦ v) := by
  rw [iteratedFDeriv_two_apply]; rfl

private lemma second_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : F) :
    second (fun y ↦ f y + g y) x v v = second f x v v + second g x v v := by
  simp only [second_as_iterated]
  change iteratedFDeriv ℝ 2 (f + g) x _ = _
  rw [iteratedFDeriv_add_apply (i := 2) hf hg, add_apply]

private lemma second_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : F) :
    second (fun y ↦ f y - g y) x v v = second f x v v - second g x v v := by
  simp only [second_as_iterated]
  change iteratedFDeriv ℝ 2 (f - g) x _ = _
  rw [iteratedFDeriv_sub_apply (i := 2) hf hg, sub_apply]

private lemma second_mul (hf : ContDiffAt ℝ 2 f x) (c : ℝ) (v : F) :
    second (fun y ↦ c * f y) x v v = c * second f x v v := by
  simp only [second_as_iterated]
  change iteratedFDeriv ℝ 2 (c • f) x _ = _
  rw [iteratedFDeriv_const_smul_apply (i := 2) hf, smul_apply, smul_eq_mul]

/-- For `C²` inner and outer functions at the relevant points, the second derivative
of their scalar composite uses a local derivative `g'` of the outer function and the
derivative `b` of `g'` at the image point. -/
public lemma second_comp (hf : ContDiffAt ℝ 2 f x) {g g' : ℝ → ℝ} {b : ℝ}
    (hg : ContDiffAt ℝ 2 g (f x)) (hg' : ∀ᶠ t in 𝓝 (f x), HasDerivAt g (g' t) t)
    (hb : HasDerivAt g' b (f x)) (v : F) :
    second (g ∘ f) x v v = g' (f x) * second f x v v + b * (fderiv ℝ f x v) ^ 2 := by
  have hdf := hf.differentiableAt (by norm_num)
  have he : (fun y ↦ fderiv ℝ (g ∘ f) y v) =ᶠ[𝓝 x]
      fun y ↦ g' (f y) * fderiv ℝ f y v := by
    filter_upwards [hf.eventually (by norm_num), hf.continuousAt.eventually hg'] with y hy ht
    rw [(ht.comp_hasFDerivAt y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv,
      smul_apply, smul_eq_mul]
  have hgrad : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h := (hb.comp_hasFDerivAt x hdf.hasFDerivAt).mul hgrad.hasFDerivAt
  rw [second_eq (hg.comp x hf), he.fderiv_eq, second_eq hf]
  have hd : fderiv ℝ (fun y ↦ g' (f y) * fderiv ℝ f y v) x = _ := h.fderiv
  rw [hd, add_apply, smul_apply, smul_apply, smul_apply]
  simp only [Function.comp_apply, smul_eq_mul]
  ring

end Second

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : E × E} {f g : E × E → ℝ}

/-- The complex line trace of a sum is the sum of the traces at a point of `C²`
regularity for both summands. -/
public lemma tracePair_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v : E × E) :
    tracePair (fun y ↦ f y + g y) z v = tracePair f z v + tracePair g z v := by
  simp only [tracePair, second_add hf hg]
  ring

/-- The complex line trace of a difference at a point of `C²` regularity. -/
public lemma tracePair_sub (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v : E × E) :
    tracePair (fun y ↦ f y - g y) z v = tracePair f z v - tracePair g z v := by
  simp only [tracePair, second_sub hf hg]
  ring

/-- At a point of `C²` regularity, a real constant factor scales the trace by that factor. -/
public lemma tracePair_mul (hf : ContDiffAt ℝ 2 f z) (c : ℝ) (v : E × E) :
    tracePair (fun y ↦ c * f y) z v = c * tracePair f z v := by
  simp only [tracePair, second_mul hf, mul_add]

/-- A constant has vanishing trace along every complex line. -/
public lemma tracePair_const (z v : E × E) (c : ℝ) : tracePair (fun _ ↦ c) z v = 0 := by
  simp [tracePair, second]

/-- For continuous linear `L` and `h` of class `C²` at `L x`, the second variation of
`h ∘ L` at `x` along `v` is that of `h` at `L x` along `L v`. -/
public lemma second_linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → ℝ} (L : F →L[ℝ] E) (x v : F) (hh : ContDiffAt ℝ 2 h (L x)) :
    second (h ∘ L) x v v = second h (L x) (L v) (L v) := by
  obtain ⟨s, hs, hd⟩ := hh.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  have hp := hu.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hd.mono hus) hu.uniqueDiffOn hp.uniqueDiffOn
    hxu (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen _ hp (show x ∈ L ⁻¹' U from hxu),
    iteratedFDerivWithin_of_isOpen _ hu hxu] at he
  rw [second_as_iterated, second_as_iterated, he]
  rfl

private lemma second_norm {y : E} (hy : y ≠ 0) (a : E) :
    second norm y a a = ‖transverse (‖y‖⁻¹ • y) a‖ ^ 2 / ‖y‖ := by
  let g := fun w : E ↦ ‖w‖ ^ 2
  let r := fun t : ℝ ↦ 1 / (2 * Real.sqrt t)
  have hp := norm_pos_iff.mpr hy
  have hg : ContDiffAt ℝ 2 g y := contDiffAt_id.norm_sq ℝ
  have hn : g y ≠ 0 := pow_ne_zero _ hp.ne'
  have hq : ContDiffAt ℝ 2 Real.sqrt (g y) := contDiffAt_id.sqrt hn
  have hd : ∀ᶠ t in 𝓝 (g y), HasDerivAt Real.sqrt (r t) t :=
    (eventually_ne_nhds hn).mono fun _ ht ↦ Real.hasDerivAt_sqrt ht
  have he : Real.sqrt (g y) = ‖y‖ := Real.sqrt_sq (norm_nonneg _)
  have hd' := (hasDerivAt_const (g y) (1 : ℝ)).fun_div
    ((Real.hasDerivAt_sqrt hn).const_mul 2) (by rw [he]; positivity)
  have eq : norm = Real.sqrt ∘ g := funext fun w ↦ (Real.sqrt_sq (norm_nonneg w)).symm
  have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  rw [show second norm y a a = second (Real.sqrt ∘ g) y a a from congrArg
    (fun u ↦ second u y a a) eq, second_comp hg hq hd hd' a, transverse_norm_sq hunit]
  unfold g r second
  rw [fderiv_fderiv_norm_sq_apply, real_inner_self_eq_norm_sq, fderiv_norm_sq_apply]
  simp only [two_smul, add_apply, innerSL_apply_apply, real_inner_smul_left,
    Real.sqrt_sq (norm_nonneg _)]
  field_simp
  ring

/-- The trace of the norm of the imaginary part away from zero is the sum of the
squared transverse components divided by the imaginary height. -/
public lemma tracePair_height (hz : z.2 ≠ 0) (v : E × E) :
    let θ := ‖z.2‖⁻¹ • z.2
    tracePair (fun w : E × E ↦ ‖w.2‖) z v =
      (‖transverse θ v.1‖ ^ 2 + ‖transverse θ v.2‖ ^ 2) / ‖z.2‖ := by
  let L := ContinuousLinearMap.snd ℝ E E
  have hh : ContDiffAt ℝ 2 norm (L z) := contDiffAt_id.norm ℝ hz
  change tracePair (norm ∘ L) z v = _
  rw [tracePair, second_linear L z v hh, second_linear L z (turn v) hh]
  change second norm z.2 v.2 v.2 + second norm z.2 v.1 v.1 = _
  rw [second_norm hz, second_norm hz, add_comm, ← add_div]

/-- The trace of the squared norm of the imaginary part is twice the sum of the squared
lengths of both real components of the direction. -/
public lemma tracePair_height_sq (z v : E × E) :
    tracePair (fun w : E × E ↦ ‖w.2‖ ^ 2) z v = 2 * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  let L := ContinuousLinearMap.snd ℝ E E
  let g := fun x : E ↦ ‖x‖ ^ 2
  have hh : ContDiffAt ℝ 2 g (L z) := contDiffAt_id.norm_sq ℝ
  change tracePair (g ∘ L) z v = _
  rw [tracePair, second_linear L z v hh, second_linear L z (turn v) hh]
  change second g z.2 v.2 v.2 + second g z.2 v.1 v.1 = _
  simp only [second, g, fderiv_fderiv_norm_sq_apply, real_inner_self_eq_norm_sq]
  ring

end FractalUncertainty
