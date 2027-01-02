/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.RegularCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deforming the boundary curve through injections

In a Cayley coordinate on the source circle, dilate away from the point at infinity. On
the target plane, invert at the marked point, rescale, and invert back with a vertical
shift. The shift prevents poles because the marked point is on a horizontal support line.
Writing the result with a continuous inverse secant quotient makes the limit at scale zero
explicit, including at the exceptional parameter of the Cayley chart.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Curve

open Complex Filter Topology Set
open scoped ComplexConjugate

variable (C : Curve)

private def coSlope (w : Circle) : ℂ :=
  if (w : ℂ) = 1 then -I / (C.speed : ℂ) else ((w : ℂ) - 1) / C.point w

private lemma coSlope_mul (w : Circle) : C.coSlope w * C.point w = (w : ℂ) - 1 := by
  by_cases h : w = 1
  · subst w; simp [C.start]
  · have hz : C.point w ≠ 0 := fun e ↦ h (C.inj (e.trans C.start.symm))
    have hw : (w : ℂ) ≠ 1 := fun e ↦ h (Circle.ext e)
    rw [coSlope, ite_eq_right hw, div_mul_cancel₀ _ hz]

private lemma coSlope_cont : Continuous C.coSlope := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h : w = 1
  · subst w
    have hf : HasDerivAt (fun t : ℝ ↦ (Circle.exp t : ℂ)) I 0 := by
      simpa using circle_derivative 0
    have hg : HasDerivAt (C.point ∘ Circle.exp) (-(C.speed : ℂ)) 0 :=
      C.tangent ▸ (C.smooth.differentiable one_ne_zero 0).hasDerivAt
    have ha : ContinuousAt (fun z : Circle ↦ arg (z : ℂ)) 1 :=
      (Complex.continuousAt_arg (by simp)).comp continuous_subtype_val.continuousAt
    have hn : MapsTo (fun z : Circle ↦ arg (z : ℂ)) {1}ᶜ {0}ᶜ := fun z hz e ↦ hz (by
      rw [mem_singleton_iff, ← Circle.exp_arg z, show arg (z : ℂ) = 0 from e, Circle.exp_zero])
    have ht := ha.continuousWithinAt.tendsto_nhdsWithin hn
    rw [Circle.coe_one, arg_one] at ht
    rw [continuousAt_iff_punctured_nhds, coSlope, ite_eq_left Circle.coe_one, neg_div, ← div_neg]
    refine ((hf.tendsto_slope.div hg.tendsto_slope
      (neg_ne_zero.mpr (ofReal_ne_zero.mpr C.pos.ne'))).comp ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hu : ((z : ℂ).arg : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hn hz)
    simp only [Function.comp_apply, Pi.div_apply, slope_def_module, sub_zero, Complex.real_smul,
      ofReal_inv, Circle.exp_arg, Circle.exp_zero, Circle.coe_one, C.start, coSlope,
      ite_eq_right (show (z : ℂ) ≠ 1 from fun e ↦ hz (Circle.ext e))]
    exact mul_div_mul_left _ _ (inv_ne_zero hu)
  · have hz : C.point w ≠ 0 := fun e ↦ h (C.inj (e.trans C.start.symm))
    refine ((continuous_subtype_val.continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).div
      C.continuous.continuousAt hz).congr ?_
    filter_upwards [continuousAt_id.eventually_ne h] with z hz'
    exact (ite_eq_right (show (z : ℂ) ≠ 1 from fun e ↦ hz' (Circle.ext e))).symm

private def den (s : ℝ) (w : Circle) : ℂ := (w : ℂ) + 1 - s * ((w : ℂ) - 1)
private def num (s : ℝ) (w : Circle) : ℂ := (w : ℂ) + 1 + s * ((w : ℂ) - 1)

private def move (s : ℝ) (w : Circle) : Circle :=
  if h : den s w = 0 then 1 else w * Circle.ofConjDivSelf (den s w) h

/-- For every real `s` and every `w` on the unit circle, `den s w * move s w = num s w`,
including when `den s w = 0`. -/
private lemma move_mul (s : ℝ) (w : Circle) : den s w * move s w = num s w := by
  have hw : (w : ℂ) * conj (w : ℂ) = 1 := by simp [Complex.mul_conj]
  have hn : (w : ℂ) * conj (den s w) = num s w := by
    simp only [den, num, map_sub, map_add, map_mul, map_one, conj_ofReal]
    linear_combination (1 - (s : ℂ)) * hw
  unfold move
  split_ifs with h
  · rw [← hn, h, zero_mul, map_zero, mul_zero]
  · rw [← hn, Circle.coe_mul, mul_left_comm]
    exact congrArg _ (mul_div_cancel₀ _ h)

private lemma move_inj {s : ℝ} (hs : 0 < s) : Function.Injective (move s) := by
  intro a b hab
  have ha := move_mul s a
  have hb := move_mul s b
  rw [hab] at ha
  apply Circle.ext
  apply mul_left_cancel₀ (show (4 : ℂ) * s ≠ 0 from mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr hs.ne'))
  unfold den num at ha hb
  linear_combination ((a : ℂ) + 1 - s * (a - 1)) * hb - ((b : ℂ) + 1 - s * (b - 1)) * ha

private lemma move_cont {p : ℝ × Circle} (h : den p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × Circle ↦ move q.1 q.2) p := by
  have hd : Continuous (fun q : ℝ × Circle ↦ den q.1 q.2) := by unfold den; fun_prop
  have hn : Continuous (fun q : ℝ × Circle ↦ num q.1 q.2) := by unfold num; fun_prop
  refine IsInducing.subtypeVal.continuousAt_iff.mpr ?_
  refine (hn.continuousAt.div hd.continuousAt h).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne h] with q hq
  exact (div_eq_iff hq).mpr ((move_mul _ _).symm.trans (mul_comm _ _))

private lemma weighted :
    Continuous (fun p : ℝ × Circle ↦ den p.1 p.2 * C.coSlope (move p.1 p.2)) := by
  have hd : Continuous (fun q : ℝ × Circle ↦ den q.1 q.2) := by unfold den; fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  by_cases e : den p.1 p.2 = 0
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn C.coSlope_cont.continuousOn
    have ht := (hd.norm.mul (continuous_const (y := M))).continuousAt (x := p)
    rw [ContinuousAt] at ht ⊢
    simp only [Pi.mul_apply, e, norm_zero, zero_mul] at ht ⊢
    refine squeeze_zero_norm (fun q ↦ ?_) ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_univ _)) (norm_nonneg _)
  · exact hd.continuousAt.mul (C.coSlope_cont.continuousAt.comp (move_cont e))

private def bottom (s : ℝ) (w : Circle) : ℂ :=
  (C.speed : ℂ) * (den s w * C.coSlope (move s w)) + (1-s) * I * ((w : ℂ) - 1)

private def coeff (s : ℝ) : ℂ := (s : ℂ) * C.speed - (1 - s) * I

private def morph (s : ℝ) (w : Circle) : ℂ :=
  2 * C.coeff s * ((w : ℂ) - 1) / C.bottom s w + (1 - (s : ℂ))

/-- If `s` is real, `w` is on the unit circle and `s * (w - 1) = 0`, then `move s w = 1`. -/
private lemma move_one {s : ℝ} {w : Circle} (h : (s : ℂ) * ((w : ℂ) - 1) = 0) :
    move s w = 1 := by
  by_cases hd : den s w = 0
  · exact dite_eq_left hd
  · exact Circle.ext (mul_left_cancel₀ hd (by rw [move_mul]; simp [num, den, h]))

private lemma bottom_zero (w : Circle) : C.bottom 0 w = -2 * I := by
  have hd : (C.speed : ℂ) ≠ 0 := ofReal_ne_zero.mpr C.pos.ne'
  simp only [bottom, den, move_one, coSlope, Circle.coe_one, ite_true, ofReal_zero, zero_mul,
    sub_zero]
  field_simp
  ring

private def pole (s : ℝ) (a : ℂ) := 2 * (C.speed : ℂ) * s + (1 - s) * I * a

private lemma pole_ne {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (z : Circle) :
    C.pole s (C.point z) ≠ 0 := by
  intro he
  have e := congrArg Complex.re he
  simp only [pole, add_re, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    one_re, one_im, zero_re, re_ofNat, im_ofNat, zero_mul, mul_zero, sub_zero,
    zero_sub, add_zero, mul_one] at e
  nlinarith [mul_pos C.pos hs, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs') (C.below z)]

private lemma bottom_mul (s : ℝ) (w : Circle) : C.bottom s w * C.point (move s w) =
    ((w : ℂ) - 1) * C.pole s (C.point (move s w)) := by
  unfold bottom pole
  rw [add_mul, mul_assoc _ (den _ _ * _), mul_assoc (den _ _), coSlope_mul]
  have h := move_mul s w
  simp only [den, num] at h ⊢
  linear_combination C.speed * h

private lemma bottom_ne {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (w : Circle) : C.bottom s w ≠ 0 := by
  rcases hs.1.eq_or_lt with e | h
  · rw [← e, bottom_zero]
    exact mul_ne_zero (by norm_num) I_ne_zero
  intro he
  have he' := C.bottom_mul s w
  rw [he, zero_mul] at he'
  have h₁ : w = 1 := Circle.ext (sub_eq_zero.mp ((mul_eq_zero.mp he'.symm).resolve_right
    (C.pole_ne h hs.2 _)))
  rw [h₁, bottom, move_one (by simp)] at he
  have hd : (C.speed : ℂ) ≠ 0 := ofReal_ne_zero.mpr C.pos.ne'
  simp [den, coSlope, hd, I_ne_zero] at he

private lemma morph_zero (w : Circle) : C.morph 0 w = (w : ℂ) := by
  unfold morph coeff
  rw [C.bottom_zero, ofReal_zero, zero_mul, sub_zero]
  field_simp
  ring

private lemma morph_eq {s : ℝ} (hs : 0 < s) (h : s ≤ 1) (w : Circle) :
    C.morph s w = 2 * C.coeff s * (C.point (move s w) / C.pole s (C.point (move s w))) +
      (1 - (s : ℂ)) := by
  unfold morph
  rw [mul_div_assoc, (div_eq_div_iff (C.bottom_ne ⟨hs.le,h⟩ w) (C.pole_ne hs h _)).mpr
    (by rw [← C.bottom_mul, mul_comm])]

private lemma morph_inj {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.Injective (C.morph s) := by
  intro a b e
  rcases hs.1.eq_or_lt with he | h
  · rw [← he, C.morph_zero, C.morph_zero] at e
    exact Circle.ext e
  have hc : C.coeff s ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp [coeff, h.ne', C.pos.ne'] at hr
  rw [C.morph_eq h hs.2, C.morph_eq h hs.2, add_left_inj,
    mul_right_inj' (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hc),
    div_eq_div_iff (C.pole_ne h hs.2 _) (C.pole_ne h hs.2 _)] at e
  apply move_inj h
  apply C.inj
  have h₀ : 2 * (C.speed : ℂ) * s ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr C.pos.ne')) (ofReal_ne_zero.mpr h.ne')
  apply mul_left_cancel₀ h₀
  unfold pole at e
  linear_combination e

/-- A normalized curve is joined to the unit circle by a continuous family of injections,
parametrized by the closed unit interval. -/
theorem deformation : ∃ H : ℝ → Circle → ℂ,
    ContinuousOn (fun p : ℝ × Circle ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (H s)) ∧
    (∀ w, H 0 w = (w : ℂ)) ∧ H 1 = C.point := by
  refine ⟨C.morph, ?_, fun _ h ↦ C.morph_inj h, C.morph_zero, ?_⟩
  · have hb : Continuous (fun p : ℝ × Circle ↦ C.bottom p.1 p.2) := by
      unfold bottom
      exact (continuous_const.mul C.weighted).add (by fun_prop)
    have ht : Continuous (fun p : ℝ × Circle ↦ 2 * C.coeff p.1 * ((p.2 : ℂ) - 1)) := by
      unfold coeff
      fun_prop
    refine ContinuousOn.add ?_ (show ContinuousOn (fun p : ℝ × Circle ↦ (1:ℂ) - p.1)
      (Icc (0 : ℝ) 1 ×ˢ univ) by fun_prop)
    exact ht.continuousOn.div hb.continuousOn (fun p hp ↦ C.bottom_ne hp.1 _)
  · funext w
    have he : move 1 w = w := by
      have h := move_mul 1 w
      unfold den num at h
      rw [ofReal_one] at h
      exact Circle.ext (by linear_combination h / 2)
    rw [C.morph_eq zero_lt_one le_rfl, he]
    have hd : (C.speed : ℂ) ≠ 0 := ofReal_ne_zero.mpr C.pos.ne'
    simp only [pole, coeff, ofReal_one, sub_self, zero_mul, one_mul, mul_one, add_zero, sub_zero]
    field_simp

end MathlibExt.Geometry.InscribedRectangles.Curve
