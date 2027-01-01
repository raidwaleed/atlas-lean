/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation
import all Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.Integration.LeibnizRectangle

/-!
# Length of the recessive sweep

The theorem `fixationTime_recessive` gives the logarithmic correction to the mean fixation
time and the leading-order variance under recessive selection. This is Theorem 1, equations
(3.3) and (3.4), of Ewing, Hermisson, Pfaffelhuber and Rudolf (2011), arXiv:1005.5536
(not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator
  eq_left_of_hasDerivAt_zero)

section Helpers

/-! ## Rescaling and logarithmic correction to the mean -/

private noncomputable def gaussianTail (x : ℝ) : ℝ :=
  ∫ y in Ioi x, exp (-y ^ 2)

private noncomputable def rescaledSweepGreen (r y : ℝ) : ℝ :=
  sweepGreen (r ^ 2) 0 0 (y / r)

private theorem explosionScale_pos {x : ℝ} (hx : 0 < x) : 0 < explosionScale x := by
  simpa [sweepScale_zero_eq one_pos] using sweepScale_pos 1 0 hx

private theorem explosionScale_mono : Monotone explosionScale := by
  intro x y hxy
  simpa [sweepScale_zero_eq one_pos] using sweepScale_mono 1 0 hxy

private theorem rescaledSweepGreen_eq {r y : ℝ} (hy : 0 < y) (hyr : y < r) :
    rescaledSweepGreen r y =
      2 * (explosionScale r - explosionScale y) * explosionScale y /
        (explosionScale r * (y * (1 - y / r)) * exp (-y ^ 2)) := by
  have hr := hy.trans hyr
  have hw := (sub_pos.mpr ((div_lt_one hr).2 hyr)).ne'
  have hs := (explosionScale_pos hr).ne'
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hd : r ^ 2 * (y / r) ^ 2 = y ^ 2 := by field_simp
  rw [rescaledSweepGreen, sweepGreen, ite_eq_left (div_nonneg hy.le hr.le)]
  simp only [sweepScale_zero_eq hr2, sqrt_sq hr.le, mul_one,
    mul_div_cancel₀ _ hr.ne', sweepScaleDensity, mul_zero, zero_mul, zero_add, sub_zero, mul_one,
    hd]
  field_simp [hr.ne', hy.ne', hw, hs, exp_ne_zero]

private theorem rescaledSweepGreen_nonneg {r y : ℝ} (hr : 0 < r) (hy : y ∈ Icc 0 r) :
    0 ≤ rescaledSweepGreen r y :=
  sweepGreen_nonneg _ _ ⟨le_rfl, zero_le_one⟩
    ⟨div_nonneg hy.1 hr.le, (div_le_one hr).2 hy.2⟩

private theorem rescaledSweepGreen_le {r y : ℝ} (hr : 0 < r) (hy : y ∈ Ioo 0 r) :
    rescaledSweepGreen r y ≤ 2 * r / y := by
  have hd : 0 < exp (-y ^ 2) := exp_pos _
  have hs : 0 < explosionScale r := explosionScale_pos hr
  have hdiff : explosionScale r - explosionScale y ≤ (r - y) * exp (-y ^ 2) := by
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => exp (-t ^ 2)) volume a b :=
      fun a b => (by fun_prop : Continuous (fun t : ℝ => exp (-t ^ 2))).intervalIntegrable a b
    change (∫ t in (0 : ℝ)..r, exp (-t ^ 2)) - (∫ t in (0 : ℝ)..y, exp (-t ^ 2)) ≤ _
    rw [intervalIntegral.integral_interval_sub_left (hi 0 r) (hi 0 y)]
    calc
      _ ≤ ∫ _ in y..r, exp (-y ^ 2) :=
        intervalIntegral.integral_mono_on hy.2.le (hi y r) intervalIntegrable_const
          (fun t ht => exp_le_exp.mpr (by nlinarith [ht.1, hy.1]))
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [rescaledSweepGreen_eq hy.1 hy.2]
  calc
    _ ≤ 2 * ((r - y) * exp (-y ^ 2)) * explosionScale r /
        (explosionScale r * (y * (1 - y / r)) * exp (-y ^ 2)) := by
      have hsy := (explosionScale_pos hy.1).le
      have hy₀ := hy.1
      have hgap := sub_pos.mpr hy.2
      have hw := sub_pos.mpr ((div_lt_one hr).2 hy.2)
      have hle := explosionScale_mono hy.2.le
      gcongr
    _ = _ := by
      rw [show 1 - y / r = (r - y) / r by field_simp]
      field_simp [hy.1.ne', (sub_pos.mpr hy.2).ne', hs.ne', hd.ne']

private theorem rescaledSweepGreen_intervalIntegrable {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (rescaledSweepGreen r) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]
  have hs : Continuous explosionScale := by
    unfold explosionScale
    exact intervalIntegral.continuous_primitive
      (fun a b => (by fun_prop : Continuous (fun t : ℝ => exp (-t ^ 2))).intervalIntegrable a b) 0
  have hc : ContinuousOn (rescaledSweepGreen r) (Ioo 0 r) := by
    refine ((continuous_const.mul (continuous_const.sub hs)).mul hs).continuousOn.div
      (by fun_prop) ?_ |>.congr (fun y hy => rescaledSweepGreen_eq hy.1 hy.2)
    intro y hy
    exact (mul_pos (mul_pos (explosionScale_pos hr)
      (mul_pos hy.1 (sub_pos.mpr ((div_lt_one hr).2 hy.2)))) (exp_pos _)).ne'
  apply (integrable_const (μ := volume.restrict (Ioo 0 r)) (4 * exp (r ^ 2) + 4)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (rescaledSweepGreen_nonneg hr ⟨hy.1.le, hy.2.le⟩)]
  by_cases hhalf : y ≤ r / 2
  · have hweight : (1 : ℝ) / 2 ≤ 1 - y / r := by
      have := (div_le_iff₀ hr).2 (show y ≤ (1 / 2) * r by linarith)
      linarith
    have hd : exp (-r ^ 2) ≤ exp (-y ^ 2) := exp_le_exp.2 (by nlinarith [hy.1, hy.2])
    have hs0 := (explosionScale_bounds y hy.1.le).1
    have hsy := (explosionScale_bounds y hy.1.le).2.1
    rw [rescaledSweepGreen_eq hy.1 hy.2]
    calc
      _ ≤ 2 * explosionScale r * y /
          (explosionScale r * (y * ((1 : ℝ) / 2)) * exp (-r ^ 2)) := by
        have hrS := explosionScale_pos hr
        have hy₀ := hy.1
        have hw : 0 < 1 - y / r := by linarith
        have hdiff : explosionScale r - explosionScale y ≤ explosionScale r := by linarith
        gcongr
      _ = 4 * exp (r ^ 2) := by
        rw [exp_neg]
        field_simp [(explosionScale_pos hr).ne', hy.1.ne', exp_ne_zero]
        norm_num
      _ ≤ 4 * exp (r ^ 2) + 4 := by linarith
  · refine (rescaledSweepGreen_le hr hy).trans ?_
    have hle : 2 * r / y ≤ 4 := (div_le_iff₀ hy.1).2 (by linarith)
    linarith [exp_pos (r ^ 2)]

private theorem mul_sweepMeanTime_eq {r : ℝ} (hr : 0 < r) :
    r * sweepMeanTime (r ^ 2) 0 = ∫ y in (0 : ℝ)..r, rescaledSweepGreen r y := by
  have he (x : ℝ) : rescaledSweepGreen r (r * x) = sweepGreen (r ^ 2) 0 0 x := by
    rw [rescaledSweepGreen, mul_comm r x, mul_div_cancel_right₀ _ hr.ne']
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (rescaledSweepGreen r) hr.ne'
  simp only [he, mul_zero, mul_one, smul_eq_mul] at hsub
  rw [sweepMeanTime, hsub]
  field_simp

private theorem gaussianTail_approx {y : ℝ} (hy : 0 < y) :
    0 ≤ 1 - (2 * y * gaussianTail y / exp (-y ^ 2)) ∧
      1 - (2 * y * gaussianTail y / exp (-y ^ 2)) ≤ 1 / (2 * y ^ 2) := by
  have h₀ : 0 < exp (-y ^ 2) := exp_pos _
  have hi : IntegrableOn (fun t : ℝ => exp (-t ^ 2)) (Ioi y) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi y)
  have hderiv (t : ℝ) (ht : y ≤ t) :
      HasDerivAt (fun x : ℝ => -exp (-x ^ 2) / (2 * x))
        ((1 + 1 / (2 * t ^ 2)) * exp (-t ^ 2)) t := by
    have ht₀ := (hy.trans_le ht).ne'
    convert ((((hasDerivAt_pow 2 t).neg.exp).neg).div
      ((hasDerivAt_id t).const_mul 2) (mul_ne_zero two_ne_zero ht₀)) using 1
    · ext x
      rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, Pi.neg_apply]
      field_simp
      ring
  have hnn (t : ℝ) (ht : t ∈ Ioi y) :
      0 ≤ (1 + 1 / (2 * t ^ 2)) * exp (-t ^ 2) := by positivity
  have htend : Tendsto (fun x : ℝ => -exp (-x ^ 2) / (2 * x)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)))
    exact he.neg.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have hint := integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => hderiv t ht) hnn htend
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t ht => hderiv t ht) hnn htend
  simp only [zero_sub, neg_div, neg_neg] at heq
  have hbound : exp (-y ^ 2) / (2 * y) ≤ (1 + 1 / (2 * y ^ 2)) * gaussianTail y := by
    rw [← heq, gaussianTail, ← integral_const_mul]
    refine setIntegral_mono_on hint (hi.const_mul _) measurableSet_Ioi fun t ht => ?_
    have hyt : y ≤ t := ht.le
    gcongr
  have hle : 2 * y * gaussianTail y / exp (-y ^ 2) ≤ 1 := by
    apply (div_le_iff₀ h₀).2
    simpa [gaussianTail, mul_comm] using
      (le_div_iff₀ (by positivity : 0 < 2 * y)).1 (gaussian_tail_le y hy)
  have hb : 1 ≤ (1 + 1 / (2 * y ^ 2)) * (2 * y * gaussianTail y / exp (-y ^ 2)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ h₀).2
    calc
      _ = exp (-y ^ 2) / (2 * y) * (2 * y) := by field_simp
      _ ≤ ((1 + 1 / (2 * y ^ 2)) * gaussianTail y) * (2 * y) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := by ring
  refine ⟨sub_nonneg.2 hle, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (2 * y ^ 2))]

private theorem explosionGreen_approx {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ 1 / y - y * explosionGreen 0 y ∧
      1 / y - y * explosionGreen 0 y ≤ (1 / 2 + 1 / √π) / y ^ 3 := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hp : 0 < √π := sqrt_pos.2 pi_pos
  have hd (x : ℝ) : 0 < exp (-x ^ 2) := exp_pos _
  let u := 2 * y * gaussianTail y / exp (-y ^ 2)
  let v := explosionScale y / (√π / 2)
  have hu := gaussianTail_approx hy₀
  change 0 ≤ 1 - u ∧ 1 - u ≤ 1 / (2 * y ^ 2) at hu
  have hv : 1 - v = gaussianTail y / (√π / 2) := by
    rw [gaussianTail, gaussian_tail_eq y hy₀.le]
    dsimp [v]
    field_simp [hp.ne']
  have ht₀ : 0 ≤ gaussianTail y := integral_nonneg fun _ => (exp_pos _).le
  have hv₀ : 0 ≤ 1 - v := by rw [hv]; positivity
  have hD : exp (-y ^ 2) ≤ 1 / y := by
    rw [exp_neg, one_div]
    apply inv_anti₀ hy₀
    exact (show y ≤ y ^ 2 + 1 by nlinarith).trans (add_one_le_exp _)
  have hvb : 1 - v ≤ (1 / √π) / y ^ 2 := by
    rw [hv]
    calc
      _ ≤ (exp (-y ^ 2) / (2 * y)) / (√π / 2) :=
        div_le_div_of_nonneg_right (gaussian_tail_le y hy₀) (by positivity)
      _ ≤ ((1 / y) / (2 * y)) / (√π / 2) := by gcongr
      _ = _ := by ring
  have hid : 1 / y - y * explosionGreen 0 y = ((1 - u) + u * (1 - v)) / y := by
    simp only [explosionGreen, ite_eq_left hy₀.le, u, v, gaussianTail]
    field_simp [hy₀.ne', hp.ne', (hd y).ne']
    ring
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  rw [hid]
  refine ⟨div_nonneg (add_nonneg hu.1 (mul_nonneg hu₀ hv₀)) hy₀.le, ?_⟩
  calc
    _ ≤ (1 / (2 * y ^ 2) + (1 / √π) / y ^ 2) / y := by
      apply div_le_div_of_nonneg_right _ hy₀.le
      refine add_le_add hu.2 ?_
      calc
        u * (1 - v) ≤ 1 * (1 - v) :=
          mul_le_mul_of_nonneg_right (by linarith [hu.1]) hv₀
        _ ≤ _ := by simpa using hvb
    _ = _ := by ring

private theorem gaussianTail_div_le {r y : ℝ} (hy : 0 ≤ y) (hyr : y < r) :
    gaussianTail r / exp (-y ^ 2) ≤ exp (-r * (r - y)) / (2 * r) := by
  have hr := hy.trans_lt hyr
  calc
    _ ≤ (exp (-r ^ 2) / (2 * r)) / exp (-y ^ 2) :=
      div_le_div_of_nonneg_right (gaussian_tail_le r hr) (exp_pos _).le
    _ = exp (y ^ 2 - r ^ 2) / (2 * r) := by
      rw [show y ^ 2 - r ^ 2 = -r ^ 2 - (-y ^ 2) by ring, exp_sub]
      ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hyr.le)]

private theorem rescaledSweepGreen_error {r y : ℝ} (hy : 0 < y) (hyr : y < r) :
    explosionGreen 0 y / (1 - y / r) - rescaledSweepGreen r y =
      4 / √π * (explosionScale y / y) * (explosionScale y / explosionScale r) *
        (gaussianTail r / exp (-y ^ 2)) / (1 - y / r) := by
  have hr := hy.trans hyr
  have hw := sub_ne_zero.mpr (ne_of_gt ((div_lt_one hr).2 hyr))
  have h := gaussian_tail_eq y hy.le
  rw [rescaledSweepGreen_eq hy hyr, explosionGreen, ite_eq_left hy.le, h,
    gaussianTail, gaussian_tail_eq r hr.le]
  field_simp [hy.ne', hw, (explosionScale_pos hr).ne', exp_ne_zero, (sqrt_pos.2 pi_pos).ne']
  ring

private theorem intervalIntegrable_explosionGreen {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (explosionGreen 0) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact integrable_explosionGreen.mono_set (fun _ hx => ha.trans_lt hx.1)

private theorem intervalIntegrable_explosionGreen_weight {r a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbr : b < r) :
    IntervalIntegrable (fun y => explosionGreen 0 y / (1 - y / r)) volume a b := by
  have hr := (ha.trans hab).trans_lt hbr
  have hc : ContinuousOn (fun y : ℝ => (1 - y / r)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine (show Continuous (fun y : ℝ => 1 - y / r) by fun_prop).continuousOn.inv₀ ?_
    intro y hy
    exact (sub_pos.mpr ((div_lt_one hr).2 (hy.2.trans_lt hbr))).ne'
  simpa only [div_eq_mul_inv] using (intervalIntegrable_explosionGreen ha hab).mul_continuousOn hc

private theorem rescaledSweepGreen_error_left {r y : ℝ} (hr : 2 ≤ r) (hy : 0 < y)
    (hhalf : y ≤ r / 2) :
    explosionGreen 0 y / (1 - y / r) - rescaledSweepGreen r y ≤ (4 / √π) / r ^ 2 := by
  have hr₀ : 0 < r := by linarith
  have hyr : y < r := by linarith
  have hw : (1 : ℝ) / 2 ≤ 1 - y / r := by
    have h := (div_le_iff₀ hr₀).2 (show y ≤ (1 / 2) * r by linarith)
    linarith
  have hscale := explosionScale_bounds y hy.le
  have hT : gaussianTail r / exp (-y ^ 2) ≤ (1 / r) / (2 * r) := by
    refine (gaussianTail_div_le hy.le hyr).trans ?_
    gcongr
    rw [show -r * (r - y) = -(r * (r - y)) by ring, exp_neg, one_div]
    apply inv_anti₀ hr₀
    exact (show r ≤ r * (r - y) + 1 by nlinarith [mul_nonneg hr₀.le (sub_nonneg.2 hhalf)])
      |>.trans (add_one_le_exp _)
  rw [rescaledSweepGreen_error hy hyr]
  calc
    _ ≤ 4 / √π * 1 * 1 * ((1 / r) / (2 * r)) / ((1 : ℝ) / 2) := by
      have h₁ : explosionScale y / y ≤ 1 := (div_le_one hy).2 hscale.2.1
      have h₂ : explosionScale y / explosionScale r ≤ 1 :=
        (div_le_one (explosionScale_pos hr₀)).2 (explosionScale_mono hyr.le)
      have h₃ : 0 ≤ gaussianTail r := integral_nonneg fun _ => (exp_pos _).le
      have h₄ : 0 ≤ explosionScale y / explosionScale r :=
        div_nonneg hscale.1 (explosionScale_pos hr₀).le
      gcongr
    _ = _ := by ring

private theorem rescaledSweepGreen_error_right {r y : ℝ} (hr : 0 < r) (hhalf : r / 2 ≤ y)
    (hyb : y ≤ r - 1 / r) :
    explosionGreen 0 y / (1 - y / r) - rescaledSweepGreen r y ≤ 2 * exp (r * (y - r)) := by
  have hy : 0 < y := by linarith
  have hrinv : 0 < 1 / r := one_div_pos.mpr hr
  have hyr : y < r := by linarith
  have hs := explosionScale_pos hr
  have hp := sqrt_pos.2 pi_pos
  have hd := exp_pos (-y ^ 2)
  have hw := sub_pos.mpr ((div_lt_one hr).2 hyr)
  have hT : 0 ≤ gaussianTail r := integral_nonneg fun _ => (exp_pos _).le
  have h₁ : explosionScale y / (√π / 2) ≤ 1 :=
    (div_le_one (by positivity)).2 (explosionScale_bounds y hy.le).2.2
  have h₂ : explosionScale y / explosionScale r ≤ 1 :=
    (div_le_one hs).2 (explosionScale_mono hyr.le)
  have h₃ : r / y ≤ 2 := (div_le_iff₀ hy).2 (by linarith)
  have h₄ : 1 / r ≤ r - y := by linarith
  rw [rescaledSweepGreen_error hy hyr]
  calc
    _ = 2 * (explosionScale y / (√π / 2)) * (explosionScale y / explosionScale r) *
        (gaussianTail r / exp (-y ^ 2)) * (r / y) / (r - y) := by
      rw [show 1 - y / r = (r - y) / r by field_simp]
      field_simp [hr.ne', hy.ne', hp.ne', hs.ne', hd.ne', (sub_pos.mpr hyr).ne']
      ring
    _ ≤ 2 * 1 * 1 * (exp (-r * (r - y)) / (2 * r)) * 2 / (1 / r) := by
      have h₅ := gaussianTail_div_le hy.le hyr
      have hS := (explosionScale_pos hy).le
      gcongr
    _ = _ := by
      rw [show -r * (r - y) = r * (y - r) by ring]
      field_simp

private theorem integral_rescaledSweepGreen_error {r : ℝ} (hr : 2 ≤ r) :
    let b := r - 1 / r
    let e := fun y => explosionGreen 0 y / (1 - y / r) - rescaledSweepGreen r y
    0 ≤ (∫ y in (0 : ℝ)..b, e y) ∧
      (∫ y in (0 : ℝ)..b, e y) ≤ (2 / √π + 2) / r := by
  dsimp only
  set b := r - 1 / r
  set e := fun y => explosionGreen 0 y / (1 - y / r) - rescaledSweepGreen r y
  have hr₀ : 0 < r := by linarith
  have hhalf : 0 ≤ r / 2 := by positivity
  have hb : r / 2 ≤ b := by
    dsimp [b]
    have : 1 / r ≤ r / 2 := (div_le_iff₀ hr₀).2 (by nlinarith)
    linarith
  have hbr : b < r := by dsimp [b]; linarith [one_div_pos.mpr hr₀]
  have he : ∀ a c, 0 ≤ a → a ≤ c → c ≤ b → IntervalIntegrable e volume a c := by
    intro a c ha hac hc
    exact (intervalIntegrable_explosionGreen_weight ha hac (hc.trans_lt hbr)).sub
      ((rescaledSweepGreen_intervalIntegrable hr₀).mono_set (by
        rw [uIcc_of_le hac, uIcc_of_le hr₀.le]
        exact Icc_subset_Icc ha (hc.trans hbr.le)))
  have heB := he 0 b le_rfl (hhalf.trans hb) le_rfl
  have hpos : 0 ≤ (∫ y in (0 : ℝ)..b, e y) := by
    conv_lhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := b) (μ := volume)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (hhalf.trans hb)
      intervalIntegrable_const heB fun y hy => ?_
    rw [show e y = _ from rescaledSweepGreen_error hy.1 (hy.2.trans hbr)]
    have hT : 0 ≤ gaussianTail r := integral_nonneg fun _ => (exp_pos _).le
    have hS := (explosionScale_pos hy.1).le
    have hw := sub_pos.mpr ((div_lt_one hr₀).2 (hy.2.trans hbr))
    have hsr := explosionScale_pos hr₀
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg hS hy.1.le)) (div_nonneg hS hsr.le))
      (div_nonneg hT (exp_pos _).le)) hw.le
  refine ⟨hpos, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (he 0 (r / 2) le_rfl hhalf hb) (he (r / 2) b hhalf hb le_rfl)]
  have hleft : (∫ y in (0 : ℝ)..r / 2, e y) ≤ (2 / √π) / r := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..r / 2, (4 / √π) / r ^ 2 :=
        intervalIntegral.integral_mono_on_of_le_Ioo hhalf
          (he 0 (r / 2) le_rfl hhalf hb) intervalIntegrable_const
          (fun y hy => rescaledSweepGreen_error_left hr hy.1 hy.2.le)
      _ = _ := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [hr₀.ne', (sqrt_pos.2 pi_pos).ne']
        ring
  have hc : Continuous (fun y : ℝ => 2 * exp (r * (y - r))) := by fun_prop
  have hright : (∫ y in r / 2..b, e y) ≤ 2 / r := by
    calc
      _ ≤ ∫ y in r / 2..b, 2 * exp (r * (y - r)) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hb
          (he (r / 2) b hhalf hb le_rfl) (hc.intervalIntegrable _ _)
          (fun y hy => rescaledSweepGreen_error_right hr₀ hy.1.le hy.2.le)
      _ = 2 * exp (r * (b - r)) / r - 2 * exp (r * (r / 2 - r)) / r := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y : ℝ => 2 * exp (r * (y - r)) / r) _ (hc.intervalIntegrable _ _)
        intro y _
        convert (((((hasDerivAt_id y).sub_const r).const_mul r).exp).const_mul 2).div_const r
          using 1
        · ext x
          rfl
        · simp only [id_eq, mul_one, ← mul_assoc, mul_div_cancel_right₀ _ hr₀.ne']
      _ ≤ _ := by
        have hl : exp (r * (b - r)) ≤ 1 :=
          exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hr₀.le (sub_nonpos.2 hbr.le))
        have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl zero_le_two) hr₀.le
        linarith [div_nonneg (mul_nonneg zero_le_two (exp_pos (r * (r / 2 - r))).le) hr₀.le]
  linarith [add_le_add hleft hright, add_div (2 / √π) 2 r]

private theorem integral_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ioi a) ∧
      (∫ y in Ioi a, 1 / y ^ 2) = 1 / a := by
  have hd (x : ℝ) (hx : x ∈ Ici a) :
      HasDerivAt (fun y : ℝ => -y⁻¹) (1 / x ^ 2) x := by
    convert (hasDerivAt_inv (ha.trans_le hx).ne').neg using 1
    simp [one_div]
  have ht : Tendsto (fun y : ℝ => -y⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [neg_zero] using hinv.neg
  have hnn (y : ℝ) (_ : y ∈ Ioi a) : 0 ≤ 1 / y ^ 2 := by positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn ht,
    by simpa [one_div] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn ht⟩

private theorem integral_rescaledSweepGreen_near_end {r : ℝ} (hr : 2 ≤ r) :
    let b := r - 1 / r
    0 ≤ (∫ y in b..r, rescaledSweepGreen r y) ∧
      (∫ y in b..r, rescaledSweepGreen r y) ≤ 4 / r := by
  dsimp only
  set b := r - 1 / r
  have hr₀ : 0 < r := by linarith
  have hb : r / 2 ≤ b := by
    have : 1 / r ≤ r / 2 := (div_le_iff₀ hr₀).2 (by nlinarith)
    dsimp [b]
    linarith
  have hb₀ : 0 ≤ b := by linarith
  have hbr : b ≤ r := sub_le_self _ (by positivity)
  have hi : IntervalIntegrable (rescaledSweepGreen r) volume b r :=
    (rescaledSweepGreen_intervalIntegrable hr₀).mono_set (by
      rw [uIcc_of_le hbr, uIcc_of_le hr₀.le]
      exact Icc_subset_Icc_left hb₀)
  refine ⟨intervalIntegral.integral_nonneg hbr (fun y hy =>
    rescaledSweepGreen_nonneg hr₀ ⟨hb₀.trans hy.1, hy.2⟩), ?_⟩
  calc
    _ ≤ ∫ _ in b..r, (4 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hbr hi intervalIntegrable_const
        (fun y hy => (rescaledSweepGreen_le hr₀ ⟨hb₀.trans_lt hy.1, hy.2⟩).trans
          ((div_le_iff₀ (hb₀.trans_lt hy.1)).2 (by linarith [hy.1])))
    _ = _ := by
      simp only [b, intervalIntegral.integral_const, smul_eq_mul]
      ring

private theorem integral_explosionGreen_tail {b : ℝ} (hb : 0 < b) :
    0 ≤ (∫ y in Ioi b, explosionGreen 0 y) ∧ (∫ y in Ioi b, explosionGreen 0 y) ≤ 1 / b := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun y hy => explosionGreen_nonneg y (hb.trans hy)),
    ?_⟩
  rw [← (integral_inv_sq_Ioi hb).2]
  exact setIntegral_mono_on (integrable_explosionGreen.mono_set (Ioi_subset_Ioi hb.le))
    (integral_inv_sq_Ioi hb).1 measurableSet_Ioi (fun y hy => explosionGreen_le_far y (hb.trans hy))

private theorem integral_logarithmic_kernel {r : ℝ} (hr : 2 ≤ r) :
    let b := r - 1 / r
    3 * log r - 2 * log 2 ≤ (∫ y in 1..b, r / (y * (r - y))) ∧
      (∫ y in 1..b, r / (y * (r - y))) ≤ 3 * log r := by
  dsimp only
  set b := r - 1 / r
  have hr₀ : 0 < r := by linarith
  have hb : r / 2 ≤ b := by
    have : 1 / r ≤ r / 2 := (div_le_iff₀ hr₀).2 (by nlinarith)
    dsimp [b]
    linarith
  have h₁b : 1 ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  have hbr : b < r := sub_lt_self _ (by positivity)
  have hgap : 0 < r - 1 := by linarith
  have hi : IntervalIntegrable (fun y => r / (y * (r - y))) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h₁b]
    apply continuousOn_const.div (by fun_prop)
    intro y hy
    exact mul_ne_zero (zero_lt_one.trans_le hy.1).ne' (sub_pos.2 (hy.2.trans_lt hbr)).ne'
  have hcalc : (∫ y in 1..b, r / (y * (r - y))) = log b + log r + log (r - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log y - log (r - y)) ?_ hi]
    · rw [show r - b = 1 / r by dsimp [b]; ring, log_one, log_div one_ne_zero hr₀.ne', log_one]
      ring
    · intro y hy
      rw [uIcc_of_le h₁b] at hy
      have hy₀ : 0 < y := zero_lt_one.trans_le hy.1
      have hgap' : 0 < r - y := sub_pos.2 (hy.2.trans_lt hbr)
      have hd : HasDerivAt (fun y : ℝ => log y - log (r - y))
          (y⁻¹ - (r - y)⁻¹ * (-1)) y :=
        (Real.hasDerivAt_log hy₀.ne').sub
          ((Real.hasDerivAt_log hgap'.ne').comp y ((hasDerivAt_id y).const_sub r))
      convert hd using 1
      field_simp
      ring
  have hlog : log (r / 2) = log r - log 2 := log_div hr₀.ne' two_ne_zero
  have hlb := log_le_log (by positivity : 0 < r / 2) hb
  have hl1 := log_le_log (by positivity : 0 < r / 2) (show r / 2 ≤ r - 1 by linarith)
  have hub := log_le_log hb₀ hbr.le
  have hu1 := log_le_log hgap (show r - 1 ≤ r by linarith)
  rw [hcalc]
  constructor <;> linarith

private theorem integral_explosionGreen_correction {r : ℝ} (hr : 2 ≤ r) :
    let b := r - 1 / r
    let C := 1 / 2 + 1 / √π
    let I := ∫ y in (0 : ℝ)..b, r / (r - y) * (y * explosionGreen 0 y)
    3 * log r - (2 * log 2 + 10 * C) ≤ I ∧ I ≤ 3 * log r + 4 * exp 1 := by
  dsimp only
  set b := r - 1 / r
  set C : ℝ := 1 / 2 + 1 / √π
  let q (y : ℝ) := r / (r - y) * (y * explosionGreen 0 y)
  let k (y : ℝ) := r / (y * (r - y))
  have hr₀ : 0 < r := by linarith
  have hC : 0 < C := by positivity
  have hrhalf : 1 ≤ r / 2 := by linarith
  have hb : r / 2 ≤ b := by
    have : 1 / r ≤ r / 2 := (div_le_iff₀ hr₀).2 (by nlinarith)
    dsimp [b]
    linarith
  have h₁b := hrhalf.trans hb
  have hbr : b < r := sub_lt_self _ (by positivity)
  have hq (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ b) :
      IntervalIntegrable q volume a c := by
    have hcont : ContinuousOn (fun y : ℝ => (r / (r - y)) * y) (uIcc a c) := by
      rw [uIcc_of_le hac]
      have hd : ContinuousOn (fun y : ℝ => r / (r - y)) (Icc a c) :=
        continuousOn_const.div (by fun_prop) (fun y hy =>
          (sub_pos.2 (hy.2.trans_lt (hc.trans_lt hbr))).ne')
      exact hd.mul continuous_id.continuousOn
    simpa only [q, mul_left_comm, mul_comm, mul_assoc] using
      (intervalIntegrable_explosionGreen ha hac).mul_continuousOn hcont
  have hk (a c : ℝ) (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ b) :
      IntervalIntegrable k volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hac]
    apply continuousOn_const.div (by fun_prop)
    intro y hy
    exact mul_ne_zero (zero_lt_one.trans_le (ha.trans hy.1)).ne'
      (sub_pos.2 (hy.2.trans_lt (hc.trans_lt hbr))).ne'
  have hnearNonneg : 0 ≤ ∫ y in (0 : ℝ)..1, q y := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro y hy
    rcases hy.1.eq_or_lt with h | h
    · simp [q, ← h]
    · have := explosionGreen_nonneg y h
      have hgap : 0 < r - y := by linarith [hy.2]
      exact mul_nonneg (div_nonneg hr₀.le hgap.le) (mul_nonneg h.le this)
  have hnear : (∫ y in (0 : ℝ)..1, q y) ≤ 4 * exp 1 := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, 4 * exp 1 :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hq 0 1 le_rfl zero_le_one h₁b)
          intervalIntegrable_const (fun y hy => by
            have hgap : 0 < r - y := by linarith [hy.2]
            have h₁ : r / (r - y) ≤ 2 := (div_le_iff₀ hgap).2 (by linarith [hy.2])
            have h₂ := explosionGreen_le_near y hy.1 hy.2.le
            have h₃ := explosionGreen_nonneg y hy.1
            have hy₀ := hy.1
            dsimp [q]
            calc
              _ ≤ 2 * (1 * (2 * exp 1)) := by
                gcongr
                exact hy.2.le
              _ = _ := by ring)
      _ = _ := by simp
  have hdiff (y : ℝ) (hy : 1 ≤ y) (hyb : y ≤ b) :
      0 ≤ k y - q y ∧ k y - q y ≤ r / (r - y) * (C / y ^ 3) := by
    have hy₀ := zero_lt_one.trans_le hy
    have hgap := sub_pos.2 (hyb.trans_lt hbr)
    have he : k y - q y = r / (r - y) * (1 / y - y * explosionGreen 0 y) := by
      dsimp [q, k]
      field_simp [hy₀.ne', hgap.ne']
    rw [he]
    have hh := explosionGreen_approx hy
    exact ⟨mul_nonneg (by positivity) hh.1, mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩
  have hfar_upper : (∫ y in 1..b, q y) ≤ ∫ y in 1..b, k y :=
    intervalIntegral.integral_mono_on_of_le_Ioo h₁b (hq 1 b zero_le_one h₁b le_rfl)
      (hk 1 b le_rfl h₁b le_rfl) (fun y hy => sub_nonneg.mp (hdiff y hy.1.le hy.2.le).1)
  have hleft : (∫ y in 1..r / 2, k y - q y) ≤ 2 * C := by
    have hpow := integral_inv_sq_Ioi one_pos
    have hpi : IntervalIntegrable (fun y : ℝ => 1 / y ^ 2) volume 1 (r / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrhalf]
      exact hpow.1.mono_set (fun _ hy => hy.1)
    calc
      _ ≤ ∫ y in 1..r / 2, (2 * C) * (1 / y ^ 2) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hrhalf
          ((hk 1 (r / 2) le_rfl hrhalf hb).sub (hq 1 (r / 2) zero_le_one hrhalf hb))
          (hpi.const_mul _) (fun y hy => ?_)
        refine (hdiff y hy.1.le (hy.2.le.trans hb)).2.trans ?_
        have hg : 0 < r - y := by linarith [hy.2]
        have h₁ : r / (r - y) ≤ 2 := (div_le_iff₀ hg).2 (by linarith [hy.2])
        have hy₀ := zero_lt_one.trans hy.1
        have h₂ : C / y ^ 3 ≤ C / y ^ 2 := by
          apply div_le_div_of_nonneg_left hC.le (by positivity)
          have hy' : 1 ≤ y := hy.1.le
          calc
            y ^ 2 = 1 * y ^ 2 := by ring
            _ ≤ y * y ^ 2 := by gcongr
            _ = _ := by ring
        calc
          _ ≤ 2 * (C / y ^ 2) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hrhalf]
        have he : (∫ y in Ioc (1 : ℝ) (r / 2), 1 / y ^ 2) ≤ (∫ y in Ioi (1 : ℝ), 1 / y ^ 2) :=
          setIntegral_mono_set hpow.1 (ae_of_all _ (fun _ => by positivity))
            (ae_of_all _ (fun _ hy => hy.1))
        rw [hpow.2, div_one] at he
        simpa using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * C)
  have hright : (∫ y in r / 2..b, k y - q y) ≤ 8 * C := by
    calc
      _ ≤ ∫ _ in r / 2..b, 8 * C / r := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hb
          ((hk (r / 2) b hrhalf hb le_rfl).sub (hq (r / 2) b (by positivity) hb le_rfl))
          intervalIntegrable_const (fun y hy => ?_)
        refine (hdiff y (hrhalf.trans hy.1.le) hy.2.le).2.trans ?_
        have hy₀ : 0 < y := by linarith [hy.1]
        have hgap := sub_pos.2 (hy.2.trans hbr)
        have hgap' : 1 / r ≤ r - y := by dsimp [b] at hy; linarith [hy.2]
        have h₁ : r / (r - y) ≤ r ^ 2 := by
          calc
            _ ≤ r / (1 / r) := div_le_div_of_nonneg_left hr₀.le (by positivity) hgap'
            _ = _ := by field_simp
        have h₂ : C / y ^ 3 ≤ C / (r / 2) ^ 3 := by
          gcongr
          exact hy.1.le
        calc
          _ ≤ r ^ 2 * (C / (r / 2) ^ 3) := by gcongr
          _ = _ := by field_simp; ring
      _ ≤ _ := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        calc
          _ ≤ r * (8 * C / r) := by
            gcongr
            linarith [hbr.le]
          _ = _ := by field_simp
  have hfar_lower : (∫ y in 1..b, k y) - (∫ y in 1..b, q y) ≤ 10 * C := by
    rw [← intervalIntegral.integral_sub (hk 1 b le_rfl h₁b le_rfl)
      (hq 1 b zero_le_one h₁b le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
        ((hk 1 (r / 2) le_rfl hrhalf hb).sub (hq 1 (r / 2) zero_le_one hrhalf hb))
        ((hk (r / 2) b hrhalf hb le_rfl).sub (hq (r / 2) b (by positivity) hb le_rfl))]
    linarith
  have hlog := integral_logarithmic_kernel hr
  change 3 * log r - (2 * log 2 + 10 * C) ≤ (∫ y in (0 : ℝ)..b, q y) ∧
    (∫ y in (0 : ℝ)..b, q y) ≤ 3 * log r + 4 * exp 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq 0 1 le_rfl zero_le_one h₁b) (hq 1 b zero_le_one h₁b le_rfl)]
  exact ⟨by linarith [hlog.1], by linarith [hlog.2]⟩

/-- Removing a terminal interval of width `1 / r` leaves a logarithmic kernel with bounded
error after multiplication by `r`. -/
private theorem rescaled_sweepMeanTime_bound :
    ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
      |r * (r * sweepMeanTime (r ^ 2) 0 - meanExplosionTime) - 3 * log r| ≤ C := by
  refine ⟨2 * log 2 + 10 * (1 / 2 + 1 / √π) + (2 / √π + 2) + 2 + (4 * exp 1 + 4), ?_⟩
  intro r hr
  set b := r - 1 / r
  let g := explosionGreen 0
  let w (y : ℝ) := g y / (1 - y / r)
  let e (y : ℝ) := w y - rescaledSweepGreen r y
  let q (y : ℝ) := r / (r - y) * (y * g y)
  have hr₀ : 0 < r := by linarith
  have hrhalf : 1 ≤ r / 2 := by linarith
  have hb : r / 2 ≤ b := by
    have : 1 / r ≤ r / 2 := (div_le_iff₀ hr₀).2 (by nlinarith)
    dsimp [b]
    linarith
  have hb₀ : 0 < b := zero_lt_one.trans_le (hrhalf.trans hb)
  have hbr : b < r := sub_lt_self _ (by positivity)
  have hg := intervalIntegrable_explosionGreen hb₀.le (le_refl b)
  have hg₀ := intervalIntegrable_explosionGreen (a := 0) le_rfl hb₀.le
  have hw := intervalIntegrable_explosionGreen_weight (a := 0) le_rfl hb₀.le hbr
  have hG := rescaledSweepGreen_intervalIntegrable hr₀
  have hGb : IntervalIntegrable (rescaledSweepGreen r) volume 0 b :=
    hG.mono_set (by rw [uIcc_of_le hb₀.le, uIcc_of_le hr₀.le]; exact Icc_subset_Icc_right hbr.le)
  have hGr : IntervalIntegrable (rescaledSweepGreen r) volume b r :=
    hG.mono_set (by rw [uIcc_of_le hbr.le, uIcc_of_le hr₀.le]; exact Icc_subset_Icc_left hb₀.le)
  have he : (∫ y in (0 : ℝ)..b, e y) = (∫ y in (0 : ℝ)..b, w y) -
      (∫ y in (0 : ℝ)..b, rescaledSweepGreen r y) := intervalIntegral.integral_sub hw hGb
  have hq : (∫ y in (0 : ℝ)..b, q y) = r * ((∫ y in (0 : ℝ)..b, w y) -
      (∫ y in (0 : ℝ)..b, g y)) := by
    rw [← intervalIntegral.integral_sub hw hg₀, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hb₀.le] at hy
    have hy' := hy.2.trans_lt hbr
    dsimp [w, q]
    rw [show 1 - y / r = (r - y) / r by field_simp]
    field_simp [hr₀.ne', (sub_pos.2 hy').ne']
    ring
  have hmean : r * (r * sweepMeanTime (r ^ 2) 0 - meanExplosionTime) =
      (∫ y in (0 : ℝ)..b, q y) - r * (∫ y in (0 : ℝ)..b, e y) +
      r * (∫ y in b..r, rescaledSweepGreen r y) - r * (∫ y in Ioi b, g y) := by
    rw [mul_sweepMeanTime_eq hr₀, ← intervalIntegral.integral_add_adjacent_intervals hGb hGr,
      hq, he]
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi integrable_explosionGreen hb₀.le
    change meanExplosionTime - (∫ y in Ioi b, g y) = ∫ y in (0 : ℝ)..b, g y at hsplit
    rw [← hsplit]
    ring
  have hbnd := integral_explosionGreen_correction hr
  have hcut := integral_rescaledSweepGreen_error hr
  have hend := integral_rescaledSweepGreen_near_end hr
  have htail := integral_explosionGreen_tail hb₀
  have hE₀ := mul_nonneg hr₀.le hcut.1
  have hE₁ := mul_le_mul_of_nonneg_left hcut.2 hr₀.le
  have hN₀ := mul_nonneg hr₀.le hend.1
  have hN₁ := mul_le_mul_of_nonneg_left hend.2 hr₀.le
  have hT₀ := mul_nonneg hr₀.le htail.1
  have hT₁ : r * (∫ y in Ioi b, g y) ≤ 2 := by
    calc
      _ ≤ r * (1 / b) := mul_le_mul_of_nonneg_left htail.2 hr₀.le
      _ = r / b := by ring
      _ ≤ 2 := (div_le_iff₀ hb₀).2 (by linarith)
  have hcancel (c : ℝ) : r * (c / r) = c := by field_simp
  rw [hcancel] at hE₁ hN₁
  have hC₀ : 0 ≤ 2 * log 2 + 10 * (1 / 2 + 1 / √π) + (2 / √π + 2) + 2 := by positivity
  have hC₁ : 0 ≤ 4 * exp 1 + 4 := by positivity
  rw [hmean, abs_le]
  exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩

private theorem sweepMeanTime_recessive_asymptotic :
    (fun α => sweepMeanTime α 0 - 4 * Real.catalanConstant / √π * (1 / √α))
      ~[atTop] fun α => 3 * log α / (2 * α) := by
  obtain ⟨C, hC⟩ := rescaled_sweepMeanTime_bound
  let e (r : ℝ) := r * (r * sweepMeanTime (r ^ 2) 0 - meanExplosionTime) - 3 * log r
  have hlog : Tendsto (fun r : ℝ => 3 * log r) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have ht : Tendsto (fun r => e r / (3 * log r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hlog)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    have hl : 0 < 3 * log r := mul_pos (by norm_num) (log_pos (by linarith))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hC r hr) hl.le
  have hs : Tendsto (fun α : ℝ => √α) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun α hα => ?_⟩
    exact (le_abs_self b).trans ((sqrt_sq_eq_abs b).symm ▸ sqrt_le_sqrt hα)
  apply isEquivalent_of_tendsto_one
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (ht.comp hs)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with α hα
  have ha : 0 < α := by linarith
  have hαlog := log_pos (show 1 < α by linarith)
  have hsq := sq_sqrt ha.le
  have hsqrt := sqrt_pos.2 ha
  have hl : log α = 2 * log √α := by
    rw [← hsq, Real.log_pow]
    norm_num
  dsimp [e]
  rw [hsq, meanExplosionTime_eq, hl]
  field_simp [hsqrt.ne', ha.ne', (show log √α ≠ 0 by linarith)]
  rw [← hsq, sqrt_sq hsqrt.le]
  ring

/-! ## Variance asymptotics on the rescaled triangle -/

private theorem continuous_explosionScale : Continuous explosionScale := by
  unfold explosionScale
  exact intervalIntegral.continuous_primitive
    (fun a b => (by fun_prop : Continuous (fun t : ℝ => exp (-t ^ 2))).intervalIntegrable a b) 0

private noncomputable def lowerGreen (L x y : ℝ) : ℝ :=
  2 * (1 - explosionScale x / L) * (explosionScale y / explosionScale x) *
    (explosionScale y / (y * exp (-y ^ 2)))

private noncomputable def finiteLowerGreen (r x y : ℝ) : ℝ :=
  lowerGreen (explosionScale r) x y / (1 - y / r)

private theorem lowerGreen_nonneg {L x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hL : explosionScale x ≤ L) : 0 ≤ lowerGreen L x y := by
  have hSx := explosionScale_pos (hy.trans_le hyx)
  have hSy := explosionScale_pos hy
  have hL₀ := hSx.trans_le hL
  have h := sub_nonneg.mpr ((div_le_one hL₀).2 hL)
  unfold lowerGreen
  positivity

private theorem lowerGreen_mono_scale {L M x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hL : explosionScale x ≤ L) (hLM : L ≤ M) :
    lowerGreen L x y ≤ lowerGreen M x y := by
  have hSx := explosionScale_pos (hy.trans_le hyx)
  have hSy := explosionScale_pos hy
  have hL₀ := hSx.trans_le hL
  unfold lowerGreen
  gcongr

private theorem lowerGreen_le_diagonal {L x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hL : explosionScale x ≤ L) : lowerGreen L x y ≤ lowerGreen L y y := by
  have hSx := explosionScale_pos (hy.trans_le hyx)
  have hSy := explosionScale_pos hy
  have hL₀ := hSx.trans_le hL
  have hSyx := explosionScale_mono hyx
  have h₁ : 0 ≤ 1 - explosionScale x / L := sub_nonneg.mpr ((div_le_one hL₀).2 hL)
  have h₂ : 0 ≤ 1 - explosionScale y / L :=
    sub_nonneg.mpr ((div_le_one hL₀).2 (hSyx.trans hL))
  have h₃ : explosionScale y / explosionScale x ≤ explosionScale y / explosionScale y :=
    div_le_div_of_nonneg_left hSy.le hSy hSyx
  unfold lowerGreen
  gcongr

private theorem rescaledSweepGreen_eq_finiteLowerGreen {r y : ℝ} (hy : 0 < y)
    (hyr : y < r) : rescaledSweepGreen r y = finiteLowerGreen r y y := by
  have hr := hy.trans hyr
  have hSx := (explosionScale_pos hr).ne'
  have hSy := (explosionScale_pos hy).ne'
  have hw := (sub_pos.2 ((div_lt_one hr).2 hyr)).ne'
  rw [rescaledSweepGreen_eq hy hyr, finiteLowerGreen, lowerGreen]
  field_simp [hSx, hSy, hy.ne', hw, exp_ne_zero]

private theorem rescaledSweepGreen_from_eq {r x y : ℝ} (hy : 0 < y) (hyx : y < x)
    (hxr : x < r) :
    sweepGreen (r ^ 2) 0 (x / r) (y / r) = finiteLowerGreen r x y := by
  have hx := hy.trans hyx
  have hr := hx.trans hxr
  have hy' := hyx.trans hxr
  have hr2 := sq_pos_of_pos hr
  have hd : r ^ 2 * (y / r) ^ 2 = y ^ 2 := by field_simp
  have hSx := (explosionScale_pos hx).ne'
  have hSr := (explosionScale_pos hr).ne'
  have hw := (sub_pos.2 ((div_lt_one hr).2 hy')).ne'
  rw [sweepGreen, ite_eq_right (not_le.2 (div_lt_div_of_pos_right hyx hr))]
  simp only [sweepScale_zero_eq hr2, sqrt_sq hr.le, mul_one,
    mul_div_cancel₀ _ hr.ne', sweepScaleDensity, mul_zero, zero_mul, zero_add, sub_zero, mul_one,
    hd, finiteLowerGreen, lowerGreen]
  field_simp [hr.ne', hSx, hSr, hy.ne', hw, exp_ne_zero]

private theorem explosionGreen_eq_lowerGreen {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    explosionGreen x y = lowerGreen (√π / 2) x y := by
  have hSx := (explosionScale_pos (hy.trans hyx)).ne'
  rw [explosionGreen, ite_eq_right (not_le.2 hyx), gaussian_tail_eq x (hy.trans hyx).le, lowerGreen]
  field_simp [hSx, hy.ne', (sqrt_pos.2 pi_pos).ne', exp_ne_zero]
  ring

private theorem explosionGreen_initial_eq_lowerGreen {y : ℝ} (hy : 0 < y) :
    explosionGreen 0 y = lowerGreen (√π / 2) y y := by
  have hS := (explosionScale_pos hy).ne'
  rw [explosionGreen, ite_eq_left hy.le, gaussian_tail_eq y hy.le, lowerGreen]
  field_simp [hS, hy.ne', (sqrt_pos.2 pi_pos).ne', exp_ne_zero]
  ring

private theorem finiteLowerGreen_nonneg {r x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hxr : x < r) :
    0 ≤ finiteLowerGreen r x y := by
  have hr := (hy.trans_le hyx).trans hxr
  have hw := sub_pos.2 ((div_lt_one hr).2 (hyx.trans_lt hxr))
  exact div_nonneg (lowerGreen_nonneg hy hyx (explosionScale_mono hxr.le)) hw.le

private theorem finiteLowerGreen_le_initial {r x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hxr : x < r) : finiteLowerGreen r x y ≤ rescaledSweepGreen r y := by
  have hr := (hy.trans_le hyx).trans hxr
  have hyr := hyx.trans_lt hxr
  rw [rescaledSweepGreen_eq_finiteLowerGreen hy hyr, finiteLowerGreen, finiteLowerGreen]
  exact div_le_div_of_nonneg_right (lowerGreen_le_diagonal hy hyx (explosionScale_mono hxr.le))
    (sub_pos.2 ((div_lt_one hr).2 hyr)).le

private theorem finiteLowerGreen_le_explosionGreen {r x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hxr : x < r) (hyr : y ≤ r / 2) :
    finiteLowerGreen r x y ≤ 2 * explosionGreen 0 y := by
  have hr := (hy.trans_le hyx).trans hxr
  have h₁ := lowerGreen_le_diagonal hy hyx (explosionScale_mono hxr.le)
  have h₂ := lowerGreen_mono_scale hy le_rfl
    (explosionScale_mono (hyx.trans hxr.le)) (explosionScale_bounds r hr.le).2.2
  have h₃ : (1 : ℝ) / 2 ≤ 1 - y / r := by
    have := (div_le_iff₀ hr).2 (show y ≤ 1 / 2 * r by linarith)
    linarith
  have hg := explosionGreen_nonneg y hy
  rw [← explosionGreen_initial_eq_lowerGreen hy] at h₂
  unfold finiteLowerGreen
  calc
    _ ≤ explosionGreen 0 y / (1 - y / r) := by
      exact div_le_div_of_nonneg_right (h₁.trans h₂) (by linarith)
    _ ≤ explosionGreen 0 y / (1 / 2) := div_le_div_of_nonneg_left hg (by norm_num) h₃
    _ = _ := by ring

private theorem tendsto_finiteLowerGreen (x y : ℝ) :
    Tendsto (fun r => finiteLowerGreen r x y) atTop (𝓝 (lowerGreen (√π / 2) x y)) := by
  have hpi : √π / 2 ≠ 0 := by positivity
  have hc : Tendsto (fun r => 1 - explosionScale x / explosionScale r) atTop
      (𝓝 (1 - explosionScale x / (√π / 2))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_explosionScale hpi)
  have h₂ := hc.const_mul (2 : ℝ)
  have h₃ := h₂.mul_const (explosionScale y / explosionScale x)
  have hh := h₃.mul_const (explosionScale y / (y * exp (-y ^ 2)))
  have hw : Tendsto (fun r : ℝ => 1 - y / r) atTop (𝓝 1) := by
    simpa only [sub_zero, id_eq] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id))
  change Tendsto ((fun r => lowerGreen (explosionScale r) x y) / (fun r => 1 - y / r)) atTop
    (𝓝 (lowerGreen (√π / 2) x y))
  simpa only [div_one, lowerGreen] using hh.div hw one_ne_zero

private theorem measurable_lowerGreen_prod (L : ℝ) :
    Measurable (fun p : ℝ × ℝ => lowerGreen L p.1 p.2) := by
  have h := continuous_explosionScale.measurable
  unfold lowerGreen
  fun_prop

private theorem measurable_finiteLowerGreen_prod (r : ℝ) :
    Measurable (fun p : ℝ × ℝ => finiteLowerGreen r p.1 p.2) := by
  have h := measurable_lowerGreen_prod (explosionScale r)
  unfold finiteLowerGreen
  fun_prop

private noncomputable def lowerGreenSlice (g : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioo 0 x, g x y

private theorem measurable_lowerGreenSlice {g : ℝ → ℝ → ℝ}
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) : Measurable (lowerGreenSlice g) := by
  let s : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hs : MeasurableSet s :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hh := (hg.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)
  have he : lowerGreenSlice g = fun x => ∫ y, s.indicator (fun p => g p.1 p.2) (x, y) := by
    funext x
    simp only [lowerGreenSlice, ← integral_indicator measurableSet_Ioo]
    congr 1
  rw [he]
  exact hh.measurable

private theorem finiteLowerGreen_integrableOn_diagonal {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => finiteLowerGreen r x x) (Ioo 0 r) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).1
    (rescaledSweepGreen_intervalIntegrable hr)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact rescaledSweepGreen_eq_finiteLowerGreen hx.1 hx.2

private theorem integral_finiteLowerGreen_diagonal {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioo 0 r, finiteLowerGreen r x x) = r * sweepMeanTime (r ^ 2) 0 := by
  rw [mul_sweepMeanTime_eq hr, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun x hx =>
    (rescaledSweepGreen_eq_finiteLowerGreen hx.1 hx.2).symm)

private theorem lowerGreen_integrableOn_diagonal :
    IntegrableOn (fun x => lowerGreen (√π / 2) x x) (Ioi 0) := by
  refine integrable_explosionGreen.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact explosionGreen_initial_eq_lowerGreen hx

private theorem integral_lowerGreen_diagonal :
    (∫ x in Ioi 0, lowerGreen (√π / 2) x x) = meanExplosionTime :=
  setIntegral_congr_fun measurableSet_Ioi (fun _ hx =>
    (explosionGreen_initial_eq_lowerGreen hx).symm)

private theorem lowerGreenSlice_bound {r x : ℝ} (hx : 0 < x) (hxr : x < r) :
    0 ≤ lowerGreenSlice (finiteLowerGreen r) x ∧
      lowerGreenSlice (finiteLowerGreen r) x ≤ r * sweepMeanTime (r ^ 2) 0 := by
  have hr := hx.trans hxr
  have hi := finiteLowerGreen_integrableOn_diagonal hr
  have hs : Ioo 0 x ⊆ Ioo 0 r := Ioo_subset_Ioo_right hxr.le
  have hg : IntegrableOn (finiteLowerGreen r x) (Ioo 0 x) := by
    apply (hi.mono_set hs).mono'
      (((measurable_finiteLowerGreen_prod r).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    change ‖finiteLowerGreen r x y‖ ≤ finiteLowerGreen r y y
    rw [Real.norm_eq_abs, abs_of_nonneg (finiteLowerGreen_nonneg hy.1 hy.2.le hxr)]
    rw [← rescaledSweepGreen_eq_finiteLowerGreen hy.1 (hy.2.trans hxr)]
    exact finiteLowerGreen_le_initial hy.1 hy.2.le hxr
  refine ⟨setIntegral_nonneg measurableSet_Ioo (fun y hy =>
    finiteLowerGreen_nonneg hy.1 hy.2.le hxr), ?_⟩
  rw [← integral_finiteLowerGreen_diagonal hr]
  exact (setIntegral_mono_on hg (hi.mono_set hs) measurableSet_Ioo (fun y hy => by
    rw [← rescaledSweepGreen_eq_finiteLowerGreen hy.1 (hy.2.trans hxr)]
    exact finiteLowerGreen_le_initial hy.1 hy.2.le hxr)).trans
    (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy =>
      finiteLowerGreen_nonneg hy.1 le_rfl hy.2)) (ae_of_all _ hs))

private theorem tendsto_lowerGreenSlice {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r => lowerGreenSlice (finiteLowerGreen r) x) atTop
      (𝓝 (lowerGreenSlice (lowerGreen (√π / 2)) x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo 0 x)) (fun y => 2 * explosionGreen 0 y)
  · exact Eventually.of_forall fun r =>
      ((measurable_finiteLowerGreen_prod r).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (2 * x)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hxr : x < r := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (finiteLowerGreen_nonneg hy.1 hy.2.le hxr)]
    exact finiteLowerGreen_le_explosionGreen hy.1 hy.2.le hxr (by linarith [hy.2])
  · exact (integrable_explosionGreen.mono_set Ioo_subset_Ioi_self).const_mul _
  · exact ae_of_all _ fun y => tendsto_finiteLowerGreen x y

private theorem tendsto_rescaled_sweepMeanTime :
    Tendsto (fun r => r * sweepMeanTime (r ^ 2) 0) atTop (𝓝 meanExplosionTime) := by
  obtain ⟨C, hC⟩ := rescaled_sweepMeanTime_bound
  let e (r : ℝ) := r * (r * sweepMeanTime (r ^ 2) 0 - meanExplosionTime) - 3 * log r
  have he : Tendsto (fun r : ℝ => e r / r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    have hr₀ : 0 < r := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr₀]
    exact div_le_div_of_nonneg_right (hC r hr) hr₀.le
  have hl : Tendsto (fun r : ℝ => 3 * (log r / r)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 3
  have ht := (he.add hl).const_add meanExplosionTime
  simp only [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp [e]
  field_simp
  ring

private theorem tendsto_truncated_finiteLowerGreen {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ r, Measurable (u r))
    (hbound : ∀ᶠ r in atTop, ∀ x ∈ Ioo 0 (r / 2), 0 ≤ u r x ∧ u r x ≤ B)
    (hlim : ∀ x > 0, Tendsto (fun r => u r x) atTop (𝓝 (v x))) :
    Tendsto (fun r => ∫ x in Ioo 0 (r / 2), finiteLowerGreen r x x * u r x) atTop
      (𝓝 (∫ x in Ioi 0, lowerGreen (√π / 2) x x * v x)) := by
  simp_rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ioi 0).indicator (fun x => 2 * B * explosionGreen 0 x)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun r =>
      (((measurable_finiteLowerGreen_prod r).comp (measurable_id.prodMk measurable_id)).mul
        (hu r)).aestronglyMeasurable.indicator measurableSet_Ioo
  · filter_upwards [eventually_gt_atTop 0, hbound] with r hr hbound'
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Ioo 0 (r / 2)
    · have hxr : x < r := by linarith [hx.2]
      have h₁ := finiteLowerGreen_le_explosionGreen hx.1 le_rfl hxr hx.2.le
      have h₂ := finiteLowerGreen_nonneg hx.1 le_rfl hxr
      rcases hbound' x hx with ⟨hu₀, huB⟩
      rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx.1),
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₂ hu₀)]
      calc
        _ ≤ (2 * explosionGreen 0 x) * B :=
          mul_le_mul h₁ huB hu₀ (mul_nonneg zero_le_two (explosionGreen_nonneg x hx.1))
        _ = _ := by ring
    · rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun x hx =>
        mul_nonneg (mul_nonneg zero_le_two hB) (explosionGreen_nonneg x hx)) x
  · have hi : IntegrableOn (fun x => 2 * B * explosionGreen 0 x) (Ioi 0) :=
      integrable_explosionGreen.const_mul _
    exact hi.integrable_indicator measurableSet_Ioi
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
      refine ((tendsto_finiteLowerGreen x x).mul (hlim x hx)).congr' ?_
      filter_upwards [eventually_gt_atTop (2 * x)] with r hr
      rw [indicator_of_mem (show x ∈ Ioo (0 : ℝ) (r / 2) from ⟨hx, by linarith⟩)]
    · have he : (fun r : ℝ => (Ioo 0 (r / 2)).indicator
          (fun y => finiteLowerGreen r y y * u r y) x) = fun _ => 0 := by
        funext r
        rw [indicator_of_notMem (show x ∉ Ioo 0 (r / 2) from fun h => hx h.1)]
      rw [he, indicator_of_notMem hx]
      exact tendsto_const_nhds

private theorem rescaled_sweepTimeVariance_eq {r : ℝ} (hr : 0 < r) :
    r ^ 2 * sweepTimeVariance (r ^ 2) 0 =
      2 * ∫ x in Ioo 0 r, finiteLowerGreen r x x * lowerGreenSlice (finiteLowerGreen r) x := by
  let f (x : ℝ) := ∫ y in (0 : ℝ)..x,
    rescaledSweepGreen r x * sweepGreen (r ^ 2) 0 (x / r) (y / r)
  have hin (x : ℝ) : (∫ y in (0 : ℝ)..x,
      sweepGreen (r ^ 2) 0 0 x * sweepGreen (r ^ 2) 0 x y) = r⁻¹ * f (r * x) := by
    have hh := intervalIntegral.integral_comp_mul_left (a := 0) (b := x)
      (fun y => rescaledSweepGreen r (r * x) * sweepGreen (r ^ 2) 0 (r * x / r) (y / r)) hr.ne'
    simpa only [f, rescaledSweepGreen, mul_zero, mul_div_cancel_left₀ _ hr.ne', smul_eq_mul]
      using hh
  have hout := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f hr.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hout
  unfold sweepTimeVariance
  simp_rw [hin]
  rw [intervalIntegral.integral_const_mul, hout]
  have hf : (∫ x in (0 : ℝ)..r, f x) =
      ∫ x in Ioo 0 r, finiteLowerGreen r x x * lowerGreenSlice (finiteLowerGreen r) x := by
    rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul, rescaledSweepGreen_eq_finiteLowerGreen hx.1 hx.2,
      lowerGreenSlice, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun y hy =>
      rescaledSweepGreen_from_eq hy.1 hy.2 hx.2)
  rw [hf]
  field_simp

private theorem explosionScale_lt_limit {x : ℝ} (hx : 0 ≤ x) :
    explosionScale x < √π / 2 := by
  have hi : IntegrableOn (fun t : ℝ => exp (-t ^ 2)) (Ioi x) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi x)
  have htail : 0 < gaussianTail x := by
    unfold gaussianTail
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => (exp_pos (-t ^ 2)).le) hi).2
    simp [Function.support, exp_ne_zero, Real.volume_Ioi]
  rw [gaussianTail, gaussian_tail_eq x hx] at htail
  linarith

private theorem lowerGreen_pos {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    0 < lowerGreen (√π / 2) x y := by
  have hx := hy.trans_le hyx
  have hsy := explosionScale_pos hy
  have hsx := explosionScale_pos hx
  have h₁ := sub_pos.2 ((div_lt_one (by positivity)).2 (explosionScale_lt_limit hx.le))
  unfold lowerGreen
  positivity

private theorem lowerGreenSlice_pos {x : ℝ} (hx : 0 < x) :
    0 < lowerGreenSlice (lowerGreen (√π / 2)) x := by
  have hi : IntegrableOn (lowerGreen (√π / 2) x) (Ioo 0 x) := by
    refine (lowerGreen_integrableOn_diagonal.mono_set Ioo_subset_Ioi_self).mono'
      (((measurable_lowerGreen_prod (√π / 2)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (lowerGreen_pos hy.1 hy.2.le)]
    exact lowerGreen_le_diagonal hy.1 hy.2.le (explosionScale_lt_limit hx.le).le
  unfold lowerGreenSlice
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy => (lowerGreen_pos hy.1 hy.2.le).le))
    hi).2
  have hs : Function.support (lowerGreen (√π / 2) x) ∩ Ioo 0 x = Ioo 0 x :=
    inter_eq_right.mpr (fun y hy => (lowerGreen_pos hy.1 hy.2.le).ne')
  rw [hs, Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hx

private theorem tendsto_rescaled_sweepTimeVariance :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun r => r ^ 2 * sweepTimeVariance (r ^ 2) 0) atTop (𝓝 c) := by
  let m (r : ℝ) := r * sweepMeanTime (r ^ 2) 0
  let f (r x : ℝ) := finiteLowerGreen r x x
  let g (x : ℝ) := lowerGreen (√π / 2) x x
  let u (r : ℝ) := lowerGreenSlice (finiteLowerGreen r)
  let v := lowerGreenSlice (lowerGreen (√π / 2))
  let B := meanExplosionTime + 1
  have hB : 0 < B := by
    have h : 0 ≤ meanExplosionTime :=
      setIntegral_nonneg measurableSet_Ioi (fun x hx => explosionGreen_nonneg x hx)
    linarith
  have hm : ∀ᶠ r in atTop, m r ≤ B :=
    ((tendsto_order.1 tendsto_rescaled_sweepMeanTime).2 B (by dsimp [B]; linarith)).mono
      (fun _ hr => hr.le)
  have hmass := tendsto_truncated_finiteLowerGreen (u := fun _ _ => 1) (v := fun _ => 1)
    (B := 1) zero_le_one (fun _ => measurable_const) (Eventually.of_forall fun _ _ _ =>
      ⟨zero_le_one, le_rfl⟩) (fun _ _ => tendsto_const_nhds)
  simp only [mul_one, integral_lowerGreen_diagonal] at hmass
  have hconv := tendsto_truncated_finiteLowerGreen (u := u) (v := v) hB.le
    (fun r => measurable_lowerGreenSlice (measurable_finiteLowerGreen_prod r)) (by
      filter_upwards [hm, eventually_gt_atTop 0] with r hmr hr x hx
      have hxr : x < r := by linarith [hx.2]
      exact ⟨(lowerGreenSlice_bound hx.1 hxr).1, (lowerGreenSlice_bound hx.1 hxr).2.trans hmr⟩)
    (fun _ hx => tendsto_lowerGreenSlice hx)
  have htail : Tendsto (fun r => m r - ∫ x in Ioo 0 (r / 2), f r x) atTop (𝓝 0) := by
    simpa only [sub_self] using tendsto_rescaled_sweepMeanTime.sub hmass
  have htruncate : Tendsto (fun r => (∫ x in Ioo 0 r, f r x * u r x) -
      ∫ x in Ioo 0 (r / 2), f r x * u r x) atTop (𝓝 0) := by
    have hlimit : Tendsto (fun r => B * (m r - ∫ x in Ioo 0 (r / 2), f r x)) atTop (𝓝 0) :=
      by simpa only [mul_zero] using htail.const_mul B
    refine squeeze_zero_norm' ?_ hlimit
    filter_upwards [hm, eventually_gt_atTop 0] with r hmr hr
    have hf := finiteLowerGreen_integrableOn_diagonal hr
    have ha : Ioo (0 : ℝ) (r / 2) ⊆ Ioo 0 r := Ioo_subset_Ioo_right (by linarith)
    let s := Ioo (0 : ℝ) r \ Ioo 0 (r / 2)
    have hs : MeasurableSet s := measurableSet_Ioo.diff measurableSet_Ioo
    have hs' : s ⊆ Ioo 0 r := sdiff_subset
    have hu := measurable_lowerGreenSlice (measurable_finiteLowerGreen_prod r)
    have hg : IntegrableOn (fun x => f r x * u r x) (Ioo 0 r) := by
      apply (hf.const_mul B).mono'
        ((((measurable_finiteLowerGreen_prod r).comp (measurable_id.prodMk measurable_id)).mul
          hu).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hf₀ := finiteLowerGreen_nonneg hx.1 le_rfl hx.2
      have hh := lowerGreenSlice_bound hx.1 hx.2
      change ‖f r x * u r x‖ ≤ B * f r x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf₀ hh.1), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hh.2.trans hmr) hf₀
    have hs₀ : (Ioo (0 : ℝ) (r / 2)) ∪ s = Ioo 0 r := union_sdiff_cancel ha
    have hd : Disjoint (Ioo (0 : ℝ) (r / 2)) s := disjoint_sdiff_right
    have hfadd := setIntegral_union hd hs (hf.mono_set ha) (hf.mono_set hs')
    have hgadd := setIntegral_union hd hs (hg.mono_set ha) (hg.mono_set hs')
    rw [hs₀, integral_finiteLowerGreen_diagonal hr] at hfadd
    rw [hs₀] at hgadd
    change m r = _ at hfadd
    rw [hgadd, add_sub_cancel_left, hfadd, add_sub_cancel_left]
    have hnn : 0 ≤ ∫ x in s, f r x * u r x :=
      setIntegral_nonneg hs (fun x hx => mul_nonneg
        (finiteLowerGreen_nonneg hx.1.1 le_rfl hx.1.2) (lowerGreenSlice_bound hx.1.1 hx.1.2).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← integral_const_mul]
    exact setIntegral_mono_on (hg.mono_set hs') ((hf.mono_set hs').const_mul B) hs (fun x hx => by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left ((lowerGreenSlice_bound hx.1.1 hx.1.2).2.trans hmr)
        (finiteLowerGreen_nonneg hx.1.1 le_rfl hx.1.2))
  have hconv' := htruncate.add hconv
  rw [zero_add] at hconv'
  have hconv'' : Tendsto (fun r => ∫ x in Ioo 0 r, f r x * u r x) atTop
      (𝓝 (∫ x in Ioi 0, g x * v x)) := by
    refine hconv'.congr' (Eventually.of_forall fun _ => ?_)
    exact sub_add_cancel _ _
  have hv : IntegrableOn (fun x => g x * v x) (Ioi 0) := by
    apply (lowerGreen_integrableOn_diagonal.const_mul B).mono'
      ((((measurable_lowerGreen_prod (√π / 2)).comp (measurable_id.prodMk measurable_id)).mul
        (measurable_lowerGreenSlice (measurable_lowerGreen_prod (√π / 2)))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    have huB : v x ≤ B := by
      apply le_of_tendsto (tendsto_lowerGreenSlice hx₀)
      filter_upwards [eventually_gt_atTop x, hm] with r hxr hmr
      exact (lowerGreenSlice_bound hx₀ hxr).2.trans hmr
    change ‖g x * v x‖ ≤ B * g x
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (lowerGreen_pos hx₀ le_rfl)
      (lowerGreenSlice_pos hx₀)), mul_comm B]
    exact mul_le_mul_of_nonneg_left huB (lowerGreen_pos hx₀ le_rfl).le
  have hc : 0 < ∫ x in Ioi 0, g x * v x := by
    have hp (x : ℝ) (hx : 0 < x) : 0 < g x * v x :=
      mul_pos (lowerGreen_pos hx le_rfl) (lowerGreenSlice_pos hx)
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hp x hx).le)) hv).2
    rw [inter_eq_right.mpr (show Ioi (0 : ℝ) ⊆ Function.support (fun x => g x * v x) from
      fun x hx => (hp x hx).ne'), Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  refine ⟨_, mul_pos zero_lt_two hc, (hconv''.const_mul 2).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (rescaled_sweepTimeVariance_eq hr).symm

private theorem sweepTimeVariance_recessive_asymptotic :
    ∃ c : ℝ, 0 < c ∧ (fun α => sweepTimeVariance α 0) ~[atTop] fun α => c / α := by
  obtain ⟨c, hc, h⟩ := tendsto_rescaled_sweepTimeVariance
  have hs : Tendsto (fun α : ℝ => √α) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun α hα => ?_⟩
    exact (le_abs_self b).trans ((sqrt_sq_eq_abs b).symm ▸ sqrt_le_sqrt hα)
  refine ⟨c, hc, isEquivalent_of_tendsto_one ?_⟩
  have hlim := (h.comp hs).div_const c
  rw [div_self hc.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  simp only [Pi.div_apply, Function.comp_apply, sq_sqrt hα.le]
  field_simp [hα.ne', hc.ne']

/-! ## The Poisson equation for smooth occupation rewards -/

private noncomputable def dilatedIntegral (k : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ k * u (x * t)

private theorem contDiff_dilatedIntegral (k : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (dilatedIntegral k u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let f (t y : ℝ) := t ^ k * u (y * t)
  let p (t y : ℝ) := t ^ k * (deriv u (y * t) * t)
  have hc := hu.continuous
  have hd := hu.continuous_deriv le_rfl
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry
    fun_prop
  have hp : Continuous (Function.uncurry p) := by
    unfold p Function.uncurry
    fun_prop
  have hf' (t y : ℝ) : HasDerivAt (f t) (p t y) y := by
    simpa only [f, p, Function.comp_apply, id_eq, one_mul] using
      (((hu.differentiable one_ne_zero _).hasDerivAt.comp y
        ((hasDerivAt_id y).mul_const t))).const_mul (t ^ k)
  have huv : ContDiffOn ℝ 1 (dilatedIntegral k u) (Icc (x - 1) (x + 1)) :=
    intervalIntegral.contDiffOn_one_integral_on_rectangle zero_le_one (by linarith)
      hf.continuousOn hp.continuousOn fun t _ y _ => (hf' t y).hasDerivWithinAt
  exact huv.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))

private theorem mul_dilatedIntegral (k : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    x ^ (k + 1) * dilatedIntegral k u x = ∫ t in (0 : ℝ)..x, t ^ k * u t := by
  by_cases hx : x = 0
  · simp [hx]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => t ^ k * u t) hx
  simp only [mul_pow, mul_zero, mul_one, smul_eq_mul, mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  change x ^ (k + 1) * (∫ t in (0 : ℝ)..1, t ^ k * u (x * t)) = _
  rw [pow_succ', mul_assoc, h, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

private noncomputable def sweepAverage (α : ℝ) : ℝ → ℝ :=
  dilatedIntegral 0 (sweepScaleDensity α 0)

private theorem sweepScale_eq_mul_sweepAverage (α x : ℝ) :
    sweepScale α 0 x = x * sweepAverage α x := by
  simpa [sweepScale, sweepAverage] using (mul_dilatedIntegral 0 (sweepScaleDensity α 0) x).symm

private theorem sweepAverage_pos (α x : ℝ) : 0 < sweepAverage α x := by
  unfold sweepAverage dilatedIntegral
  simp only [pow_zero, one_mul]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (((continuous_sweepScaleDensity α 0).comp (by fun_prop)).intervalIntegrable _ _)
    (fun _ _ => exp_pos _) zero_lt_one

private theorem contDiff_sweepAverage (α : ℝ) : ContDiff ℝ 1 (sweepAverage α) := by
  apply contDiff_dilatedIntegral
  unfold sweepScaleDensity
  fun_prop

private noncomputable def sweepSource (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sweepAverage α x ^ 2 / sweepScaleDensity α 0 x * g x

private noncomputable def sweepPotentialSlope (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * dilatedIntegral 1 (sweepSource α g) x * sweepScaleDensity α 0 x / sweepAverage α x ^ 2

private noncomputable def sweepPotential (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in x..1, sweepPotentialSlope α g t

private theorem contDiff_sweepSource (α : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (sweepSource α g) := by
  have hD : ContDiff ℝ 1 (sweepScaleDensity α 0) := by unfold sweepScaleDensity; fun_prop
  exact (((contDiff_sweepAverage α).pow 2).div hD (fun _ => exp_ne_zero _)).mul hg

private theorem contDiff_sweepPotentialSlope (α : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (sweepPotentialSlope α g) := by
  have hu := contDiff_dilatedIntegral 1 (contDiff_sweepSource α hg)
  have hD : ContDiff ℝ 1 (sweepScaleDensity α 0) := by unfold sweepScaleDensity; fun_prop
  exact ((contDiff_const.mul hu).mul hD).div ((contDiff_sweepAverage α).pow 2)
    (fun x => pow_ne_zero _ (sweepAverage_pos α x).ne')

private theorem hasDerivAt_sweepPotential (α : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt (sweepPotential α g) (-sweepPotentialSlope α g x) x := by
  have hc := (contDiff_sweepPotentialSlope α hg).continuous
  have he : sweepPotential α g = -(fun t : ℝ => ∫ y in (1 : ℝ)..t, sweepPotentialSlope α g y) := by
    funext t
    change (∫ y in t..1, sweepPotentialSlope α g y) =
      -(∫ y in (1 : ℝ)..t, sweepPotentialSlope α g y)
    rw [intervalIntegral.integral_symm]
  rw [he]
  exact (hc.integral_hasStrictDerivAt 1 x).hasDerivAt.neg

private theorem contDiff_sweepPotential (α : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (sweepPotential α g) := by
  have hd : deriv (sweepPotential α g) = fun x => -sweepPotentialSlope α g x := by
    funext x
    exact (hasDerivAt_sweepPotential α hg x).deriv
  change ContDiff ℝ (1 + 1) (sweepPotential α g)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_sweepPotential α hg x).differentiableAt, by simp, ?_⟩
  rw [hd]
  exact (contDiff_sweepPotentialSlope α hg).neg

private theorem sweepPotentialSlope_zero (α : ℝ) (g : ℝ → ℝ) :
    sweepPotentialSlope α g 0 = g 0 := by
  have ht : (∫ t in (0 : ℝ)..1, t * sweepSource α g 0) = sweepSource α g 0 / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  simp only [sweepPotentialSlope, dilatedIntegral, pow_one, zero_mul, ht]
  unfold sweepSource
  field_simp [(sweepAverage_pos α 0).ne', show sweepScaleDensity α 0 0 ≠ 0 from exp_ne_zero _]

private theorem sweepPotentialSlope_mul (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    sweepScale α 0 x ^ 2 / sweepScaleDensity α 0 x * sweepPotentialSlope α g x =
      2 * ∫ t in (0 : ℝ)..x, t * sweepSource α g t := by
  have h := mul_dilatedIntegral 1 (sweepSource α g) x
  simp only [pow_one] at h
  rw [sweepScale_eq_mul_sweepAverage, sweepPotentialSlope, ← h]
  field_simp [(sweepAverage_pos α x).ne', show sweepScaleDensity α 0 x ≠ 0 from exp_ne_zero _]
  ring

private theorem hasDerivAt_recessiveDensity (α x : ℝ) :
    HasDerivAt (sweepScaleDensity α 0) (-(2 * α * x) * sweepScaleDensity α 0 x) x := by
  have he : sweepScaleDensity α 0 = fun x => exp (-(α * x ^ 2)) := by
    funext x
    simp [sweepScaleDensity]
  rw [he]
  convert (((hasDerivAt_pow 2 x).const_mul α).neg.exp) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, Pi.neg_apply]
  ring

private theorem hasDerivAt_recessiveScale (α x : ℝ) :
    HasDerivAt (sweepScale α 0) (sweepScaleDensity α 0 x) x :=
  ((continuous_sweepScaleDensity α 0).integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem hasDerivAt_recessiveIntegratingFactor (α x : ℝ) :
    HasDerivAt (fun t => sweepScale α 0 t ^ 2 / sweepScaleDensity α 0 t)
      (2 * sweepScale α 0 x +
        2 * α * x * (sweepScale α 0 x ^ 2 / sweepScaleDensity α 0 x)) x := by
  have hd : sweepScaleDensity α 0 x ≠ 0 := exp_ne_zero _
  convert ((hasDerivAt_recessiveScale α x).pow 2).div (hasDerivAt_recessiveDensity α x) hd
    using 1
  simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, Pi.pow_apply]
  field_simp
  ring

private theorem diffusionGenerator_sweepPotential (α : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {x : ℝ} (hx : 0 ≤ x) :
    diffusionGenerator (conditionedSweepDrift α 0) (fun x => x * (1 - x))
      (sweepPotential α g) x = -((1 - x) * g x) := by
  have hder : deriv (sweepPotential α g) = -sweepPotentialSlope α g := by
    funext x
    exact (hasDerivAt_sweepPotential α hg x).deriv
  rcases hx.eq_or_lt with rfl | hx
  · simp [diffusionGenerator, conditionedSweepDrift, hder, sweepPotentialSlope_zero]
  let A := sweepScale α 0 x
  let D := sweepScaleDensity α 0 x
  let P := sweepPotentialSlope α g x
  have hA : 0 < A := sweepScale_pos α 0 hx
  have hD : 0 < D := exp_pos _
  have hP := (contDiff_sweepPotentialSlope α hg).differentiable one_ne_zero x
  let P' := deriv (sweepPotentialSlope α g) x
  have h := (hasDerivAt_recessiveIntegratingFactor α x).mul hP.hasDerivAt
  have hd : HasDerivAt (fun t => 2 * ∫ y in (0 : ℝ)..t, y * sweepSource α g y)
      (2 * (x * sweepSource α g x)) x := by
    have hc : Continuous (fun y => y * sweepSource α g y) :=
      continuous_id.mul (contDiff_sweepSource α hg).continuous
    exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul 2
  have he : (fun t => sweepScale α 0 t ^ 2 / sweepScaleDensity α 0 t *
      sweepPotentialSlope α g t) = fun t => 2 * ∫ y in (0 : ℝ)..t, y * sweepSource α g y :=
    funext (sweepPotentialSlope_mul α g)
  change HasDerivAt (fun t => sweepScale α 0 t ^ 2 / sweepScaleDensity α 0 t *
    sweepPotentialSlope α g t) _ x at h
  rw [he] at h
  have hEq := h.unique hd
  change (2 * A + 2 * α * x * (A ^ 2 / D)) * P + A ^ 2 / D * P' =
    2 * (x * sweepSource α g x) at hEq
  have hMain : x * P' + (2 * x * D / A + 2 * α * x ^ 2) * P = 2 * g x := by
    apply mul_left_cancel₀ (div_pos (sq_pos_of_pos hA) hD).ne'
    calc
      A ^ 2 / D * _ = x * ((2 * A + 2 * α * x * (A ^ 2 / D)) * P + A ^ 2 / D * P') := by
        field_simp [hA.ne', hD.ne']
        ring
      _ = A ^ 2 / D * (2 * g x) := by
        rw [hEq, sweepSource, show A = x * sweepAverage α x from sweepScale_eq_mul_sweepAverage α x]
        change x * (2 * (x * (sweepAverage α x ^ 2 / D * g x))) =
          (x * sweepAverage α x) ^ 2 / D * (2 * g x)
        ring
  simp only [diffusionGenerator, hder, hP.hasDerivAt.neg.deriv, Pi.neg_apply,
    conditionedSweepDrift, ite_eq_right hx.ne', sweepDrift, mul_zero, sub_zero, mul_one, zero_add]
  change x * (1 - x) / 2 * (-P') + (α * x * x * (1 - x) + x * (1 - x) * D / A) * (-P) = _
  linear_combination ((x - 1) / 2) * hMain

private theorem sweepPotential_eq_green_integral (α : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sweepPotential α g x = ∫ y in (0 : ℝ)..1, sweepGreen α 0 x y * ((1 - y) * g y) := by
  let A := sweepScale α 0
  let U := sweepAverage α
  let D := sweepScaleDensity α 0
  let w := dilatedIntegral 1 (sweepSource α g)
  let p := sweepPotentialSlope α g
  let J (t : ℝ) := 2 * ∫ y in (0 : ℝ)..t, y * sweepSource α g y
  let K (t : ℝ) := 2 * t * w t * (1 / U t - t / A 1)
  let φ (t : ℝ) := 2 * sweepSource α g t * (1 / U t - t / A 1)
  have hp := (contDiff_sweepPotentialSlope α hg).continuous
  have hw := (contDiff_dilatedIntegral 1 (contDiff_sweepSource α hg)).continuous
  have hu := (contDiff_sweepAverage α).continuous
  have hS := (contDiff_sweepSource α hg).continuous
  have hU (t : ℝ) : U t ≠ 0 := (sweepAverage_pos α t).ne'
  have hA₁ : A 1 ≠ 0 := (sweepScale_pos α 0 one_pos).ne'
  have hK : Continuous K := by
    dsimp only [K]
    have hu' : Continuous fun t => 1 / U t := continuous_const.div hu hU
    fun_prop
  have hφ : Continuous φ := by
    dsimp only [φ]
    have hu' : Continuous fun t => 1 / U t := continuous_const.div hu hU
    fun_prop
  have hJ (t : ℝ) : J t = 2 * t ^ 2 * w t := by
    have h := mul_dilatedIntegral 1 (sweepSource α g) t
    simp only [pow_one] at h
    dsimp only [J, w]
    rw [← h]
    ring
  have hJ' (t : ℝ) : HasDerivAt J (2 * (t * sweepSource α g t)) t :=
    ((continuous_id.mul hS).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul 2
  have hKeq (t : ℝ) (ht : 0 < t) : K t = J t * (1 / A t - 1 / A 1) := by
    rw [hJ, show A t = t * U t from sweepScale_eq_mul_sweepAverage α t]
    dsimp [K]
    field_simp [ht.ne', hU t, hA₁]
  have hF (t : ℝ) : HasDerivAt (sweepPotential α g) (-p t) t :=
    hasDerivAt_sweepPotential α hg t
  have hFφ (t : ℝ) : HasDerivAt (fun t => ∫ y in t..1, φ y) (-φ t) t := by
    have he : (fun t : ℝ => ∫ y in t..1, φ y) = -(fun t : ℝ => ∫ y in (1 : ℝ)..t, φ y) := by
      funext s
      change (∫ y in s..1, φ y) = -(∫ y in (1 : ℝ)..s, φ y)
      rw [intervalIntegral.integral_symm]
    rw [he]
    exact (hφ.integral_hasStrictDerivAt 1 t).hasDerivAt.neg
  have hK' (t : ℝ) (ht : 0 < t) : HasDerivAt K (φ t - p t) t := by
    have ha : A t ≠ 0 := (sweepScale_pos α 0 ht).ne'
    have hD : D t ≠ 0 := exp_ne_zero _
    have hA := hasDerivAt_recessiveScale α t
    have h := (hJ' t).mul ((hA.inv ha).sub_const ((A 1)⁻¹))
    have hP : J t * (D t / A t ^ 2) = p t := by
      have hP := sweepPotentialSlope_mul α g t
      change A t ^ 2 / D t * p t = J t at hP
      rw [← hP]
      field_simp [ha, hD]
    have hφt : 2 * (t * sweepSource α g t) * ((A t)⁻¹ - (A 1)⁻¹) = φ t := by
      rw [show A t = t * U t from sweepScale_eq_mul_sweepAverage α t]
      dsimp [φ]
      field_simp [ht.ne', hU t, hA₁]
    have he : ∀ᶠ s in 𝓝 t, K s = J s * ((A s)⁻¹ - (A 1)⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simpa only [one_div] using hKeq s hs
    apply HasDerivAt.congr_of_eventuallyEq _ he
    have hnormalize : (2 * (t * sweepSource α g t)) * ((A t)⁻¹ - (A 1)⁻¹) +
        J t * (-D t / A t ^ 2) = φ t - p t := by
      rw [hφt, neg_div, mul_neg, hP]
      ring
    rw [← hnormalize]
    exact h
  let F (t : ℝ) := sweepPotential α g t - (K t + ∫ y in t..1, φ y)
  have hFc : Continuous F := by
    have hf := (contDiff_sweepPotential α hg).continuous
    have hi : Continuous (fun t : ℝ => ∫ y in t..1, φ y) :=
      continuous_iff_continuousAt.2 fun t => (hFφ t).continuousAt
    exact hf.sub (hK.add hi)
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F 0 t := by
    convert (hF t).sub ((hK' t ht.1).add (hFφ t)) using 1
    ring
  have hzero : F 1 = 0 := by
    dsimp [F, K, sweepPotential]
    have hAU : A 1 = U 1 := by
      simpa only [one_mul] using sweepScale_eq_mul_sweepAverage α 1
    simp [hAU]
  have hFx : F x = F 1 :=
    (eq_left_of_hasDerivAt_zero hFc.continuousOn hder x hx).trans
      (eq_left_of_hasDerivAt_zero hFc.continuousOn hder 1 ⟨zero_le_one, le_rfl⟩).symm
  rw [hzero] at hFx
  have hpot : sweepPotential α g x = K x + ∫ y in x..1, φ y := sub_eq_zero.mp hFx
  have hI {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ) (he : EqOn f g (Ioo a b)) :
      (∫ y in a..b, f y) = ∫ y in a..b, g y := by
    simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo he
  let q (y : ℝ) := sweepGreen α 0 x y * ((1 - y) * g y)
  have hφ_eq : EqOn q φ (Ioo x 1) := by
    intro y hy
    have hy₀ := hx.1.trans_lt hy.1
    have hd : D y ≠ 0 := exp_ne_zero _
    dsimp only [q, φ, sweepSource, A, D]
    rw [sweepGreen, ite_eq_left hy.1.le, sweepScale_eq_mul_sweepAverage α y]
    change 2 * (sweepScale α 0 1 - y * U y) * (y * U y) /
        (sweepScale α 0 1 * (y * (1 - y)) * sweepScaleDensity α 0 y) * ((1 - y) * g y) =
      2 * (U y ^ 2 / sweepScaleDensity α 0 y * g y) * (1 / U y - y / sweepScale α 0 1)
    have h₁ : sweepScale α 0 1 ≠ 0 := hA₁
    have h₂ : sweepScaleDensity α 0 y ≠ 0 := hd
    field_simp [h₁, h₂, hU y, hy₀.ne', (sub_pos.2 hy.2).ne']
  let k (y : ℝ) := (1 / A x - 1 / A 1) * (2 * (y * sweepSource α g y))
  have hk_eq : EqOn q k (Ioo 0 x) := by
    intro y hy
    have hAx : A x ≠ 0 := (sweepScale_pos α 0 (hy.1.trans hy.2)).ne'
    have hd : D y ≠ 0 := exp_ne_zero _
    have hy₁ : y < 1 := hy.2.trans_le hx.2
    dsimp only [q, k, sweepSource, A, D]
    rw [sweepGreen, ite_eq_right (not_le.2 hy.2), sweepScale_eq_mul_sweepAverage α y]
    change 2 * (sweepScale α 0 1 - sweepScale α 0 x) * (y * U y) ^ 2 /
        (sweepScale α 0 1 * (y * (1 - y)) * sweepScaleDensity α 0 y * sweepScale α 0 x) *
          ((1 - y) * g y) = _
    have h₁ : sweepScale α 0 1 ≠ 0 := hA₁
    have h₂ : sweepScale α 0 x ≠ 0 := hAx
    have h₃ : sweepScaleDensity α 0 y ≠ 0 := hd
    change _ = (1 / sweepScale α 0 x - 1 / sweepScale α 0 1) *
      (2 * (y * (U y ^ 2 / sweepScaleDensity α 0 y * g y)))
    field_simp [h₁, h₂, h₃, hy.1.ne', (sub_pos.2 hy₁).ne']
  have hlower : (∫ y in (0 : ℝ)..x, q y) = K x := by
    rcases hx.1.eq_or_lt with rfl | hx₀
    · simp [K]
    rw [hKeq x hx₀, hI hx₀.le _ _ hk_eq]
    simp only [k, J, intervalIntegral.integral_const_mul, mul_comm]
  have hi₁ : IntervalIntegrable q volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
    have hc : Continuous k := by dsimp [k]; fun_prop
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).1
      (hc.intervalIntegrable 0 x)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (hk_eq hy).symm
  have hi₂ : IntervalIntegrable q volume x 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2).1
      (hφ.intervalIntegrable x 1)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (hφ_eq hy).symm
  rw [hpot, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hlower,
    hI hx.2 _ _ hφ_eq]

private theorem sweepGreen_le_initial (α : ℝ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : sweepGreen α 0 x y ≤ sweepGreen α 0 0 y := by
  rcases le_or_gt x y with hxy | hxy
  · simp only [sweepGreen, ite_eq_left hxy, ite_eq_left hy.1.le, le_refl]
  have hSy := sweepScale_pos α 0 hy.1
  have hSx := sweepScale_pos α 0 (hy.1.trans hxy)
  have hS₁ := sweepScale_pos α 0 one_pos
  have hmono := sweepScale_mono α 0 hxy.le
  have hSx₁ := sweepScale_mono α 0 hx.2
  have hSy₁ := hmono.trans hSx₁
  have hσ := mul_pos hy.1 (sub_pos.2 hy.2)
  have hD : 0 < sweepScaleDensity α 0 y := exp_pos _
  simp only [sweepGreen, ite_eq_left hy.1.le, ite_eq_right (not_le.2 hxy)]
  calc
    _ = 2 * (sweepScale α 0 1 - sweepScale α 0 x) * sweepScale α 0 y *
        (sweepScale α 0 y / sweepScale α 0 x) /
          (sweepScale α 0 1 * (y * (1 - y)) * sweepScaleDensity α 0 y) := by
      field_simp [hS₁.ne', hSx.ne', hσ.ne', hD.ne']
    _ ≤ 2 * (sweepScale α 0 1 - sweepScale α 0 y) * sweepScale α 0 y * 1 /
          (sweepScale α 0 1 * (y * (1 - y)) * sweepScaleDensity α 0 y) := by
      have hSx' := sub_nonneg.2 hSx₁
      have hSy' := sub_nonneg.2 hSy₁
      have hdiv : sweepScale α 0 y / sweepScale α 0 x ≤ 1 := (div_le_one hSx).2 hmono
      gcongr
    _ = _ := by rw [mul_one]

private theorem sweepGreen_initial_intervalIntegrable {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (sweepGreen α 0 0) volume 0 1 := by
  let r := √α
  have hr := sqrt_pos.2 hα
  have h := (rescaledSweepGreen_intervalIntegrable hr).comp_mul_left (c := r)
  rw [zero_div, div_self hr.ne'] at h
  refine h.congr ?_
  intro x _
  have he : r ^ 2 = α := sq_sqrt hα.le
  change rescaledSweepGreen r (r * x) = _
  rw [rescaledSweepGreen, he, mul_comm r x, mul_div_cancel_right₀ _ hr.ne']

private theorem measurable_recessiveGreen (α x : ℝ) : Measurable (sweepGreen α 0 x) := by
  have hA : Continuous (sweepScale α 0) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_recessiveScale α y).continuousAt
  have hm₁ := hA.measurable
  have hm₂ := (continuous_sweepScaleDensity α 0).measurable
  unfold sweepGreen
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

private theorem intervalIntegrable_recessiveGreen_mul {α : ℝ} (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {u : ℝ → ℝ} (hu : Continuous u) :
    IntervalIntegrable (fun y => sweepGreen α 0 x y * u y) volume 0 1 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Icc (0 : ℝ) 1))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (sweepGreen_initial_intervalIntegrable hα)
  apply (hi.const_mul B).mono'
    (((measurable_recessiveGreen α x).mul hu.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hb := hB y hy'
  change ‖sweepGreen α 0 x y * u y‖ ≤ B * sweepGreen α 0 0 y
  rw [norm_mul, Real.norm_eq_abs (sweepGreen α 0 x y),
    abs_of_nonneg (sweepGreen_nonneg α 0 hx hy'), mul_comm B]
  exact mul_le_mul (sweepGreen_le_initial α hx hy) hb (norm_nonneg _)
    (sweepGreen_nonneg α 0 ⟨le_rfl, zero_le_one⟩ hy')

private theorem intervalIntegrable_recessiveGreen {α : ℝ} (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (sweepGreen α 0 x) volume 0 1 := by
  simpa only [mul_one] using
    intervalIntegrable_recessiveGreen_mul hα hx (continuous_const (y := (1 : ℝ)))

private theorem sweepPotential_mem_Icc {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {B : ℝ}
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, (1 - y) * g y ∈ Icc (0 : ℝ) B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sweepPotential α g x ∈ Icc 0 (B * sweepMeanTime α 0) := by
  rw [sweepPotential_eq_green_integral α hg hx, sweepMeanTime,
    ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun y hy =>
    mul_nonneg (sweepGreen_nonneg α 0 hx hy) (hB y hy).1), ?_⟩
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_recessiveGreen_mul hα hx
      ((continuous_const.sub continuous_id).mul hg.continuous))
    ((sweepGreen_initial_intervalIntegrable hα).const_mul B) (fun y hy => ?_)
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  rw [mul_comm B]
  exact mul_le_mul (sweepGreen_le_initial α hx hy) (hB y hy').2 (hB y hy').1
    (sweepGreen_nonneg α 0 ⟨le_rfl, zero_le_one⟩ hy')

private theorem sweepPotential_bounds {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hbound : ∀ y ∈ Icc (0 : ℝ) 1, (1 - y) * g y ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sweepPotential α g x ∈ Icc 0 (sweepMeanTime α 0) := by
  simpa only [one_mul] using sweepPotential_mem_Icc hα hg hbound hx

private theorem tendsto_sweepPotential {α : ℝ} (hα : 0 < α) {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, ContDiff ℝ 1 (g n)) {B : ℝ}
    (hB : ∀ n, ∀ y ∈ Icc (0 : ℝ) 1, (1 - y) * g n y ∈ Icc (0 : ℝ) B)
    {q : ℝ → ℝ} (hq : ∀ y ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => (1 - y) * g n y) atTop (𝓝 (q y)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => sweepPotential α (g n) x) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, sweepGreen α 0 x y * q y)) := by
  simp_rw [sweepPotential_eq_green_integral α (hg _) hx,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (sweepGreen_initial_intervalIntegrable hα)
  refine tendsto_integral_of_dominated_convergence (fun y => B * sweepGreen α 0 0 y)
    (fun n => ?_) (hi.const_mul B) (fun n => ?_) ?_
  · have hc : Continuous (fun y => (1 - y) * g n y) :=
      (continuous_const.sub continuous_id).mul (hg n).continuous
    exact (measurable_recessiveGreen α x).aestronglyMeasurable.mul hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sweepGreen_nonneg α 0 hx hy') (hB n y hy').1), mul_comm B]
    exact mul_le_mul (sweepGreen_le_initial α hx hy) (hB n y hy').2 (hB n y hy').1
      (sweepGreen_nonneg α 0 ⟨le_rfl, zero_le_one⟩ hy')
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (hq y hy).const_mul _

/-! ## Occupation times of the conditioned martingale problem -/

section Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℝ≥0 → Ω → ℝ} {α : ℝ}

private theorem integrable_sweep_comp (hX :
    IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc 0 1))
  have hmeas : AEStronglyMeasurable (fun ω => f (X t ω)) μ :=
    (hf.comp_stronglyMeasurable ((hX.2.2.1 t).mono (ℱ.le t))).aestronglyMeasurable
  exact Integrable.of_bound hmeas B (ae_of_all _ fun ω => hB _ (hX.1 t ω))

omit [IsProbabilityMeasure μ] in
private theorem martingale_sweep_occupation
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    let f := sweepPotential α g
    let A := fun (t : ℝ≥0) ω => ∫ s in (0 : ℝ)..(t : ℝ),
      (1 - X (Real.toNNReal s) ω) * g (X (Real.toNNReal s) ω)
    Martingale (fun t ω => f (X t ω) - f (X 0 ω) + A t ω) ℱ μ := by
  dsimp only
  have hM := hX.2.2.2 (sweepPotential α g) (contDiff_sweepPotential α hg)
  simp only [diffusionGenerator_sweepPotential α hg (hX.1 _ _).1,
    intervalIntegral.integral_neg, sub_neg_eq_add] at hM
  exact hM

private theorem integral_sweep_occupation
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ≥0) :
    let f := sweepPotential α g
    let A := fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
      (1 - X (Real.toNNReal s) ω) * g (X (Real.toNNReal s) ω)
    Integrable A μ ∧
      (∫ ω, A ω ∂μ) = (∫ ω, f (X 0 ω) ∂μ) - ∫ ω, f (X t ω) ∂μ := by
  dsimp only
  let f := sweepPotential α g
  let A := fun (t : ℝ≥0) ω => ∫ s in (0 : ℝ)..(t : ℝ),
    (1 - X (Real.toNNReal s) ω) * g (X (Real.toNNReal s) ω)
  have hf := contDiff_sweepPotential α hg
  have hM : Martingale (fun t ω => f (X t ω) - f (X 0 ω) + A t ω) ℱ μ :=
    martingale_sweep_occupation hX hg
  have h₀ := integrable_sweep_comp hX hf.continuous 0
  have ht := integrable_sweep_comp hX hf.continuous t
  have hF : Integrable (A t) μ := by
    refine ((hM.integrable t).sub (ht.sub h₀)).congr (ae_of_all _ fun ω => ?_)
    change (f (X t ω) - f (X 0 ω) + A t ω) - (f (X t ω) - f (X 0 ω)) = A t ω
    ring
  have hE := hM.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ, A, NNReal.coe_zero, intervalIntegral.integral_same, sub_self,
    add_zero, integral_zero] at hE
  change 0 = (∫ ω, f (X t ω) - f (X 0 ω) + A t ω ∂μ) at hE
  have h₁ : Integrable (fun ω => f (X t ω) - f (X 0 ω)) μ := ht.sub h₀
  rw [integral_add h₁ hF, integral_sub ht h₀] at hE
  exact ⟨hF, by linarith⟩

private theorem integral_mul_martingale_eq {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ μ) {s t : ℝ≥0} (hst : s ≤ t)
    {W : Ω → ℝ} (hW : StronglyMeasurable[ℱ s] W)
    {B : ℝ} (hB : ∀ ω, ‖W ω‖ ≤ B) :
    (∫ ω, W ω * N t ω ∂μ) = ∫ ω, W ω * N s ω ∂μ := by
  have hM : AEStronglyMeasurable W μ := (hW.mono (ℱ.le s)).aestronglyMeasurable
  have hi : Integrable (W * N t) μ :=
    (hN.integrable t).bdd_mul hM (ae_of_all _ hB)
  have hp := condExp_mul_of_stronglyMeasurable_left hW hi (hN.integrable t)
  have hn := hN.condExp_ae_eq hst
  rw [← integral_condExp (ℱ.le s)]
  apply integral_congr_ae
  filter_upwards [hp, hn] with ω h₁ h₂
  exact h₁.trans (congrArg (W ω * ·) h₂)

private theorem integral_time_expectation (t : ℝ≥0) {u : ℝ → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun s => u s ω)) (hm : ∀ s, StronglyMeasurable (u s))
    {B : ℝ} (hb : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ), ∀ ω, ‖u s ω‖ ≤ B) :
    (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), u s ω) ∂μ) =
      ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω, u s ω ∂μ) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  simp only [intervalIntegral.integral_of_le ht]
  have hs := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hm
  have hi : Integrable (Function.uncurry u) (ν.prod μ) := by
    refine Integrable.of_bound hs.aestronglyMeasurable B ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hs.measurable.norm measurable_const)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ae_of_all _ fun ω => hb s hs ω
  exact (integral_integral_swap hi).symm

private theorem integral_primitive_mul (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, q s * (∫ r in (0 : ℝ)..s, q r)) =
      (∫ s in (0 : ℝ)..t, q s) ^ 2 / 2 := by
  let A (s : ℝ) := ∫ r in (0 : ℝ)..s, q r
  have hA (s : ℝ) : HasDerivAt A (q s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hd (s : ℝ) : HasDerivAt (fun s => A s ^ 2 / 2) (q s * A s) s := by
    convert ((hA s).pow 2).div_const 2 using 1
    ring
  have hC : Continuous A := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hq.mul hC).intervalIntegrable _ _)]
  simp [A]

/-- Integrate the occupation martingale against the current reward. The primitive identity
`∫ q A = A² / 2` gives the second moment and the terminal term. -/
private theorem integral_sweep_occupation_square {α : ℝ} (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgq : ∀ y ∈ Icc (0 : ℝ) 1, (1 - y) * g y ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) :
    let f := sweepPotential α g
    let H := sweepPotential α (fun y => 2 * (g y * f y))
    let A := fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
      (1 - X (Real.toNNReal s) ω) * g (X (Real.toNNReal s) ω)
    Integrable (fun ω => A ω ^ 2) μ ∧
      (∫ ω, A ω ^ 2 ∂μ) = (∫ ω, H (X 0 ω) ∂μ) - (∫ ω, H (X t ω) ∂μ) -
        2 * ∫ ω, A ω * f (X t ω) ∂μ := by
  dsimp only
  let f := sweepPotential α g
  let M := sweepMeanTime α 0
  let H := sweepPotential α (fun y => 2 * (g y * f y))
  let Xr (s : ℝ) (ω : Ω) := X (Real.toNNReal s) ω
  let q (s : ℝ) (ω : Ω) := (1 - Xr s ω) * g (Xr s ω)
  let A (s : ℝ≥0) (ω : Ω) := ∫ r in (0 : ℝ)..(s : ℝ), q r ω
  let N (s : ℝ≥0) (ω : Ω) := f (X s ω) + A s ω
  have hf := contDiff_sweepPotential α hg
  have hfb (s : ℝ≥0) (ω : Ω) : f (X s ω) ∈ Icc 0 M :=
    sweepPotential_bounds hα hg hgq (hX.1 s ω)
  have hqb (s : ℝ) (ω : Ω) : q s ω ∈ Icc 0 1 := hgq _ (hX.1 _ _)
  have hXc (ω : Ω) : Continuous (fun s => Xr s ω) :=
    (hX.2.1 ω).comp continuous_real_toNNReal
  have hqc (ω : Ω) : Continuous (fun s => q s ω) :=
    (continuous_const.sub (hXc ω)).mul (hg.continuous.comp (hXc ω))
  have hqa (s : ℝ) : StronglyMeasurable[ℱ (Real.toNNReal s)] (q s) :=
    (stronglyMeasurable_const (b := (1 : ℝ)).sub (hX.2.2.1 (Real.toNNReal s))).mul
      (hg.continuous.comp_stronglyMeasurable (hX.2.2.1 (Real.toNNReal s)))
  have hAb (s : ℝ≥0) (ω : Ω) : A s ω ∈ Icc 0 (s : ℝ) := by
    refine ⟨intervalIntegral.integral_nonneg s.2 (fun r _ => (hqb r ω).1), ?_⟩
    calc
      A s ω ≤ ∫ r in (0 : ℝ)..(s : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on s.2 ((hqc ω).intervalIntegrable _ _)
          intervalIntegrable_const (fun r _ => (hqb r ω).2)
      _ = s := by simp
  have hM : Martingale (fun s ω => f (X s ω) - f (X 0 ω) + A s ω) ℱ μ :=
    martingale_sweep_occupation hX hg
  have hfa (s : ℝ≥0) : StronglyMeasurable[ℱ s] (fun ω => f (X s ω)) :=
    hf.continuous.comp_stronglyMeasurable (hX.2.2.1 s)
  have hAa (s : ℝ≥0) : StronglyMeasurable[ℱ s] (A s) := by
    have h₀ := (hfa 0).mono (ℱ.mono (zero_le (a := s)))
    convert (hM.stronglyAdapted s).sub ((hfa s).sub h₀) using 1
    ext ω
    simp [Pi.sub_apply]
  have hNa : StronglyAdapted ℱ N := fun s => (hfa s).add (hAa s)
  have hN : Martingale N ℱ μ := by
    have hc := martingale_const_fun ℱ μ (hfa 0) (integrable_sweep_comp hX hf.continuous 0)
    refine (hM.add hc).congr hNa (fun s => ae_of_all _ fun ω => ?_)
    change f (X s ω) - f (X 0 ω) + A s ω + f (X 0 ω) = f (X s ω) + A s ω
    ring
  have hNc (ω : Ω) : Continuous (fun s : ℝ => N (Real.toNNReal s) ω) := by
    exact (hf.continuous.comp (hXc ω)).add
      ((intervalIntegral.continuous_primitive (μ := volume)
        (fun a b => (hqc ω).intervalIntegrable a b) 0).comp
          (NNReal.continuous_coe.comp continuous_real_toNNReal))
  have h₁ := integral_time_expectation (μ := μ) t
    (u := fun s ω => q s ω * N t ω)
    (fun ω => (hqc ω).mul continuous_const)
    (fun s => ((hqa s).mono (ℱ.le _)).mul ((hNa t).mono (ℱ.le t)))
    (B := M + (t : ℝ)) (fun s _ ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (hqb s ω).1 (add_nonneg (hfb t ω).1 (hAb t ω).1))]
      exact (mul_le_of_le_one_left (add_nonneg (hfb t ω).1 (hAb t ω).1) (hqb s ω).2).trans
        (add_le_add (hfb t ω).2 (hAb t ω).2))
  have h₂ := integral_time_expectation (μ := μ) t
    (u := fun s ω => q s ω * N (Real.toNNReal s) ω)
    (fun ω => (hqc ω).mul (hNc ω))
    (fun s => ((hqa s).mul (hNa _)).mono (ℱ.le _))
    (B := M + (t : ℝ)) (fun s hs ω => by
      have ht' : (Real.toNNReal s : ℝ) ≤ (t : ℝ) := by
        rw [Real.coe_toNNReal _ hs.1.le]
        exact hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hqb s ω).1
        (add_nonneg (hfb _ ω).1 (hAb _ ω).1))]
      exact (mul_le_of_le_one_left (add_nonneg (hfb _ ω).1 (hAb _ ω).1) (hqb s ω).2).trans
        (add_le_add (hfb _ ω).2 ((hAb _ ω).2.trans ht')))
  have he : (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), q s ω * N t ω) ∂μ) =
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), q s ω * N (Real.toNNReal s) ω) ∂μ := by
    rw [h₁, h₂]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)] at hs
    apply integral_mul_martingale_eq hN (s := Real.toNNReal s)
    · have h : (Real.toNNReal s : ℝ) ≤ (t : ℝ) := by
        rw [Real.coe_toNNReal _ hs.1]
        exact hs.2
      exact_mod_cast h
    · exact hqa s
    · exact fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hqb s ω).1]; exact (hqb s ω).2
  let D (ω : Ω) := ∫ s in (0 : ℝ)..(t : ℝ), q s ω * f (Xr s ω)
  have hG : ContDiff ℝ 1 (fun y => 2 * (g y * f y)) :=
    contDiff_const.mul (hg.mul (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)))
  have hD (ω : Ω) : (∫ s in (0 : ℝ)..(t : ℝ),
      (1 - Xr s ω) * (2 * (g (Xr s ω) * f (Xr s ω)))) = 2 * D ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [q]
    ring
  have hH := integral_sweep_occupation hX hG t
  have hDi : Integrable D μ := by
    have hi : Integrable (fun ω => 2 * D ω) μ := hH.1.congr (ae_of_all _ hD)
    refine (hi.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun ω => ?_)
    ring
  have hE : (∫ ω, 2 * D ω ∂μ) = (∫ ω, H (X 0 ω) ∂μ) - ∫ ω, H (X t ω) ∂μ := by
    rw [← integral_congr_ae (ae_of_all _ hD)]
    exact hH.2
  have hSq : Integrable (fun ω => A t ω ^ 2) μ := by
    refine Integrable.of_bound (((hAa t).mono (ℱ.le t)).aestronglyMeasurable.pow 2)
      ((t : ℝ) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hAb t ω).1 (hAb t ω).2 2
  have hAf : Integrable (fun ω => A t ω * f (X t ω)) μ := by
    refine Integrable.of_bound (((hAa t).mul (hfa t)).mono (ℱ.le t)).aestronglyMeasurable
      ((t : ℝ) * M) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAb t ω).1 (hfb t ω).1)]
    exact mul_le_mul (hAb t ω).2 (hfb t ω).2 (hfb t ω).1 t.2
  have el (ω : Ω) :
      (∫ s in (0 : ℝ)..(t : ℝ), q s ω * N t ω) = A t ω * f (X t ω) + A t ω ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    dsimp only [A, N]
    ring
  have er (ω : Ω) :
      (∫ s in (0 : ℝ)..(t : ℝ), q s ω * N (Real.toNNReal s) ω) =
        D ω + A t ω ^ 2 / 2 := by
    have hP := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => (hqc ω).intervalIntegrable a b) (0 : ℝ)
    rw [intervalIntegral.integral_congr (g := fun s =>
      q s ω * f (Xr s ω) + q s ω * (∫ r in (0 : ℝ)..s, q r ω)) ?_]
    · have hi₁ : IntervalIntegrable (fun s => q s ω * f (Xr s ω)) volume 0 t :=
        ((hqc ω).mul (hf.continuous.comp (hXc ω))).intervalIntegrable _ _
      have hi₂ : IntervalIntegrable (fun s => q s ω * (∫ r in (0 : ℝ)..s, q r ω)) volume 0 t :=
        ((hqc ω).mul hP).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi₁ hi₂, integral_primitive_mul _ (hqc ω)]
    intro s hs
    rw [uIcc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)] at hs
    dsimp only [N, A, Xr]
    rw [Real.coe_toNNReal _ hs.1]
    ring
  have hel := integral_congr_ae (μ := μ) (ae_of_all _ el)
  have her := integral_congr_ae (μ := μ) (ae_of_all _ er)
  have hs₂ : Integrable (fun ω => A t ω ^ 2 / 2) μ := hSq.div_const _
  have hel' := integral_add hAf hSq
  have her' := integral_add hDi hs₂
  rw [hel, her, hel', her', integral_div] at he
  rw [integral_const_mul] at hE
  refine ⟨hSq, ?_⟩
  linarith

/-- Multiplying this polynomial by `1 - y` approximates the indicator of `y < 1`
on the state interval. -/
private def occupationWeight (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), y ^ j

private theorem contDiff_occupationWeight (n : ℕ) : ContDiff ℝ 1 (occupationWeight n) := by
  unfold occupationWeight
  fun_prop

private theorem mul_occupationWeight (n : ℕ) (y : ℝ) :
    (1 - y) * occupationWeight n y = 1 - y ^ (n + 1) := by
  induction n with
  | zero => simp [occupationWeight]
  | succ n ih =>
    change (1 - y) * (∑ j ∈ Finset.range (n + 1 + 1), y ^ j) = 1 - y ^ (n + 1 + 1)
    rw [Finset.sum_range_succ, mul_add]
    change (1 - y) * occupationWeight n y + (1 - y) * y ^ (n + 1) = _
    rw [ih, pow_succ]
    ring

private theorem occupationWeight_bounds (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (1 - y) * occupationWeight n y ∈ Icc (0 : ℝ) 1 := by
  rw [mul_occupationWeight]
  exact ⟨sub_nonneg.2 (pow_le_one₀ hy.1 hy.2), sub_le_self _ (pow_nonneg hy.1 _)⟩

private theorem tendsto_occupationWeight {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (1 - y) * occupationWeight n y) atTop
      (𝓝 (if y = 1 then 0 else 1)) := by
  rcases hy.2.eq_or_lt with rfl | h₁
  · simp
  simp only [ite_eq_right h₁.ne, mul_occupationWeight, pow_succ]
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hy.1 h₁).mul_const y
  simpa only [zero_mul, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp

private theorem tendsto_sweepPotential_occupation {α : ℝ} (hα : 0 < α) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => sweepPotential α (occupationWeight n) x) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, sweepGreen α 0 x y)) := by
  simpa only [mul_one] using tendsto_sweepPotential hα contDiff_occupationWeight
    (fun n _ hy => occupationWeight_bounds n hy) (q := fun _ => 1)
    (fun y hy => by simpa only [ite_eq_right hy.2.ne] using
      tendsto_occupationWeight ⟨hy.1.le, hy.2.le⟩) hx

private theorem ae_sweep_hits_one (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∃ t : ℝ≥0, X t ω = 1 := by
  let M := sweepMeanTime α 0
  let A (n : ℕ) (t : ℝ≥0) (ω : Ω) := ∫ s in (0 : ℝ)..(t : ℝ),
    (1 - X (Real.toNNReal s) ω) * occupationWeight n (X (Real.toNNReal s) ω)
  let B (t : ℝ≥0) (ω : Ω) := ∫ s in (0 : ℝ)..(t : ℝ),
    if X (Real.toNNReal s) ω = 1 then (0 : ℝ) else 1
  have hA (n : ℕ) (t : ℝ≥0) : Integrable (A n t) μ ∧ (∫ ω, A n t ω ∂μ) ≤ M := by
    have h := integral_sweep_occupation hX (contDiff_occupationWeight n) t
    have hb (u : ℝ≥0) (ω : Ω) :=
      sweepPotential_bounds hα (contDiff_occupationWeight n)
        (fun _ hy => occupationWeight_bounds n hy) (hX.1 u ω)
    refine ⟨h.1, ?_⟩
    have he := h.2
    change (∫ ω, A n t ω ∂μ) = _ at he
    have h₀ : (∫ ω, sweepPotential α (occupationWeight n) (X 0 ω) ∂μ) ≤ M := by
      simpa using integral_mono
        (integrable_sweep_comp hX
          (contDiff_sweepPotential α (contDiff_occupationWeight n)).continuous 0)
        (integrable_const M) (fun ω => (hb 0 ω).2)
    have ht : 0 ≤ ∫ ω, sweepPotential α (occupationWeight n) (X t ω) ∂μ :=
      integral_nonneg fun ω => (hb t ω).1
    rw [he]
    exact (sub_le_self _ ht).trans h₀
  have hAb (n : ℕ) (t : ℝ≥0) (ω : Ω) : A n t ω ∈ Icc 0 (t : ℝ) := by
    have hC : Continuous (fun s : ℝ => X (Real.toNNReal s) ω) :=
      (hX.2.1 ω).comp continuous_real_toNNReal
    have hC' : Continuous (fun s : ℝ =>
        (1 - X (Real.toNNReal s) ω) * occupationWeight n (X (Real.toNNReal s) ω)) := by
      exact (continuous_const.sub hC).mul ((contDiff_occupationWeight n).continuous.comp hC)
    refine ⟨intervalIntegral.integral_nonneg t.2
      (fun s _ => (occupationWeight_bounds n (hX.1 (Real.toNNReal s) ω)).1), ?_⟩
    calc
      _ ≤ ∫ _ in (0 : ℝ)..(t : ℝ), (1 : ℝ) := intervalIntegral.integral_mono_on t.2
        (hC'.intervalIntegrable _ _) intervalIntegrable_const
        (fun s _ => (occupationWeight_bounds n (hX.1 (Real.toNNReal s) ω)).2)
      _ = _ := by simp
  have hAB (t : ℝ≥0) (ω : Ω) : Tendsto (fun n => A n t ω) atTop (𝓝 (B t ω)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
      have hC := (hX.2.1 ω).comp continuous_real_toNNReal
      exact (continuous_const.sub hC).mul ((contDiff_occupationWeight n).continuous.comp hC)
    · exact Eventually.of_forall fun n => ae_of_all _ fun s _ => by
        rcases occupationWeight_bounds n (hX.1 (Real.toNNReal s) ω) with ⟨h₀, h₁⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
    · exact ae_of_all _ fun s _ => tendsto_occupationWeight (hX.1 (Real.toNNReal s) ω)
  have hB (t : ℝ≥0) : Integrable (B t) μ ∧ (∫ ω, B t ω ∂μ) ≤ M := by
    have hlim := tendsto_integral_of_dominated_convergence (fun _ => (t : ℝ))
      (fun n => (hA n t).1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hAb n t ω).1]
        exact (hAb n t ω).2) (ae_of_all _ (hAB t))
    have hBm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hA n t).1.aestronglyMeasurable) (ae_of_all _ (hAB t))
    refine ⟨Integrable.of_bound hBm t (ae_of_all _ fun ω => ?_),
      le_of_tendsto' hlim (fun n => (hA n t).2)⟩
    exact le_of_tendsto' (hAB t ω).norm (fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hAb n t ω).1]
      exact (hAb n t ω).2)
  let E := {ω | ¬ ∃ t : ℝ≥0, X t ω = 1}
  have hE (n : ℕ) : μ E ≤ ENNReal.ofReal (M / ((n : ℝ) + 1)) := by
    let t : ℝ≥0 := (n + 1 : ℕ)
    have ht : (t : ℝ) = (n : ℝ) + 1 := by simp [t]
    have ht₀ : 0 < (t : ℝ) := by rw [ht]; positivity
    have hsub : E ⊆ {ω | (t : ℝ) ≤ B t ω} := by
      intro ω hω
      have hb : B t ω = t := by
        have he (s : ℝ) : X (Real.toNNReal s) ω ≠ 1 := fun hh => hω ⟨_, hh⟩
        simp [B, he]
      exact hb.ge
    have hB₀ : 0 ≤ᵐ[μ] B t := ae_of_all _ fun ω => by
      exact ge_of_tendsto' (hAB t ω) fun k => (hAb k t ω).1
    have hmk := mul_meas_ge_le_integral_of_nonneg hB₀ (hB t).1 (t : ℝ)
    have hbound : μ.real {ω | (t : ℝ) ≤ B t ω} ≤ M / ((n : ℝ) + 1) := by
      rw [← ht, le_div_iff₀ ht₀, mul_comm]
      exact hmk.trans (hB t).2
    exact (measure_mono hsub).trans (by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hbound)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (M / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' ht hE) bot_le

private theorem conditionedSweepDrift_eq (α x : ℝ) :
    conditionedSweepDrift α 0 x =
      (1 - x) * (α * x ^ 2 + sweepScaleDensity α 0 x / sweepAverage α x) := by
  by_cases hx : x = 0
  · subst x
    have hav : sweepAverage α 0 = 1 := by
      simp [sweepAverage, dilatedIntegral, sweepScaleDensity]
    simp [conditionedSweepDrift, sweepScaleDensity, hav]
  · rw [conditionedSweepDrift, ite_eq_right hx, sweepDrift, sweepScale_eq_mul_sweepAverage]
    simp only [mul_zero, sub_zero, mul_one, zero_add]
    field_simp [hx, (sweepAverage_pos α x).ne']

private theorem continuous_conditionedSweepDrift (α : ℝ) :
    Continuous (conditionedSweepDrift α 0) := by
  rw [funext (conditionedSweepDrift_eq α)]
  have hD := continuous_sweepScaleDensity α 0
  have hU := (contDiff_sweepAverage α).continuous
  have hquot := hD.div hU (fun x => (sweepAverage_pos α x).ne')
  exact (continuous_const.sub continuous_id).mul
    ((continuous_const.mul (continuous_id.pow 2)).add hquot)

/-! ## Absorption at one and passage to the fixation time -/

section Absorption

variable {Y : ℝ≥0 → Ω → ℝ}
variable (had : StronglyAdapted ℱ Y) (hint : ∀ t, Integrable (Y t) μ)
variable (hset : ∀ {s t}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
  (∫ ω in A, Y t ω ∂μ) ≤ ∫ ω in A, Y s ω ∂μ)

include had hint hset in
private theorem sweep_finite_hit_bound (t : ℝ≥0) (δ : ℝ)
    (S : Finset ℝ≥0) (ht : ∀ r ∈ S, r ≤ t) :
    (∫ ω in {ω | ∃ r ∈ S, Y r ω ≤ δ}, Y t ω ∂μ) ≤
      ∫ _ in {ω | ∃ r ∈ S, Y r ω ≤ δ}, δ ∂μ := by
  classical
  revert ht
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hmax ih =>
    intro ht
    let E : Set Ω := {ω | ∃ r ∈ S, Y r ω ≤ δ}
    let A : Set Ω := {ω | Y a ω ≤ δ} \ E
    have hE : MeasurableSet[ℱ a] E := by
      have heq : E = ⋃ r ∈ S, {ω | Y r ω ≤ δ} := by ext; simp [E]
      rw [heq]
      exact Finset.measurableSet_biUnion S fun r hr =>
        measurableSet_le ((had r).mono (ℱ.mono (hmax r hr).le)).measurable measurable_const
    have hA : MeasurableSet[ℱ a] A :=
      (measurableSet_le (had a).measurable measurable_const).diff hE
    have hA0 : MeasurableSet A := ℱ.le a A hA
    have hdis : Disjoint E A := disjoint_sdiff_right
    have heq : {ω | ∃ r ∈ insert a S, Y r ω ≤ δ} = E ∪ A := by
      ext ω
      simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
      change (Y a ω ≤ δ ∨ ω ∈ E) ↔ ω ∈ E ∨ (Y a ω ≤ δ ∧ ω ∉ E)
      tauto
    rw [heq, setIntegral_union hdis hA0 (hint t).integrableOn (hint t).integrableOn,
      setIntegral_union hdis hA0 (integrable_const δ).integrableOn
        (integrable_const δ).integrableOn]
    refine add_le_add (ih (fun r hr => ht r (Finset.mem_insert_of_mem hr))) ?_
    exact (hset (ht a (Finset.mem_insert_self a S)) hA).trans
      (setIntegral_mono_on (hint a).integrableOn
        (integrable_const δ).integrableOn hA0 fun ω hω => hω.1)

include had hint hset in
private theorem sweep_countable_hit_bound (t : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ) (u : ℕ → ℝ≥0) :
    (∫ ω in {ω | ∃ k, Y (min (u k) t) ω ≤ δ}, Y t ω ∂μ) ≤ δ := by
  classical
  let S (n : ℕ) := (Finset.range n).image (fun k => min (u k) t)
  let E (n : ℕ) : Set Ω := {ω | ∃ r ∈ S n, Y r ω ≤ δ}
  have hE : ∀ n, MeasurableSet (E n) := by
    intro n
    have heq : E n = ⋃ r ∈ S n, {ω | Y r ω ≤ δ} := by ext; simp [E]
    rw [heq]
    exact Finset.measurableSet_biUnion (S n) fun r _ =>
      measurableSet_le ((had r).mono (ℱ.le r)).measurable measurable_const
  have hmono : Monotone E := by
    intro n m hnm ω hω
    rcases hω with ⟨r, hr, hYω⟩
    exact ⟨r, Finset.image_subset_image (Finset.range_mono hnm) hr, hYω⟩
  have heq : (⋃ n, E n) = {ω | ∃ k, Y (min (u k) t) ω ≤ δ} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq, S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, r, ⟨k, _, rfl⟩, hω⟩
      exact ⟨k, hω⟩
    · rintro ⟨k, hω⟩
      exact ⟨k + 1, min (u k) t, ⟨k, Nat.lt_succ_self k, rfl⟩, hω⟩
  rw [← heq]
  apply le_of_tendsto (tendsto_setIntegral_of_monotone hE hmono (hint t).integrableOn)
  refine Eventually.of_forall fun n => (sweep_finite_hit_bound had hint hset t δ (S n) ?_).trans ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    exact min_le_right _ _
  · calc
      (∫ _ in E n, δ ∂μ) ≤ ∫ _, δ ∂μ :=
        setIntegral_le_integral (integrable_const δ) (Eventually.of_forall fun _ => hδ)
      _ = δ := by simp

include had hint hset in
private theorem sweep_stays_zero (hnn : ∀ t ω, 0 ≤ Y t ω)
    (hc : ∀ ω, Continuous fun t => Y t ω) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → Y s ω = 0 → Y t ω = 0 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hfixed (t : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ s < t, Y s ω = 0 → Y t ω = 0 := by
    let E (n : ℕ) : Set Ω := {ω | ∃ k, Y (min (u k) t) ω ≤ 1 / ((n : ℝ) + 1)}
    let D := ⋂ n, E n
    have hE (n : ℕ) : MeasurableSet (E n) := by
      have heq : E n = ⋃ k, {ω | Y (min (u k) t) ω ≤ 1 / ((n : ℝ) + 1)} := by ext; simp [E]
      rw [heq]
      exact MeasurableSet.iUnion fun k => measurableSet_le
        (((had (min (u k) t)).mono (ℱ.le _)).measurable) measurable_const
    have hD : MeasurableSet D := MeasurableSet.iInter hE
    have hbound (n : ℕ) : (∫ ω in D, Y t ω ∂μ) ≤ 1 / ((n : ℝ) + 1) :=
      (setIntegral_mono_set (hint t).integrableOn (ae_of_all _ (hnn t))
        (ae_of_all _ fun _ hω => mem_iInter.mp hω n)).trans
        (sweep_countable_hit_bound had hint hset t _ (by positivity) u)
    have hzero : (∫ ω in D, Y t ω ∂μ) = 0 :=
      le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hbound)
        (integral_nonneg (hnn t))
    have hae : ∀ᵐ ω ∂μ, ω ∈ D → Y t ω = 0 :=
      (ae_restrict_iff' hD).1 ((setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ (hnn t)) (hint t).integrableOn).1 hzero)
    filter_upwards [hae] with ω hω
    intro s hst hs
    apply hω
    apply mem_iInter.2
    intro n
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := hu.exists_mem_open
      ((isOpen_lt (hc ω) continuous_const).inter isOpen_Iio)
      (show ({r | Y r ω < 1 / ((n : ℝ) + 1)} ∩ Iio t).Nonempty from
        ⟨s, by simpa [hs] using hδ, hst⟩)
    refine ⟨k, ?_⟩
    rw [min_eq_left (show u k ≤ t from hk.2.le)]
    exact hk.1.le
  filter_upwards [ae_all_iff.mpr (fun k => hfixed (u k))] with ω hω
  intro s t hst hs
  rcases hst.eq_or_lt with rfl | hst
  · exact hs
  · by_contra ht
    obtain ⟨k, hk⟩ := hu.exists_mem_open
      ((isOpen_ne_fun (hc ω) continuous_const).inter isOpen_Ioi)
      (show ({r | Y r ω ≠ 0} ∩ Ioi s).Nonempty from ⟨t, ht, hst⟩)
    exact hk.1 (hω k s hk.2 hs)

end Absorption

private theorem ae_sweep_stays_one (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → X s ω = 1 → X t ω = 1 := by
  let b := conditionedSweepDrift α 0
  let Y (t : ℝ≥0) (ω : Ω) := 1 - X t ω
  let B (t : ℝ≥0) (ω : Ω) := ∫ r in (0 : ℝ)..(t : ℝ), b (X (Real.toNNReal r) ω)
  have hY : StronglyAdapted ℱ Y := fun t =>
    stronglyMeasurable_const.sub (hX.2.2.1 t)
  have hXi (t : ℝ≥0) : Integrable (X t) μ :=
    integrable_sweep_comp hX continuous_id t
  have hM := hX.2.2.2 id (contDiff_id : ContDiff ℝ 2 (id : ℝ → ℝ))
  have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := funext deriv_id
  simp only [diffusionGenerator, hd, deriv_const, mul_zero, zero_add, mul_one, id_eq] at hM
  change Martingale (fun t ω => X t ω - X 0 ω - B t ω) ℱ μ at hM
  have hBi (t : ℝ≥0) : Integrable (B t) μ := by
    refine (((hXi t).sub (hXi 0)).sub (hM.integrable t)).congr (ae_of_all _ fun ω => ?_)
    change X t ω - X 0 ω - (X t ω - X 0 ω - B t ω) = B t ω
    ring
  have hBm {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) : B s ω ≤ B t ω := by
    have hc : Continuous (fun r : ℝ => b (X (Real.toNNReal r) ω)) :=
      (continuous_conditionedSweepDrift α).comp ((hX.2.1 ω).comp continuous_real_toNNReal)
    have hB := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
    have hnonneg : 0 ≤ ∫ r in (s : ℝ)..(t : ℝ), b (X (Real.toNNReal r) ω) := by
      apply intervalIntegral.integral_nonneg (by exact_mod_cast hst)
      intro y _
      have hy := (hX.1 (Real.toNNReal y) ω).2
      have hU := sweepAverage_pos α (X (Real.toNNReal y) ω)
      have hD : 0 < sweepScaleDensity α 0 (X (Real.toNNReal y) ω) := exp_pos _
      dsimp only [b]
      rw [conditionedSweepDrift_eq]
      exact mul_nonneg (sub_nonneg.2 hy) (by positivity)
    dsimp [B]
    rw [← hB]
    linarith
  have hset {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
      (∫ ω in A, Y t ω ∂μ) ≤ ∫ ω in A, Y s ω ∂μ := by
    have hAm := ℱ.le s A hA
    have hE := hM.setIntegral_eq hst hA
    have hcalc (u : ℝ≥0) :
        (∫ ω in A, X u ω - X 0 ω - B u ω ∂μ) =
          (∫ ω in A, X u ω ∂μ) - (∫ ω in A, X 0 ω ∂μ) - ∫ ω in A, B u ω ∂μ := by
      have h₁ : Integrable (fun ω => X u ω - X 0 ω) (μ.restrict A) :=
        ((hXi u).sub (hXi 0)).integrableOn
      exact (integral_sub h₁ (hBi u).integrableOn).trans
        (congrArg (fun y => y - ∫ ω in A, B u ω ∂μ)
          (integral_sub (hXi u).integrableOn (hXi 0).integrableOn))
    change (∫ ω in A, X s ω - X 0 ω - B s ω ∂μ) =
      ∫ ω in A, X t ω - X 0 ω - B t ω ∂μ at hE
    rw [hcalc, hcalc] at hE
    have hbound := setIntegral_mono_on (hBi s).integrableOn (hBi t).integrableOn hAm
      (fun ω _ => hBm hst ω)
    dsimp only [Y]
    have hc (u : ℝ≥0) := integral_sub
      (integrable_const (1 : ℝ) (μ := μ)).integrableOn
      ((hXi u).integrableOn (s := A))
    linarith [hc s, hc t]
  have hstay := sweep_stays_zero hY
    (fun t => (integrable_const (1 : ℝ)).sub (hXi t)) hset
    (fun t ω => sub_nonneg.2 (hX.1 t ω).2)
    (fun ω => continuous_const.sub (hX.2.1 ω))
  filter_upwards [hstay] with ω hω s t hst hs
  exact (sub_eq_zero.mp (hω s t hst (by simp [Y, hs]))).symm

private theorem ae_sweep_absorbed_iff (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = 1 ↔ fixationTime X ω ≤ t := by
  filter_upwards [ae_sweep_hits_one hα hX, ae_sweep_stays_one hα hX] with ω hhit hstay t
  have hcl : IsClosed {t | X t ω = 1} := isClosed_eq (hX.2.1 ω) continuous_const
  have hmin := hcl.csInf_mem hhit (OrderBot.bddBelow _)
  exact ⟨fun h => csInf_le (OrderBot.bddBelow _) h, fun h => hstay _ _ h hmin⟩

private theorem ae_tendsto_sweep_occupation (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X) :
    let T (ω : Ω) := (fixationTime X ω : ℝ)
    let q (n : ℕ) (y : ℝ) := (1 - y) * occupationWeight n y
    let A (n : ℕ) (ω : Ω) := ∫ s in (0 : ℝ)..(n : ℝ), q n (X (Real.toNNReal s) ω)
    ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω)) ∧ ∀ n, A n ω ≤ T ω := by
  dsimp only
  let T (ω : Ω) := (fixationTime X ω : ℝ)
  let q (n : ℕ) (y : ℝ) := (1 - y) * occupationWeight n y
  let A (n : ℕ) (ω : Ω) := ∫ s in (0 : ℝ)..(n : ℝ), q n (X (Real.toNNReal s) ω)
  have hq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q n x ∈ Icc (0 : ℝ) 1 :=
    occupationWeight_bounds n hx
  change ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω)) ∧ ∀ n, A n ω ≤ T ω
  filter_upwards [ae_sweep_absorbed_iff hα hX] with ω hω
  have hT : 0 ≤ T ω := (fixationTime X ω).2
  have hqcont (n : ℕ) : Continuous (fun s : ℝ => q n (X (Real.toNNReal s) ω)) := by
    have hcont := (hX.2.1 ω).comp continuous_real_toNNReal
    exact (continuous_const.sub hcont).mul ((contDiff_occupationWeight n).continuous.comp hcont)
  have hAfter (n : ℕ) (s : ℝ) (hs : T ω ≤ s) : q n (X (Real.toNNReal s) ω) = 0 := by
    have h := (hω (Real.toNNReal s)).2 (by
      rw [Real.le_toNNReal_iff_coe_le (hT.trans hs)]
      exact hs)
    simp [q, h]
  have hcut (n : ℕ) :
      A n ω = ∫ s in (0 : ℝ)..min (n : ℝ) (T ω), q n (X (Real.toNNReal s) ω) := by
    by_cases hn : (n : ℝ) ≤ T ω
    · simp [A, min_eq_left hn]
    rw [min_eq_right (le_of_not_ge hn)]
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hqcont n).intervalIntegrable 0 (T ω)) ((hqcont n).intervalIntegrable (T ω) n)
    have hzero : (∫ s in T ω..(n : ℝ), q n (X (Real.toNNReal s) ω)) = 0 := by
      rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ)) ?_]
      · simp
      intro s hs
      rw [uIcc_of_le (le_of_not_ge hn)] at hs
      exact hAfter n s hs.1
    simpa only [hzero, add_zero] using hsum.symm
  refine ⟨?_, fun n => ?_⟩
  · have hlim : Tendsto
        (fun n => ∫ s in (0 : ℝ)..T ω, q n (X (Real.toNNReal s) ω)) atTop (𝓝 (T ω)) := by
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T ω := by rw [ae_iff]; simp
      have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := 0) (b := T ω) (l := atTop)
        (F := fun n s => q n (X (Real.toNNReal s) ω)) (f := fun _ => (1 : ℝ))
        (fun _ => 1) (Eventually.of_forall fun n => (hqcont n).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun s _ => by
          rcases hq n (hX.1 (Real.toNNReal s) ω) with ⟨h₀, h₁⟩
          rwa [Real.norm_eq_abs, abs_of_nonneg h₀]) intervalIntegrable_const ?_
      · simpa using h
      · filter_upwards [hne] with s hs hsI
        rw [uIoc_of_le hT] at hsI
        have hlt : Real.toNNReal s < fixationTime X ω := by
          rw [Real.toNNReal_lt_iff_lt_coe hsI.1.le]
          exact lt_of_le_of_ne hsI.2 hs
        have hne' : X (Real.toNNReal s) ω ≠ 1 := fun he => hlt.not_ge ((hω _).1 he)
        simpa only [ite_eq_right hne'] using tendsto_occupationWeight (hX.1 (Real.toNNReal s) ω)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈T ω⌉₊] with n hn
    have hn' : T ω ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [hcut, min_eq_right hn']
  · rw [hcut]
    have hmin := le_min n.cast_nonneg hT
    calc
      _ ≤ ∫ _ in (0 : ℝ)..min (n : ℝ) (T ω), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hmin ((hqcont n).intervalIntegrable _ _)
          intervalIntegrable_const (fun s _ => (hq n (hX.1 (Real.toNNReal s) ω)).2)
      _ ≤ T ω := by simp

omit [IsProbabilityMeasure μ] in
private theorem integrable_of_tendsto_nonneg {A : ℕ → Ω → ℝ} {T : Ω → ℝ}
    (hi : ∀ n, Integrable (A n) μ) (hn : ∀ n ω, 0 ≤ A n ω)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω)))
    {B : ℝ} (hb : ∀ n, (∫ ω, A n ω ∂μ) ≤ B) : Integrable T μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hT, ?_⟩
  have hfat := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n : ℕ => fun ω => ‖A n ω‖ₑ) (fun n => (hi n).aemeasurable.eNorm)
  have heq : ∫⁻ ω, ‖T ω‖ₑ ∂μ = ∫⁻ ω, liminf (fun n : ℕ => ‖A n ω‖ₑ) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hT] with ω hω
    exact hω.eNorm.liminf_eq.symm
  have hbound (n : ℕ) : ∫⁻ ω, ‖A n ω‖ₑ ∂μ ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn n _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  rw [hasFiniteIntegral_iff_eNorm, heq]
  exact (hfat.trans (Filter.liminf_le_of_frequently_le (Frequently.of_forall hbound))).trans_lt
    ENNReal.ofReal_lt_top

private theorem integral_fixationTime_recessive (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    Integrable (fun ω => (fixationTime X ω : ℝ)) μ ∧
      (∫ ω, (fixationTime X ω : ℝ) ∂μ) = sweepMeanTime α 0 := by
  let T (ω : Ω) := (fixationTime X ω : ℝ)
  let M := sweepMeanTime α 0
  let q (n : ℕ) (y : ℝ) := (1 - y) * occupationWeight n y
  let f (n : ℕ) := sweepPotential α (occupationWeight n)
  let A (n : ℕ) (ω : Ω) := ∫ s in (0 : ℝ)..(n : ℝ), q n (X (Real.toNNReal s) ω)
  have hD (n : ℕ) :
      Integrable (A n) μ ∧ (∫ ω, A n ω ∂μ) = f n 0 - ∫ ω, f n (X n ω) ∂μ := by
    have h := integral_sweep_occupation hX (contDiff_occupationWeight n) (n : ℝ≥0)
    have h₀ : (∫ ω, f n (X 0 ω) ∂μ) = f n 0 := by
      rw [integral_congr_ae (g := fun _ => f n 0) (hX0.mono (fun ω hw => by rw [hw]))]
      simp
    have he := h.2
    change (∫ ω, A n ω ∂μ) =
      (∫ ω, f n (X 0 ω) ∂μ) - ∫ ω, f n (X (n : ℝ≥0) ω) ∂μ at he
    rw [h₀] at he
    exact ⟨h.1, he⟩
  have hq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q n x ∈ Icc (0 : ℝ) 1 :=
    occupationWeight_bounds n hx
  have hf (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      f n x ∈ Icc 0 M :=
    sweepPotential_bounds hα (contDiff_occupationWeight n) (fun _ hx => hq n hx) hx
  have hann (n : ℕ) (ω : Ω) : 0 ≤ A n ω :=
    intervalIntegral.integral_nonneg n.cast_nonneg
      (fun s _ => (hq n (hX.1 (Real.toNNReal s) ω)).1)
  have hA := ae_tendsto_sweep_occupation hα hX
  change ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω)) ∧ ∀ n, A n ω ≤ T ω at hA
  have hInt : Integrable T μ := integrable_of_tendsto_nonneg
    (fun n => (hD n).1) hann (hA.mono fun _ h => h.1) (B := M) (fun n => by
      rw [(hD n).2]
      exact (sub_le_self _ (integral_nonneg fun ω => (hf n (hX.1 _ ω)).1)).trans
        (hf n ⟨le_rfl, zero_le_one⟩).2)
  refine ⟨hInt, ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence T
    (fun n => (hD n).1.aestronglyMeasurable) hInt
    (fun n => by
      filter_upwards [hA] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hann n ω)]
      exact hω.2 n) (hA.mono fun _ h => h.1)
  have hf₀ : Tendsto (fun n => f n 0) atTop (𝓝 M) :=
    tendsto_sweepPotential_occupation hα ⟨le_rfl, zero_le_one⟩
  have hft : Tendsto (fun n : ℕ => ∫ ω, f n (X n ω) ∂μ) atTop (𝓝 0) := by
    have hlim' := tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
      (fun _ => M)
      (fun n => (integrable_sweep_comp hX
        (contDiff_sweepPotential α (contDiff_occupationWeight n)).continuous (n : ℝ≥0)
          |> Integrable.aestronglyMeasurable))
      (integrable_const M) (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf n (hX.1 _ ω)).1]
        exact (hf n (hX.1 _ ω)).2) ?_
    · simpa using hlim'
    · filter_upwards [ae_sweep_absorbed_iff hα hX] with ω hω
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop ⌈T ω⌉₊] with n hn
      have hn' : T ω ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h := (hω (n : ℝ≥0)).2 (by exact_mod_cast hn')
      simp [h, sweepPotential]
  have ht := hf₀.sub hft
  rw [sub_zero] at ht
  exact tendsto_nhds_unique hlim (ht.congr (fun n => (hD n).2.symm))

private theorem integral_fixationTime_sq_recessive (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    let T (ω : Ω) := (fixationTime X ω : ℝ)
    Integrable (fun ω => T ω ^ 2) μ ∧
      (∫ ω, T ω ^ 2 ∂μ) =
        ∫ y in (0 : ℝ)..1, sweepGreen α 0 0 y * (2 * ∫ z in (0 : ℝ)..1, sweepGreen α 0 y z) := by
  dsimp only
  let T (ω : Ω) := (fixationTime X ω : ℝ)
  let M := sweepMeanTime α 0
  let q (n : ℕ) (y : ℝ) := (1 - y) * occupationWeight n y
  let f (n : ℕ) := sweepPotential α (occupationWeight n)
  let g (n : ℕ) (y : ℝ) := 2 * (occupationWeight n y * f n y)
  let H (n : ℕ) := sweepPotential α (g n)
  let A (n : ℕ) (ω : Ω) := ∫ s in (0 : ℝ)..(n : ℝ), q n (X (Real.toNNReal s) ω)
  let F (n : ℕ) (ω : Ω) := f n (X n ω)
  let J (n : ℕ) (ω : Ω) := H n (X n ω)
  have hq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q n x ∈ Icc (0 : ℝ) 1 :=
    occupationWeight_bounds n hx
  have hfc (n : ℕ) : ContDiff ℝ 2 (f n) :=
    contDiff_sweepPotential α (contDiff_occupationWeight n)
  have hf (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f n x ∈ Icc 0 M :=
    sweepPotential_bounds hα (contDiff_occupationWeight n) (fun _ hx => hq n hx) hx
  have hgc (n : ℕ) : ContDiff ℝ 1 (g n) :=
    contDiff_const.mul ((contDiff_occupationWeight n).mul ((hfc n).of_le (by decide)))
  have hg (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (1 - x) * g n x ∈ Icc 0 (2 * M) := by
    have he : (1 - x) * g n x = 2 * (q n x * f n x) := by dsimp [g, q]; ring
    rw [he]
    exact ⟨mul_nonneg (by norm_num) (mul_nonneg (hq n hx).1 (hf n hx).1),
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (hf n hx).1 (hq n hx).2).trans (hf n hx).2) (by norm_num)⟩
  have hH (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : H n x ∈ Icc 0 (2 * M * M) :=
    sweepPotential_mem_Icc hα (hgc n) (fun _ hy => hg n hy) hx
  have hA₀ (n : ℕ) (ω : Ω) : 0 ≤ A n ω := intervalIntegral.integral_nonneg n.cast_nonneg
    (fun s _ => (hq n (hX.1 (Real.toNNReal s) ω)).1)
  have hD (n : ℕ) : Integrable (A n) μ :=
    (integral_sweep_occupation hX (contDiff_occupationWeight n) (n : ℝ≥0)).1
  have hS (n : ℕ) : Integrable (fun ω => A n ω ^ 2) μ ∧ (∫ ω, A n ω ^ 2 ∂μ) =
      H n 0 - (∫ ω, J n ω ∂μ) - 2 * ∫ ω, A n ω * F n ω ∂μ := by
    have h := integral_sweep_occupation_square hα hX (contDiff_occupationWeight n)
      (fun _ hy => hq n hy) (n : ℝ≥0)
    have he := h.2
    change (∫ ω, A n ω ^ 2 ∂μ) =
      (∫ ω, H n (X 0 ω) ∂μ) - (∫ ω, J n ω ∂μ) - 2 * ∫ ω, A n ω * F n ω ∂μ at he
    have h₀ : (∫ ω, H n (X 0 ω) ∂μ) = H n 0 := by
      rw [integral_congr_ae (g := fun _ => H n 0) (hX0.mono fun ω hw => by rw [hw])]
      simp
    rw [h₀] at he
    exact ⟨h.1, he⟩
  have hA := ae_tendsto_sweep_occupation hα hX
  change ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (T ω)) ∧ ∀ n, A n ω ≤ T ω at hA
  have hAs := hA.mono fun ω hω => hω.1.pow 2
  have hInt := integrable_of_tendsto_nonneg (fun n => (hS n).1)
    (fun n ω => sq_nonneg (A n ω)) hAs (B := 2 * M * M) (fun n => by
      rw [(hS n).2]
      have hn₁ : 0 ≤ ∫ ω, J n ω ∂μ := integral_nonneg fun ω => (hH n (hX.1 _ ω)).1
      have hn₂ : 0 ≤ ∫ ω, A n ω * F n ω ∂μ :=
        integral_nonneg fun ω => mul_nonneg (hA₀ n ω) (hf n (hX.1 _ ω)).1
      linarith [(hH n ⟨le_rfl, zero_le_one⟩).2])
  refine ⟨hInt, ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence (fun ω => T ω ^ 2)
    (fun n => (hS n).1.aestronglyMeasurable) hInt (fun n => by
      filter_upwards [hA] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hA₀ n ω) (hω.2 n) 2) hAs
  have hzero : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X n ω = 1 := by
    filter_upwards [ae_sweep_absorbed_iff hα hX] with ω hω
    filter_upwards [eventually_ge_atTop ⌈T ω⌉₊] with n hn
    have hn' : T ω ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (hω (n : ℝ≥0)).2 (by exact_mod_cast hn')
  have hJ : Tendsto (fun n => ∫ ω, J n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
      (fun _ => 2 * M * M)
      (fun n => (integrable_sweep_comp hX
        (contDiff_sweepPotential α (hgc n)).continuous (n : ℝ≥0)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH n (hX.1 _ ω)).1]
        exact (hH n (hX.1 _ ω)).2) ?_
    · simpa using h
    · filter_upwards [hzero] with ω hω
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hω] with n hn
      simp [hn, sweepPotential]
  have hAF : Tendsto (fun n => ∫ ω, A n ω * F n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
      (fun ω => T ω * M)
      (fun n => (hD n).aestronglyMeasurable.mul
        (integrable_sweep_comp hX (hfc n).continuous (n : ℝ≥0)).aestronglyMeasurable)
      ((integral_fixationTime_recessive hα hX hX0).1.mul_const M) (fun n => by
        filter_upwards [hA] with ω hω
        have hF := hf n (hX.1 (n : ℝ≥0) ω)
        change ‖A n ω * F n ω‖ ≤ T ω * M
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA₀ n ω) hF.1)]
        exact mul_le_mul (hω.2 n) hF.2 hF.1 (fixationTime X ω).2) ?_
    · simpa using h
    · filter_upwards [hzero] with ω hω
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hω] with n hn
      simp [f, hn, sweepPotential]
  have hH₀ := tendsto_sweepPotential hα hgc (fun n _ hy => hg n hy)
    (q := fun y => 2 * ∫ z in (0 : ℝ)..1, sweepGreen α 0 y z)
    (fun y hy => by
      have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hqy : Tendsto (fun n => q n y) atTop (𝓝 1) := by
        simpa only [ite_eq_right hy.2.ne] using tendsto_occupationWeight hy'
      have he (n : ℕ) : (1 - y) * g n y = 2 * (q n y * f n y) := by dsimp [g, q]; ring
      simpa only [one_mul, he] using
        (hqy.mul (tendsto_sweepPotential_occupation hα hy')).const_mul 2)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have ht := (hH₀.sub hJ).sub (hAF.const_mul 2)
  simp only [mul_zero, sub_zero] at ht
  exact tendsto_nhds_unique hlim (ht.congr fun n => (hS n).2.symm)

end Martingale

/-! ## Cancellation of the upper triangle in the variance -/

private theorem continuousOn_recessiveGreen_initial (α : ℝ) :
    ContinuousOn (sweepGreen α 0 0) (Ioo (0 : ℝ) 1) := by
  have hS : Continuous (sweepScale α 0) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_recessiveScale α y).continuousAt
  have hD := continuous_sweepScaleDensity α 0
  refine ((Continuous.continuousOn (f := fun y =>
      2 * (sweepScale α 0 1 - sweepScale α 0 y) * sweepScale α 0 y) (by fun_prop)).div
    (Continuous.continuousOn (f := fun y =>
      sweepScale α 0 1 * (y * (1 - y)) * sweepScaleDensity α 0 y) (by fun_prop))
    (fun y hy => ?_)).congr (fun y hy => ?_)
  · have hD' : 0 < sweepScaleDensity α 0 y := exp_pos _
    exact (mul_pos (mul_pos (sweepScale_pos α 0 one_pos) (mul_pos hy.1 (sub_pos.2 hy.2)))
      hD').ne'
  · simp only [sweepGreen, ite_eq_left hy.1.le, Pi.div_apply]

/-- Above the diagonal the Green kernel is independent of its starting point. Integrating
this part of the second moment gives the square of the mean. -/
private theorem sweepGreen_secondMoment_sub (α : ℝ) (hα : 0 < α) :
    (∫ y in (0 : ℝ)..1, sweepGreen α 0 0 y * (2 * ∫ z in (0 : ℝ)..1, sweepGreen α 0 y z)) -
      sweepMeanTime α 0 ^ 2 = sweepTimeVariance α 0 := by
  let G := sweepGreen α 0 0
  let M := sweepMeanTime α 0
  let U (y : ℝ) := ∫ z in y..(1 : ℝ), G z
  let L (y : ℝ) := ∫ z in (0 : ℝ)..1, sweepGreen α 0 y z
  let P (y : ℝ) := ∫ z in (0 : ℝ)..y, G z
  have hi : IntervalIntegrable G volume 0 1 := sweepGreen_initial_intervalIntegrable hα
  have hP : ContinuousOn P (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := 1) (f := G) (by
        rw [uIcc_of_le zero_le_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hi)
    simpa only [uIcc_of_le zero_le_one] using h
  have hU (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : U y = M - P y := by
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hi.mono_set (by
        rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hy.2))
      (hi.mono_set (by
        rw [uIcc_of_le hy.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left hy.1))
    change P y + U y = M at he
    linarith
  have hUc : ContinuousOn U (Icc 0 1) := (continuousOn_const.sub hP).congr hU
  have hUb (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : U y ∈ Icc 0 M := by
    have hu : 0 ≤ U y := intervalIntegral.integral_nonneg hy.2 fun z hz =>
      sweepGreen_nonneg α 0 ⟨le_rfl, zero_le_one⟩ ⟨hy.1.trans hz.1, hz.2⟩
    refine ⟨hu, ?_⟩
    rw [hU y hy]
    apply sub_le_self
    exact intervalIntegral.integral_nonneg hy.1 fun z hz =>
      sweepGreen_nonneg α 0 ⟨le_rfl, zero_le_one⟩ ⟨hz.1, hz.2.trans hy.2⟩
  have hLb (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : L y ∈ Icc 0 M := by
    have hf := tendsto_sweepPotential_occupation hα hy
    exact ⟨ge_of_tendsto' hf (fun n => (sweepPotential_bounds hα (contDiff_occupationWeight n)
      (fun _ hz => occupationWeight_bounds n hz) hy).1),
      le_of_tendsto' hf (fun n => (sweepPotential_bounds hα (contDiff_occupationWeight n)
        (fun _ hz => occupationWeight_bounds n hz) hy).2)⟩
  have hI (W : ℝ → ℝ)
      (hW : AEStronglyMeasurable W (volume.restrict (Ioo (0 : ℝ) 1)))
      (hB : ∀ y ∈ Icc (0 : ℝ) 1, W y ∈ Icc 0 M) :
      IntervalIntegrable (fun y => G y * W y) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi
    apply (h.mul_const M).mono' (h.aestronglyMeasurable.mul hW)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hG : 0 ≤ G y := sweepGreen_nonneg α 0 ⟨le_rfl, zero_le_one⟩ ⟨hy.1.le, hy.2.le⟩
    rcases hB y ⟨hy.1.le, hy.2.le⟩ with ⟨ha, hb⟩
    change ‖G y * W y‖ ≤ G y * M
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG ha)]
    exact mul_le_mul_of_nonneg_left hb hG
  have hLi := hI L (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (contDiff_sweepPotential α (contDiff_occupationWeight n)).continuous
      |>.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact tendsto_sweepPotential_occupation hα ⟨hy.1.le, hy.2.le⟩)) hLb
  have hUi := hI U ((hUc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) hUb
  have hFTC : (∫ y in (0 : ℝ)..1, G y * U y) = M ^ 2 / 2 := by
    have hd (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (G y) y :=
      intervalIntegral.integral_hasDerivAt_right
        (hi.mono_set (by
          rw [uIcc_of_le hy.1.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right hy.2.le))
        (measurable_recessiveGreen α 0).stronglyMeasurable.stronglyMeasurableAtFilter
        ((continuousOn_recessiveGreen_initial α).continuousAt (Ioo_mem_nhds hy.1 hy.2))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one ((continuousOn_const.sub hP).pow 2 |>.div_const (-2)) (fun y hy => by
        have h := ((hasDerivAt_const y M).sub (hd y hy)).pow 2 |>.div_const (-2)
        convert h using 1
        rw [hU y ⟨hy.1.le, hy.2.le⟩, Pi.sub_apply]
        ring) hUi
    change (∫ y in (0 : ℝ)..1, G y * U y) = (M - P 1) ^ 2 / (-2) - (M - P 0) ^ 2 / (-2) at he
    have hP₁ : P 1 = M := rfl
    have hP₀ : P 0 = 0 := intervalIntegral.integral_same
    rw [he, hP₀, hP₁]
    ring
  have hsplit (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (∫ z in (0 : ℝ)..y, G y * sweepGreen α 0 y z) = G y * L y - G y * U y := by
    have hi' := intervalIntegrable_recessiveGreen hα hy
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hi'.mono_set (by
        rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hy.2))
      (hi'.mono_set (by
        rw [uIcc_of_le hy.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hy.1))
    have hEq : (∫ z in y..(1 : ℝ), sweepGreen α 0 y z) = U y := by
      apply intervalIntegral.integral_congr (μ := volume)
      intro z hz
      rw [uIcc_of_le hy.2] at hz
      dsimp [G]
      rw [sweepGreen, sweepGreen, ite_eq_left hz.1, ite_eq_left (hy.1.trans hz.1)]
    rw [intervalIntegral.integral_const_mul]
    rw [hEq] at he
    change (∫ z in (0 : ℝ)..y, sweepGreen α 0 y z) + U y = L y at he
    rw [← he]
    ring
  rw [sweepTimeVariance, intervalIntegral.integral_congr (g := fun y => G y * L y - G y * U y)
    (fun y hy => hsplit y (by rwa [uIcc_of_le zero_le_one] at hy)),
    intervalIntegral.integral_sub hLi hUi, hFTC]
  change (∫ y in (0 : ℝ)..1, G y * (2 * L y)) - M ^ 2 =
    2 * ((∫ y in (0 : ℝ)..1, G y * L y) - M ^ 2 / 2)
  have he : (fun y => G y * (2 * L y)) = (fun y => 2 * (G y * L y)) := by
    funext y
    ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

private theorem variance_fixationTime_recessive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    variance (fun ω => (fixationTime X ω : ℝ)) μ = sweepTimeVariance α 0 := by
  obtain ⟨hm, he⟩ := integral_fixationTime_recessive hα hX hX0
  obtain ⟨hs, hE⟩ := integral_fixationTime_sq_recessive hα hX hX0
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hs), he]
  simp only [Pi.pow_apply]
  rw [hE]
  exact sweepGreen_secondMoment_sub α hα

end Helpers

/-- **Length of the recessive sweep.** Let `h = 0`. For every sample space `Ω` and every family
of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every
`α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α 0` with
`X_α 0 = 0` almost surely, the fixation times `T*_α = fixationTime X_α` satisfy, as `α → ∞`,

`E[T*_α] - (4 c_cat / √π) (1 / √α) ~ 3 log α / (2α)`,

with `c_cat = Real.catalanConstant`, and there is `c > 0` with `V[T*_α] ~ c / α`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 1, equations (3.3) and (3.4) (not read; unverified). -/
public theorem fixationTime_recessive (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    ((fun α => ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α - 4 * Real.catalanConstant / √π * (1 / √α))
        ~[atTop] fun α => 3 * log α / (2 * α)) ∧
      ∃ c : ℝ, 0 < c ∧
        (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop] fun α => c / α
    := by
  constructor
  · refine sweepMeanTime_recessive_asymptotic.congr_left ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have := hμ α
    rw [(integral_fixationTime_recessive hα (hX α hα) (hX0 α hα)).2]
  · obtain ⟨c, hc, h⟩ := sweepTimeVariance_recessive_asymptotic
    refine ⟨c, hc, h.congr_left ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have := hμ α
    exact (variance_fixationTime_recessive hα (hX α hα) (hX0 α hα)).symm

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
