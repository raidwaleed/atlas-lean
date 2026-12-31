/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LotkaCharacteristicEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Lotka transform without a last reproductive age

We apply `charFun` and `charFunComplex` to the extension of a density by zero to negative
ages. We retain the moment condition of `IsNetMaternity.integrable_exp`, but not the age
cutoff required by `charFun_shape`, `sign_of_charFun_eq_one` and `re_lt_of_charFunComplex_eq_one`.
-/

@[expose] public section

namespace Domains.Biology.Ecology.LotkaTransform

open MeasureTheory Filter Topology Real Set
open Domains.Biology.Ecology.LotkaCharacteristicRoot (charFun charFun_indicator charFun_zero)
open WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted (charFunComplex)

local notation "μ" => volume.restrict (Ici (0 : ℝ))

variable {φ : ℝ → ℝ}

private theorem integral_lt_of_weights (hφ : ∀ a ≥ 0, 0 ≤ φ a) (hne : ¬ φ =ᵐ[μ] 0)
    {f g : ℝ → ℝ} (hf : Integrable (fun a => f a * φ a) μ)
    (hg : Integrable (fun a => g a * φ a) μ) (hlt : ∀ᵐ a ∂μ, f a < g a) :
    ∫ a, f a * φ a ∂μ < ∫ a, g a * φ a ∂μ := by
  have hle : (fun a => f a * φ a) ≤ᵐ[μ] fun a => g a * φ a := by
    filter_upwards [hlt, ae_restrict_mem measurableSet_Ici] with a ha ha₀
    exact mul_le_mul_of_nonneg_right ha.le (hφ a ha₀)
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun he => hne ?_
  filter_upwards [hlt, (integral_eq_iff_of_ae_le hf hg hle).mp he] with a ha heq
  by_contra h
  exact ha.ne (mul_right_cancel₀ h heq)

private theorem one_lt_of_nonreal_root (hφ : ∀ a ≥ 0, 0 ≤ φ a) (hne : ¬ φ =ᵐ[μ] 0)
    {z : ℂ} (him : z.im ≠ 0) (hz : charFunComplex ((Ici 0).indicator φ) z = 1)
    (hint : Integrable (fun a => exp (-z.re * a) * φ a) μ) :
    1 < charFun ((Ici 0).indicator φ) z.re := by
  have heq : ∫ a : ℝ, Complex.exp (-z * a) * φ a ∂μ = 1 := by
    rw [← integral_indicator measurableSet_Ici, ← hz, charFunComplex]
    congr 1
    funext a
    by_cases ha : a ∈ Ici (0 : ℝ) <;> simp [ha, neg_mul]
  have hi := Integrable.of_integral_ne_zero (heq.trans_ne one_ne_zero)
  have hre := congrArg Complex.re heq
  rw [← RCLike.re_to_complex, ← integral_re hi] at hre
  have hreal (a : ℝ) : RCLike.re (Complex.exp (-z * a) * φ a) =
      exp (-(z.re * a)) * cos (z.im * a) * φ a := by
    simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, neg_mul]
  have hri := hi.re
  simp only [hreal, Complex.one_re] at hre hri
  rw [charFun_indicator _ _ measurableSet_Ici, ← hre]
  refine integral_lt_of_weights hφ hne hri (by simpa only [neg_mul] using hint) ?_
  have hoff : ∀ᵐ a ∂μ, ∀ n : ℤ, a ≠ n * (2 * π) / z.im :=
    ae_all_iff.mpr fun n => Measure.ae_ne _ _
  filter_upwards [hoff] with a ha
  apply mul_lt_of_lt_one_right (exp_pos _)
  refine (cos_le_one _).lt_of_ne fun h => ?_
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp h
  exact ha n (by rw [hn, mul_div_cancel_left₀ a him])

private theorem tendsto_atBot_of_moment (hm : Measurable φ) (hφ : ∀ a ≥ 0, 0 ≤ φ a)
    (hne : ¬ φ =ᵐ[μ] 0) (hint : ∀ s : ℝ, Integrable (fun a => exp (-s * a) * φ a) μ)
    (hpos : ∀ᵐ a ∂μ, 0 < a) :
    Tendsto (fun s : ℝ => ∫ a, exp (-s * a) * φ a ∂μ) atBot atTop := by
  have le_exp (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  have hi : Integrable (fun a => a * φ a) μ := by
    refine (hint (-1)).mono' (measurable_id.mul hm).aestronglyMeasurable ?_
    filter_upwards [hpos] with a ha
    rw [Real.norm_of_nonneg (mul_nonneg ha.le (hφ a ha.le)), neg_neg, one_mul]
    exact mul_le_mul_of_nonneg_right (le_exp a) (hφ a ha.le)
  have hfirst : 0 < ∫ a, a * φ a ∂μ := by
    simpa using integral_lt_of_weights hφ hne (f := fun _ => 0) (by simp) hi hpos
  refine tendsto_atTop_mono (fun s => ?_) (tendsto_neg_atBot_atTop.atTop_mul_const hfirst)
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.const_mul (-s)) (hint s) ?_
  filter_upwards [hpos] with a ha
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_exp _) (hφ a ha.le)

variable (hm : Measurable φ) (hφ : ∀ a ≥ 0, 0 ≤ φ a) (hne : ¬ φ =ᵐ[μ] 0)
  (hint : ∀ s : ℝ, Integrable (fun a => exp (-s * a) * φ a) μ)

include hm hφ hne hint

/-- For a measurable density nonnegative on `[0,∞)`, nonzero on a set of positive measure
there and integrable there against every real exponential weight, the Lotka transform is
continuous and strictly decreasing on `ℝ`. It tends to infinity at `-∞` and to zero at `+∞`.

Source: ATLAS, `LotkaCharacteristicRoot.charFun` and `IsNetMaternity.integrable_exp` for
the transform and the moment condition. No bounded reproductive span is assumed. -/
theorem shape :
    let F := charFun ((Ici 0).indicator φ)
    Continuous F ∧ StrictAnti F ∧ Tendsto F atBot atTop ∧ Tendsto F atTop (𝓝 0) := by
  let f (s a : ℝ) := exp (-s * a) * φ a
  have heq : charFun ((Ici 0).indicator φ) = fun s => ∫ a, f s a ∂μ := by
    funext s
    simp only [charFun_indicator _ _ measurableSet_Ici, f, neg_mul]
  have hpos : ∀ᵐ a ∂μ, 0 < a := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, Measure.ae_ne μ 0] with a ha ha₀
    exact lt_of_le_of_ne ha ha₀.symm
  have bound {s t : ℝ} (hst : s ≤ t) : ∀ᵐ a ∂μ, ‖f t a‖ ≤ f s a := by
    filter_upwards [hpos] with a ha
    have h := hφ a ha.le
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le h)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hst) ha.le)) h
  have meas (s : ℝ) : AEStronglyMeasurable (f s) μ := (hint s).aestronglyMeasurable
  rw [heq]
  refine ⟨continuous_iff_continuousAt.mpr ?_, ?_, tendsto_atBot_of_moment hm hφ hne hint hpos, ?_⟩
  · intro s
    refine continuousAt_of_dominated (.of_forall meas) ?_ (hint (s - 1)) ?_
    · filter_upwards [lt_mem_nhds (sub_lt_self s zero_lt_one)] with t ht using bound ht.le
    · exact .of_forall fun a =>
        ((continuous_neg.mul continuous_const).rexp.mul continuous_const).continuousAt
  · intro s t hst
    exact integral_lt_of_weights hφ hne (hint t) (hint s) (hpos.mono fun a ha =>
      exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hst) ha))
  · simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (l := atTop) (F := f) (f := fun _ => 0) (f 0) (.of_forall meas)
      ((eventually_ge_atTop 0).mono fun _ hs => bound hs) (hint 0) (hpos.mono fun a ha => by
        simpa [f] using (tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.atBot_mul_const ha)).mul_const (φ a))

/-- A measurable density nonnegative on `[0,∞)`, not almost everywhere zero there, with
all exponential moments finite there, has a unique real Lotka root. Its sign is the sign of
the net reproduction ratio minus one.

Source: ATLAS, `LotkaCharacteristicRoot.charFun` and `sign_of_charFun_eq_one` for the
transform and the net reproduction ratio. The age cutoff is omitted. -/
theorem existsUnique_and_replacement :
    let F := charFun ((Ici 0).indicator φ)
    let R := ∫ a, φ a ∂μ
    (∃! r, F r = 1) ∧ ∀ r, F r = 1 → (0 < r ↔ 1 < R) ∧ (r = 0 ↔ R = 1) ∧ (r < 0 ↔ R < 1) := by
  obtain ⟨hc, ha, hbot, htop⟩ := shape hm hφ hne hint
  constructor
  · obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc
      ((htop.eventually (gt_mem_nhds zero_lt_one)).exists.imp fun _ h => h.le)
      (hbot.eventually_ge_atTop 1).exists
    exact ⟨r, hr, fun s hs => ha.injective (hs.trans hr.symm)⟩
  · intro r hr
    rw [← integral_indicator measurableSet_Ici, ← charFun_zero, ← hr]
    exact ⟨ha.lt_iff_gt.symm, eq_comm.trans ha.injective.eq_iff.symm, ha.lt_iff_gt.symm⟩

/-- For a measurable, nonnegative net maternity density on `[0,∞)` with all exponential
moments finite and not almost everywhere zero there, every nonreal Lotka root has real part
strictly below the real root.

Source: ATLAS, `charFunComplex` and `IsNetMaternity.integrable_exp` for the complex transform
and the moment condition. No last reproductive age is required. -/
theorem re_lt_of_nonreal_root {r : ℝ} (hr : charFun ((Ici 0).indicator φ) r = 1)
    {z : ℂ} (hz : charFunComplex ((Ici 0).indicator φ) z = 1) (him : z.im ≠ 0) : z.re < r := by
  apply (shape hm hφ hne hint).2.1.lt_iff_gt.mp
  rw [hr]
  exact one_lt_of_nonreal_root hφ hne him hz (hint z.re)

end Domains.Biology.Ecology.LotkaTransform
