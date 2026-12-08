/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.RemoteSensing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Eddington–Barbier relation -/

open Filter MeasureTheory Set
open scoped Topology

namespace WantedExt.Physics

private lemma integrableOn_exp_neg_div {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun t : ℝ => Real.exp (-t / ν)) (Ioi 0) := by
  have hneg : -ν⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hν)
  have h := integrableOn_exp_mul_Ioi hneg 0
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  congr 1
  ring

private lemma integrableOn_mul_exp_neg_div {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t / ν)) (Ioi 0) := by
  have h2ν : 0 < 2 * ν := by positivity
  have hdom : IntegrableOn (fun t : ℝ => (2 * ν) * Real.exp (-t / (2 * ν))) (Ioi 0) :=
    (integrableOn_exp_neg_div h2ν).const_mul (2 * ν)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t * Real.exp (-t / ν))
      (volume.restrict (Ioi 0)) :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_neg.div_const ν))).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  have hle : t / (2 * ν) ≤ Real.exp (t / (2 * ν)) := by
    linarith [Real.add_one_le_exp (t / (2 * ν))]
  have ht_le : t ≤ (2 * ν) * Real.exp (t / (2 * ν)) := by
    rwa [div_le_iff₀ h2ν, mul_comm] at hle
  calc
    t * Real.exp (-t / ν) ≤ ((2 * ν) * Real.exp (t / (2 * ν))) * Real.exp (-t / ν) :=
      mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
    _ = (2 * ν) * (Real.exp (t / (2 * ν)) * Real.exp (-t / ν)) := by ring
    _ = (2 * ν) * Real.exp (t / (2 * ν) + (-t / ν)) := by rw [← Real.exp_add]
    _ = (2 * ν) * Real.exp (-t / (2 * ν)) := by
      congr 2
      field_simp
      ring

private lemma tendsto_exp_neg_div_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ => Real.exp (-t / ν)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -t / ν) atTop atBot := by
    have hdiv : Tendsto (fun t : ℝ => t / ν) atTop atTop :=
      tendsto_id.atTop_div_const hν
    have hneg : Tendsto (fun t : ℝ => -(t / ν)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    exact hneg.congr fun t => by ring
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_mul_exp_neg_div_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ => t * Real.exp (-t / ν)) atTop (𝓝 0) := by
  have h2ν : 0 < 2 * ν := by positivity
  have hupper : Tendsto (fun t : ℝ => (2 * ν) * Real.exp (-t / (2 * ν))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_div_atTop h2ν).const_mul (2 * ν)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hle : t / (2 * ν) ≤ Real.exp (t / (2 * ν)) := by
      linarith [Real.add_one_le_exp (t / (2 * ν))]
    have ht_le : t ≤ (2 * ν) * Real.exp (t / (2 * ν)) := by
      rwa [div_le_iff₀ h2ν, mul_comm] at hle
    calc
      t * Real.exp (-t / ν) ≤ ((2 * ν) * Real.exp (t / (2 * ν))) * Real.exp (-t / ν) :=
        mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
      _ = (2 * ν) * (Real.exp (t / (2 * ν)) * Real.exp (-t / ν)) := by ring
      _ = (2 * ν) * Real.exp (t / (2 * ν) + (-t / ν)) := by rw [← Real.exp_add]
      _ = (2 * ν) * Real.exp (-t / (2 * ν)) := by
        congr 2
        field_simp
        ring

private lemma integral_exp_neg_div_div {ν : ℝ} (hν : 0 < ν) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t / ν) / ν = 1 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -Real.exp (-x / ν)) (Real.exp (-t / ν) / ν) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -x / ν) (-1 / ν) t := by
      simpa using (hasDerivAt_id t).neg.div_const ν
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t / ν) / ν) (Ioi 0) :=
    (integrableOn_exp_neg_div hν).div_const ν
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t / ν)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_div_atTop hν).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

private lemma integral_mul_exp_neg_div_div {ν : ℝ} (hν : 0 < ν) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t / ν) / ν = ν := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(x + ν) * Real.exp (-x / ν)) (t * Real.exp (-t / ν) / ν) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -(x + ν)) (-1) t :=
      ((hasDerivAt_id t).add_const ν).neg
    have h2 : HasDerivAt (fun x => -x / ν) (-1 / ν) t := by
      simpa using (hasDerivAt_id t).neg.div_const ν
    have h3 := h2.exp
    have h4 := h1.mul h3
    convert h4 using 1
    field_simp
    ring
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-t / ν) / ν) (Ioi 0) :=
    (integrableOn_mul_exp_neg_div hν).div_const ν
  have hlim : Tendsto (fun t : ℝ => -(t + ν) * Real.exp (-t / ν)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(t * Real.exp (-t / ν)) - ν * Real.exp (-t / ν))
        atTop (𝓝 0) := by
      have ha := (tendsto_mul_exp_neg_div_atTop hν).neg
      have hb := (tendsto_exp_neg_div_atTop hν).const_mul ν
      simpa using ha.sub hb
    exact h1.congr fun t => by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

/-- In a semi-infinite plane-parallel atmosphere, let optical depth `t ≥ 0` increase inward.
For `0 < μ ≤ 1`, a continuous source `S` of at most linear growth and a differentiable intensity
`I` satisfying `μ * I' = I - S` and `exp (-t / μ) * I t → 0` have emergent intensity
`I 0 = ∫ t in Ici 0, S t * exp (-t / μ) / μ`; this integral converges. Derivatives are taken within
`Ici 0`, so the surface derivative is a right derivative. This is the semi-infinite counterpart
of `EarthScience.RadiativeTransfer.explicit_form`.

Write `I₀ ν` for the source integral in direction `ν`. If `S t = a + b * t` for `t ≥ 0`, then
`I 0 = a + b * μ = S μ`, and `I₀ ν = a + b * ν = S ν` for every `0 < ν ≤ 1`. The emergent flux
`F = 2 * π * ∫ ν in 0..1, I₀ ν * ν` equals both `π * (a + 2 * b / 3)` and `π * S (2 / 3)`.
When `a + b ≠ 0`, the limb-darkening quotient is `I₀ ν / I₀ 1 = (a + b * ν) / (a + b)`.
The evaluations at optical depths `μ` and `2 / 3` assume that the source is affine.

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf),
slide “Emergent intensity from atmosphere” (slide 12, intensity relation in the gray Eddington
atmosphere), and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the flux relation and Eddington–Milne model. The quotient follows by dividing the intensity
relation by its value at `ν = 1`; neither lecture states it in this form. -/
public theorem eddington_barbier (S I : ℝ → ℝ) (μ : ℝ) (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hS : ContinuousOn S (Ici 0))
    (hGrowth : ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), |S t| ≤ C * (1 + t))
    (hI : DifferentiableOn ℝ I (Ici 0))
    (hODE : ∀ t ∈ Ici (0 : ℝ), μ * derivWithin I (Ici 0) t = I t - S t)
    (hInfinity : Tendsto (fun t => Real.exp (-t / μ) * I t) atTop (𝓝 0)) :
    let I₀ : ℝ → ℝ := fun ν => ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν
    IntegrableOn (fun t => S t * Real.exp (-t / μ) / μ) (Ici 0) ∧ I 0 = I₀ μ ∧
      ∀ (a b : ℝ) (_hLinear : ∀ t ∈ Ici (0 : ℝ), S t = a + b * t),
        (I 0 = a + b * μ ∧ I 0 = S μ) ∧
        (∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν = a + b * ν ∧ I₀ ν = S ν) ∧
        IntervalIntegrable (fun ν => I₀ ν * ν) volume 0 1 ∧
        (let F : ℝ := 2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν
         F = Real.pi * (a + 2 * b / 3) ∧ F = Real.pi * S (2 / 3)) ∧
        (a + b ≠ 0 → ∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν / I₀ 1 = (a + b * ν) / (a + b)) := by
  intro I₀
  have hμ_pos : 0 < μ := hμ.1
  -- Step 1: Integrability of the emergent-intensity integrand on `Ici 0`.
  have hInt : IntegrableOn (fun t => S t * Real.exp (-t / μ) / μ) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    obtain ⟨C, hC⟩ := hGrowth
    have hdom : IntegrableOn
        (fun t : ℝ => (|C| / μ) * (Real.exp (-t / μ) + t * Real.exp (-t / μ))) (Ioi 0) :=
      ((integrableOn_exp_neg_div hμ_pos).add (integrableOn_mul_exp_neg_div hμ_pos)).const_mul
        (|C| / μ)
    have hmeas : AEStronglyMeasurable (fun t => S t * Real.exp (-t / μ) / μ)
        (volume.restrict (Ioi 0)) := by
      have hS_oi : ContinuousOn S (Ioi 0) := hS.mono Ioi_subset_Ici_self
      have hcont : ContinuousOn (fun t => S t * Real.exp (-t / μ) / μ) (Ioi 0) :=
        (hS_oi.mul (Real.continuous_exp.comp (continuous_neg.div_const μ)).continuousOn).div_const μ
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ∈ Ici (0 : ℝ) := le_of_lt ht
    have hSt : |S t| ≤ |C| * (1 + t) :=
      (hC t ht0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [ht0.out]))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hμ_pos]
    calc
      |S t| * Real.exp (-t / μ) / μ
          ≤ |C| * (1 + t) * Real.exp (-t / μ) / μ := by
            gcongr
      _ = |C| / μ * (Real.exp (-t / μ) + t * Real.exp (-t / μ)) := by ring
  -- Step 2: Emergent intensity identity `I 0 = I₀ μ` via improper FTC on `Ioi 0`.
  have hEmergent : I 0 = I₀ μ := by
    let g : ℝ → ℝ := fun t => Real.exp (-t / μ) * I t
    have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
      have h1 : ContinuousWithinAt (fun t : ℝ => Real.exp (-t / μ)) (Ici 0) 0 :=
        (Real.continuous_exp.comp (continuous_neg.div_const μ)).continuousWithinAt
      exact h1.mul (hI.continuousOn 0 self_mem_Ici)
    have hg_deriv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt g (-(S t * Real.exp (-t / μ) / μ)) t := by
      intro t ht
      have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
      have hI_at : DifferentiableAt ℝ I t := (hI t (le_of_lt ht)).differentiableAt hmem
      have hI_deriv : HasDerivAt I (derivWithin I (Ici 0) t) t := by
        rw [derivWithin_of_mem_nhds hmem]
        exact hI_at.hasDerivAt
      have hexp_deriv : HasDerivAt (fun x => Real.exp (-x / μ))
          (Real.exp (-t / μ) * (-1 / μ)) t :=
        (by simpa using (hasDerivAt_id t).neg.div_const μ :
          HasDerivAt (fun x => -x / μ) (-1 / μ) t).exp
      have hmul := hexp_deriv.mul hI_deriv
      convert hmul using 1
      have hode := hODE t (le_of_lt ht)
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      field_simp
      linarith
    have hInt_neg : IntegrableOn (fun t => -(S t * Real.exp (-t / μ) / μ)) (Ioi 0) :=
      (hInt.mono_set Ioi_subset_Ici_self).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hInt_neg hInfinity
    have hg0 : g 0 = I 0 := by simp [g]
    rw [integral_neg, hg0, zero_sub] at hftc
    have hIci : I₀ μ = ∫ t in Ioi (0 : ℝ), S t * Real.exp (-t / μ) / μ :=
      MeasureTheory.integral_Ici_eq_integral_Ioi
    linarith
  refine ⟨hInt, hEmergent, ?_⟩
  -- Step 3: Affine source consequences.
  intro a b hLinear
  have hI0_eval : ∀ ν : ℝ, 0 < ν → I₀ ν = a + b * ν := by
    intro ν hν
    have hIci : I₀ ν = ∫ t in Ioi (0 : ℝ), S t * Real.exp (-t / ν) / ν :=
      MeasureTheory.integral_Ici_eq_integral_Ioi
    rw [hIci]
    have hcongr : ∫ t in Ioi (0 : ℝ), S t * Real.exp (-t / ν) / ν =
        ∫ t in Ioi (0 : ℝ),
          (a * (Real.exp (-t / ν) / ν) + b * (t * Real.exp (-t / ν) / ν)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hLinear t (le_of_lt ht)]
      ring
    rw [hcongr,
      integral_add ((integrableOn_exp_neg_div hν).div_const ν |>.const_mul a)
        ((integrableOn_mul_exp_neg_div hν).div_const ν |>.const_mul b),
      integral_const_mul, integral_const_mul,
      integral_exp_neg_div_div hν, integral_mul_exp_neg_div_div hν]
    ring
  have hI0_Ioc : ∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν = a + b * ν ∧ I₀ ν = S ν := by
    intro ν hν
    have hval := hI0_eval ν hν.1
    exact ⟨hval, hval.trans (hLinear ν (le_of_lt hν.1)).symm⟩
  have hI0_μ : I 0 = a + b * μ ∧ I 0 = S μ := by
    rw [hEmergent]
    exact hI0_Ioc μ hμ
  have hPolyInt : IntervalIntegrable (fun ν : ℝ => (a + b * ν) * ν) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hI0_int : IntervalIntegrable (fun ν => I₀ ν * ν) volume 0 1 := by
    refine hPolyInt.congr fun ν hν => ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hν
    rw [(hI0_Ioc ν hν).1]
  have hFlux_int : ∫ ν in (0 : ℝ)..1, I₀ ν * ν = a / 2 + b / 3 := by
    have hcongr : ∫ ν in (0 : ℝ)..1, I₀ ν * ν = ∫ ν in (0 : ℝ)..1, (a + b * ν) * ν := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with ν hν
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hν
      rw [(hI0_Ioc ν hν).1]
    rw [hcongr]
    have hderiv : ∀ ν ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => a * x ^ 2 / 2 + b * x ^ 3 / 3) ((a + b * ν) * ν) ν := by
      intro ν _
      have h1 : HasDerivAt (fun x : ℝ => a * x ^ 2 / 2) (a * ν) ν := by
        convert (((hasDerivAt_pow 2 ν).const_mul a).div_const 2) using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ => b * x ^ 3 / 3) (b * ν ^ 2) ν := by
        convert (((hasDerivAt_pow 3 ν).const_mul b).div_const 3) using 1
        ring
      convert h1.add h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hPolyInt]
    ring
  refine ⟨hI0_μ, hI0_Ioc, hI0_int, ?_, ?_⟩
  · dsimp only
    rw [hFlux_int]
    have hS23 : S (2 / 3) = a + b * (2 / 3) := hLinear (2 / 3) (by norm_num)
    constructor
    · ring
    · rw [hS23]
      ring
  · intro hab ν hν
    have h1 : I₀ 1 = a + b := by
      simpa using (hI0_Ioc 1 ⟨zero_lt_one, le_rfl⟩).1
    rw [(hI0_Ioc ν hν).1, h1]

end WantedExt.Physics
