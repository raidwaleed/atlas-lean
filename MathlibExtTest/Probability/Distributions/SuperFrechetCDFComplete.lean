/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SuperFrechetCDFComplete
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for `MathlibExt.Probability.Distributions.SuperFrechetCDFComplete`

Includes:
- Positive nonzero test constructing the standard Fréchet law $\nu$ via
  `StieltjesFunction.measure` and pushing forward by $f(y) = y^2$ to obtain a genuinely
  super-Fréchet law $\mu \in \mathrm{superFrechetClass}$, verifying $0 < \mathrm{cdf}\,\mu(4) < 1$,
  $1 / (-\log(\mathrm{cdf}\,\mu(4))) = 2$, strict monotonicity, concavity on $(0, \infty)$, and
  the right-hand limit $0$ at $0$.
- Genuine negative boundary test at $\mu = \delta_1$ (a probability measure not in
  `superFrechetClass`): $\mathrm{cdf}\,\delta_1(1) = 1$, violating $\mathrm{cdf}\,\mu(x) < 1$
  for all $x > 0$.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Distributions.SuperFrechetCDFComplete

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable def frechetFun (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-1 / x) else 0

lemma frechetFun_mono : Monotone frechetFun := by
  intro a b hab
  unfold frechetFun
  split_ifs with ha hb hb
  · apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le ha hab
  · linarith
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma frechetFun_tendsto_zero_right :
    Tendsto frechetFun (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-1 / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hneg : Tendsto (fun x : ℝ => -x⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
      tendsto_neg_atTop_atBot.comp hinv
    have hexp : Tendsto (fun x : ℝ => Real.exp (-x⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    refine hexp.congr fun x => ?_
    simp [neg_div, one_div]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [frechetFun, mem_Ioi.mp hx]

lemma frechetFun_right_cont (x : ℝ) :
    ContinuousWithinAt frechetFun (Ici x) x := by
  by_cases hx : 0 < x
  · have hcont : ContinuousAt (fun y : ℝ => Real.exp (-1 / y)) x :=
      Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.div continuousAt_id hx.ne'))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [frechetFun, hx])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with y hy
    simp [frechetFun, mem_Ioi.mp hy]
  · have hxle : x ≤ 0 := le_of_not_gt hx
    rcases eq_or_lt_of_le hxle with rfl | hxneg
    · rw [ContinuousWithinAt, show frechetFun 0 = 0 by simp [frechetFun]]
      have hIci : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by ext y; simp [le_iff_eq_or_lt, eq_comm]
      rw [hIci, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, frechetFun_tendsto_zero_right⟩
      rw [nhdsWithin_singleton]
      simpa [frechetFun] using tendsto_pure_nhds frechetFun 0
    · have hconst : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici x) x :=
        continuousWithinAt_const
      refine hconst.congr_of_eventuallyEq ?_ (by simp [frechetFun, not_lt.mpr hxneg.le])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxneg)] with y hy
      simp [frechetFun, not_lt.mpr (le_of_lt (mem_Iio.mp hy))]

noncomputable def frechetStieltjes : StieltjesFunction ℝ where
  toFun := frechetFun
  mono' := frechetFun_mono
  right_continuous' := frechetFun_right_cont

private lemma frechetStieltjes_tendsto_atBot :
    Tendsto frechetStieltjes atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  change (0 : ℝ) = frechetFun x
  simp [frechetFun, not_lt.mpr hx]

private lemma frechetStieltjes_tendsto_atTop :
    Tendsto frechetStieltjes atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-1 / x)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ => (-1 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hdiv
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change Real.exp (-1 / x) = frechetFun x
  simp [frechetFun, hx]

/-- Positive nonzero test: pushing the standard Fréchet law forward by $f(y) = y^2$ produces a
super-Fréchet law $\mu$ with $0 < \mathrm{cdf}\,\mu(4) < 1$,
$1 / (-\log(\mathrm{cdf}\,\mu(4))) = 2$, and strictly increasing concave $g$ tending to $0$ at
$0^+$. -/
theorem superFrechetClass_cdf_sq_positive :
    let ν := frechetStieltjes.measure
    let f : ℝ → ℝ := fun y => y ^ 2
    let μ := ν.map f
    let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
    (0 < cdf μ 4 ∧ cdf μ 4 < 1) ∧
    g 4 = 2 ∧
    StrictMonoOn g (Ioi 0) ∧
    ConcaveOn ℝ (Ioi 0) g ∧
    Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro ν f μ g
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [StieltjesFunction.measure_univ _ frechetStieltjes_tendsto_atBot
      frechetStieltjes_tendsto_atTop]
    simp
  have hcdf_ν : cdf ν = frechetStieltjes :=
    cdf_measure_stieltjesFunction frechetStieltjes frechetStieltjes_tendsto_atBot
      frechetStieltjes_tendsto_atTop
  have hf_meas : Measurable f := measurable_id.pow_const 2
  have hlaw : HasLaw f μ ν := ⟨hf_meas.aemeasurable, rfl⟩
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply_of_aemeasurable hf_meas.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hf_mono : StrictMonoOn f (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    dsimp only [f]
    nlinarith
  have hf_conv : ConvexOn ℝ (Ici 0) f := convexOn_pow 2
  have hμ : μ ∈ superFrechetClass := by
    refine ⟨hprob_μ, ν, f, hprob_ν, ?_, ?_, hf_mono, hf_conv,
      fun x _ => sq_nonneg x, by norm_num [f], hlaw⟩
    · intro x hx; rw [hcdf_ν]; change frechetFun x = _; simp [frechetFun, hx]
    · intro x hx; rw [hcdf_ν]; change frechetFun x = _; simp [frechetFun, not_lt.mpr hx]
  obtain ⟨h01, hrep, hmono, hconc, htend⟩ := superFrechetClass_cdf hμ
  have hg4 : g 4 = 2 := by
    have h4 := hrep ν f hprob_ν
      (fun x hx => by rw [hcdf_ν]; change frechetFun x = _; simp [frechetFun, hx])
      (fun x hx => by rw [hcdf_ν]; change frechetFun x = _; simp [frechetFun, not_lt.mpr hx])
      hf_mono hf_conv (fun x _ => sq_nonneg x) (by norm_num [f]) hlaw 4 (by norm_num)
    dsimp only [g]
    dsimp only at h4
    rw [h4]
    have hsq : f 2 = 4 := by norm_num [f]
    rw [← hsq]
    exact hf_mono.injOn.leftInvOn_invFunOn (by norm_num : (2 : ℝ) ∈ Ici 0)
  exact ⟨h01 4 (by norm_num), hg4, hmono, hconc, htend⟩

/-- Genuine negative boundary test: the Dirac probability measure $\delta_1$ is not in
`superFrechetClass`, and the conclusion $\forall x > 0,\, 0 < \mathrm{cdf}\,\mu(x) < 1$ of
`superFrechetClass_cdf` fails at $x = 1$. -/
theorem superFrechetClass_cdf_dirac_fails :
    ¬ (∀ x : ℝ, 0 < x → 0 < cdf (Measure.dirac (1 : ℝ)) x ∧
        cdf (Measure.dirac (1 : ℝ)) x < 1) := by
  intro h
  have h1 := (h 1 one_pos).2
  have hcdf1 : cdf (Measure.dirac (1 : ℝ)) 1 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  linarith

end MathlibExtTest.Probability.Distributions.SuperFrechetCDFComplete
