/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SuperFrechet
public import Mathlib.Data.Set.Function
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Distribution Functions of Super-Fréchet Laws

This file proves `ProbabilityTheory.superFrechetClass_cdf` (Chen and Shneer, *ASTIN Bulletin*
2026, Section 4): for any law $\mu \in \mathrm{superFrechetClass}$ with distribution function
$F = \mathrm{cdf}\,\mu$, we have $0 < F(x) < 1$ for all $x > 0$, the transformed quantile
function $g(x) = 1 / (-\log F(x))$ is strictly increasing and concave on $(0, \infty)$ with
$\lim_{x \to 0^+} g(x) = 0$, and for every defining representation $\mu = f_*\nu$ (with $\nu$
standard Fréchet and $f : [0, \infty) \to [0, \infty)$ strictly increasing, convex, and
$f(0) = 0$) we have $g(x) = f|_{[0,\infty)}^{-1}(x)$ for all $x > 0$.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

section Helpers

private lemma continuousOn_Ici_of_convex_zero {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Ici 0) f) (hf_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf0 : f 0 = 0) :
    ContinuousOn f (Ici 0) := by
  have hcont_Ioi : ContinuousOn f (Ioi 0) := by
    simpa [interior_Ici] using hf_conv.continuousOn_interior
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h1 : 0 ≤ f 1 := hf_nn 1 zero_le_one
    refine ⟨min 1 (ε / (f 1 + 1)), lt_min one_pos (div_pos hε (by linarith)), ?_⟩
    intro y hy hdist
    have hy0 : 0 ≤ y := hy
    have hylt : y < min 1 (ε / (f 1 + 1)) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hdist
      exact hdist
    have hy1 : y ≤ 1 := (lt_of_lt_of_le hylt (min_le_left _ _)).le
    have hyε : y < ε / (f 1 + 1) := lt_of_lt_of_le hylt (min_le_right _ _)
    have hconv_le : f y ≤ y * f 1 := by
      have h := hf_conv.2 (self_mem_Ici) (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
        (sub_nonneg.mpr hy1) hy0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hf0] at h
      exact h
    have hfy_nn : 0 ≤ f y := hf_nn y hy0
    rw [hf0, Real.dist_eq, sub_zero, abs_of_nonneg hfy_nn]
    have hmul : y * (f 1 + 1) < ε := (lt_div_iff₀ (by linarith : 0 < f 1 + 1)).mp hyε
    nlinarith
  · exact (hcont_Ioi x hxpos).mono_of_mem_nhdsWithin (Ioi_mem_nhds hxpos |> nhdsWithin_le_nhds)

private lemma exists_unique_preimage_Ioi {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) (hf_conv : ConvexOn ℝ (Ici 0) f)
    (hf_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf0 : f 0 = 0) {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ f y = x ∧ Function.invFunOn f (Ici 0) x = y := by
  have hf1 : 0 < f 1 := by
    rw [← hf0]
    exact hf_mono self_mem_Ici (show (1 : ℝ) ∈ Ici 0 from zero_le_one) one_pos
  set M : ℝ := max 1 (x / f 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hx_le_fM : x ≤ f M := by
    have hconv := hf_conv.2 self_mem_Ici hM0
      (sub_nonneg.mpr ((div_le_one hMpos).mpr hM1)) (div_nonneg zero_le_one hMpos.le) (by ring)
    simp only [smul_eq_mul, hf0, mul_zero, zero_add] at hconv
    rw [one_div_mul_cancel hMpos.ne'] at hconv
    have hmul : M * f 1 ≤ f M := by
      have := mul_le_mul_of_nonneg_left hconv hMpos.le
      field_simp [hMpos.ne'] at this
      linarith
    have hxM : x ≤ M * f 1 := by
      have h1 : x / f 1 ≤ M := le_max_right _ _
      exact (div_le_iff₀ hf1).mp h1
    exact le_trans hxM hmul
  have hcont : ContinuousOn f (Icc 0 M) :=
    (continuousOn_Ici_of_convex_zero hf_conv hf_nn hf0).mono Icc_subset_Ici_self
  have hmem : x ∈ Icc (f 0) (f M) := ⟨by rw [hf0]; exact hx.le, hx_le_fM⟩
  obtain ⟨y, hyIcc, hfy⟩ := intermediate_value_Icc hM0 hcont hmem
  have hy0 : 0 ≤ y := hyIcc.1
  have hypos : 0 < y := by
    rcases eq_or_lt_of_le hy0 with rfl | hpos
    · rw [hf0] at hfy; linarith
    · exact hpos
  have hinv : Function.invFunOn f (Ici 0) x = y := by
    rw [← hfy]
    exact hf_mono.injOn.leftInvOn_invFunOn hy0
  exact ⟨y, hypos, hfy, hinv⟩

private lemma cdf_eq_exp_of_representation {μ ν : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν_pos : ∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x))
    (hν_nonpos : ∀ x : ℝ, x ≤ 0 → cdf ν x = 0)
    (hf_mono : StrictMonoOn f (Ici 0)) (hf_conv : ConvexOn ℝ (Ici 0) f)
    (hf_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf0 : f 0 = 0)
    (hlaw : HasLaw f μ ν) {x : ℝ} (hx : 0 < x) :
    let y := Function.invFunOn f (Ici 0) x
    0 < y ∧ f y = x ∧ cdf μ x = Real.exp (-1 / y) := by
  obtain ⟨y, hypos, hfy, hinv⟩ := exists_unique_preimage_Ioi hf_mono hf_conv hf_nn hf0 hx
  refine ⟨by rwa [hinv], by rwa [hinv], ?_⟩
  rw [hinv]
  have hν_Iic0 : ν (Iic 0) = 0 := by
    have h0 := hν_nonpos 0 le_rfl
    rw [cdf_eq_real, measureReal_def] at h0
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top ν _)
  have hset_ae : f ⁻¹' Iic x =ᵐ[ν] Iic y := by
    have hae : ∀ᵐ z ∂ν, 0 < z := by
      rw [ae_iff]
      convert hν_Iic0 using 2
      ext z; simp
    filter_upwards [hae] with z hz
    simp only [mem_preimage, mem_Iic]
    rw [← hfy]
    exact hf_mono.le_iff_le hz.le hypos.le
  have hμ_meas : μ (Iic x) = ν (Iic y) := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
    exact measure_congr hset_ae
  rw [cdf_eq_real, measureReal_def, hμ_meas, ← measureReal_def, ← cdf_eq_real, hν_pos y hypos]

end Helpers

/-- **Distribution functions of super-Fréchet laws.** Let `μ ∈ superFrechetClass` and
`F = cdf μ`. Then `0 < F x < 1` for every `x > 0`. The function
`g x = 1 / (-Real.log (F x))` is strictly increasing and concave on `(0, ∞)` and tends to
zero as `x` tends to zero through positive values. For every defining representation of
`μ` as the law of `f(Y)`, where `Y` has the Fréchet law and `f` satisfies the conditions in
`superFrechetClass`, `g x` equals the inverse of the restriction of `f` to `[0, ∞)` for
all `x > 0`; this inverse is expressed by `Function.invFunOn f (Set.Ici 0)`.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, the characterization after
Definition 4 used in the proof of Theorem 2, https://doi.org/10.1017/asb.2025.10053. -/
theorem superFrechetClass_cdf {μ : Measure ℝ} (hμ : μ ∈ superFrechetClass) :
    let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
    (∀ x : ℝ, 0 < x → 0 < cdf μ x ∧ cdf μ x < 1) ∧
      (∀ (ν : Measure ℝ) (f : ℝ → ℝ),
        IsProbabilityMeasure ν →
        (∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x)) →
        (∀ x : ℝ, x ≤ 0 → cdf ν x = 0) →
        StrictMonoOn f (Set.Ici 0) →
        ConvexOn ℝ (Set.Ici 0) f →
        (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) →
        f 0 = 0 →
        HasLaw f μ ν →
        ∀ x : ℝ, 0 < x → g x = Function.invFunOn f (Set.Ici 0) x) ∧
      StrictMonoOn g (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) g ∧
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases hμ with ⟨hprob_μ, ν₀, f₀, hprob_ν₀, hν₀_pos, hν₀_nonpos, hf₀_mono, hf₀_conv,
    hf₀_nn, hf₀_0, hlaw₀⟩
  intro g
  have hrep : ∀ (ν : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure ν →
      (∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x)) →
      (∀ x : ℝ, x ≤ 0 → cdf ν x = 0) →
      StrictMonoOn f (Set.Ici 0) →
      ConvexOn ℝ (Set.Ici 0) f →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) →
      f 0 = 0 →
      HasLaw f μ ν →
      ∀ x : ℝ, 0 < x → g x = Function.invFunOn f (Set.Ici 0) x := by
    intro ν f hprob_ν hν_pos hν_nonpos hf_mono hf_conv hf_nn hf0 hlaw x hx
    obtain ⟨hypos, _, hcdf⟩ :=
      cdf_eq_exp_of_representation hν_pos hν_nonpos hf_mono hf_conv hf_nn hf0 hlaw hx
    simp only [g, hcdf, Real.log_exp]
    have hyne : Function.invFunOn f (Ici 0) x ≠ 0 := hypos.ne'
    field_simp [hyne]
  have hg_props : ∀ x : ℝ, 0 < x → 0 < g x ∧ f₀ (g x) = x := by
    intro x hx
    obtain ⟨hypos, hfy, _⟩ :=
      cdf_eq_exp_of_representation hν₀_pos hν₀_nonpos hf₀_mono hf₀_conv hf₀_nn hf₀_0 hlaw₀ hx
    have hgx := hrep ν₀ f₀ hprob_ν₀ hν₀_pos hν₀_nonpos hf₀_mono hf₀_conv hf₀_nn hf₀_0 hlaw₀ x hx
    rw [hgx]
    exact ⟨hypos, hfy⟩
  refine ⟨?_, hrep, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hypos, _, hcdf⟩ :=
      cdf_eq_exp_of_representation hν₀_pos hν₀_nonpos hf₀_mono hf₀_conv hf₀_nn hf₀_0 hlaw₀ hx
    rw [hcdf]
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hypos
  · intro x₁ hx₁ x₂ hx₂ hlt
    obtain ⟨hg1_pos, hf1⟩ := hg_props x₁ hx₁
    obtain ⟨hg2_pos, hf2⟩ := hg_props x₂ hx₂
    by_contra hle
    have hge : g x₂ ≤ g x₁ := le_of_not_gt hle
    have hfge : f₀ (g x₂) ≤ f₀ (g x₁) := hf₀_mono.monotoneOn hg2_pos.le hg1_pos.le hge
    linarith
  · refine ⟨convex_Ioi 0, ?_⟩
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    obtain ⟨hg1_pos, hf1⟩ := hg_props x₁ hx₁
    obtain ⟨hg2_pos, hf2⟩ := hg_props x₂ hx₂
    have hcomb_pos : 0 < a • x₁ + b • x₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hx₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx₁) (mul_nonneg hb hx₂.le)
    obtain ⟨hgcomb_pos, hfcomb⟩ := hg_props (a • x₁ + b • x₂) hcomb_pos
    have hconv_le : f₀ (a • g x₁ + b • g x₂) ≤ f₀ (g (a • x₁ + b • x₂)) := by
      rw [hfcomb]
      have h := hf₀_conv.2 hg1_pos.le hg2_pos.le ha hb hab
      rwa [hf1, hf2] at h
    have hcomb_nn : 0 ≤ a • g x₁ + b • g x₂ :=
      add_nonneg (mul_nonneg ha hg1_pos.le) (mul_nonneg hb hg2_pos.le)
    exact (hf₀_mono.le_iff_le hcomb_nn hgcomb_pos.le).mp hconv_le
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hfε : 0 < f₀ ε := by
      rw [← hf₀_0]
      exact hf₀_mono self_mem_Ici hε.le hε
    refine ⟨f₀ ε, hfε, ?_⟩
    intro x hx hdist
    have hxpos : 0 < x := hx
    have hxlt : x < f₀ ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hxpos.le] at hdist
      exact hdist
    obtain ⟨hgx_pos, hfgx⟩ := hg_props x hxpos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgx_pos.le]
    by_contra hge
    have hle : ε ≤ g x := le_of_not_gt hge
    have hf_le : f₀ ε ≤ f₀ (g x) := hf₀_mono.monotoneOn hε.le hgx_pos.le hle
    linarith

end ProbabilityTheory
