/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DelayedHIVEducation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic

/-!
# Positivity, permanence and endemic stability of the delayed HIV/AIDS model

Proves all three theorems from `WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted`:
* `nonneg_of_inPhaseSet`: solutions starting in `𝒳_u` remain nonnegative for all `t ≥ 0`.
* `permanence`: for `β₁, β₂ ≤ β₀` and `𝒟₀ < β₀`, uniform permanence `liminf I ≥ m > 0` and
  `limsup I ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))`.
* `endemic_isLinearlyStable_of_u_eq_zero`: without delay (`u = 0`) and under
  `(q / η) (β₁ γ₁ + β₂ γ₂) ≤ 𝒟₀ (𝒟₀ + (q / η) γ)`, the endemic equilibrium is linearly stable
  on an interval `(𝒟₀, β₀,max)` and not linearly stable at a finite endpoint `β₀,max`.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021); published in Computational and Applied
  Mathematics 40(6) (2021), article 210, doi:10.1007/s40314-021-01601-8.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted

open Domains.Biology.Epidemiology.DelayedHIVEducation

/-! ### Helper ODE comparison & barrier lemmas -/

private lemma eventually_nonneg_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {t₀ d : ℝ}
    (hf : HasDerivWithinAt f d (Ici t₀) t₀) (hf0 : f t₀ = 0) (hd : 0 < d) :
    ∃ ε > 0, ∀ t ∈ Icc t₀ (t₀ + ε), 0 ≤ f t := by
  have hslope : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 d) := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hf
    have hdiff : Ioi t₀ \ {t₀} = Ioi t₀ := Set.sdiff_singleton_eq_self (lt_irrefl t₀)
    rwa [hdiff] at hf
  have hev : ∀ᶠ t in 𝓝[>] t₀, 0 < slope f t₀ t :=
    hslope.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨r / 2, half_pos hr, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [hf0]
  · have hmem : dist t t₀ < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
      linarith [ht.2]
    have hsl := hball hmem hlt
    rw [slope_def_field, hf0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hsl
    exact hsl.le

/-- Monotonicity from a nonnegative right derivative on `[a, b]`. -/
private lemma le_of_hasDerivWithinAt_nonneg_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hnn : ∀ t ∈ Ico a b, 0 ≤ f' t) :
    f a ≤ f b := by
  by_contra hlt
  push Not at hlt
  let ε := (f a - f b) / (2 * (b - a) + 1)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  let g : ℝ → ℝ := fun t => f t - f a + ε * (t - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hf.sub continuousOn_const).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_a : g a = 0 := by simp [g]
  have hg_b : g b < 0 := by
    have h1 : ε * (b - a) < f a - f b := by
      have hden : 0 < 2 * (b - a) + 1 := by linarith
      rw [show ε * (b - a) = (f a - f b) * (b - a) / (2 * (b - a) + 1) by ring, div_lt_iff₀ hden]
      nlinarith
    dsimp [g]; linarith
  let S := {s ∈ Icc a b | ∀ r ∈ Icc a s, 0 ≤ g r}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, fun r hr => by
    have : r = a := le_antisymm hr.2 hr.1; rw [this, hg_a]⟩
  have hS_bdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  let t₀ := sSup S
  have ht₀_ge : a ≤ t₀ :=
    (le_csSup hS_bdd hS_ne.some_mem).trans' (by linarith [hS_ne.some_mem.1.1])
  have ht₀_le : t₀ ≤ b := csSup_le hS_ne (fun s hs => hs.1.2)
  have hg_nonneg : ∀ r ∈ Icc a t₀, 0 ≤ g r := by
    intro r hr
    by_cases hrt : r < t₀
    · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne hrt
      exact hsS.2 r ⟨hr.1, hrs.le⟩
    · have hreq : r = t₀ := le_antisymm hr.2 (not_lt.mp hrt)
      rw [hreq]
      by_contra hneg; push Not at hneg
      have hopen := (hg_cont t₀ ⟨ht₀_ge, ht₀_le⟩).eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen
      have ht₀_gt : a < t₀ := by
        rcases eq_or_lt_of_le ht₀_ge with heq | hlt'
        · rw [← heq, hg_a] at hneg; linarith
        · exact hlt'
      obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne (show max a (t₀ - δ / 2) < t₀ by
        exact max_lt ht₀_gt (by linarith))
      have hs_in : s ∈ Icc a b := hsS.1
      have hs_ball : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hS_bdd hsS])]
        have : t₀ - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hrs
        linarith
      have hgs_neg : g s < 0 := hball hs_ball hs_in
      have hgs_nn : 0 ≤ g s := hsS.2 s ⟨hsS.1.1, le_rfl⟩
      linarith
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_le fun heq => by
    have := hg_nonneg b ⟨hab, heq ▸ le_rfl⟩; linarith
  have hgt₀_eq : g t₀ = 0 := by
    apply le_antisymm _ (hg_nonneg t₀ ⟨ht₀_ge, le_rfl⟩)
    by_contra hpos; push Not at hpos
    have hopen := (hg_cont t₀ ⟨ht₀_ge, ht₀_le⟩).eventually (lt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    let s := min b (t₀ + δ / 2)
    have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
    have hsS : s ∈ S := by
      refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
      by_cases hrt : r ≤ t₀
      · exact hg_nonneg r ⟨hr.1, hrt⟩
      · have hr_in : r ∈ Icc a b := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
        have hr_ball : dist r t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith [hr.2.trans (min_le_right _ _)]
        exact (hball hr_ball hr_in).le
    have := le_csSup hS_bdd hsS
    linarith
  have hgd : HasDerivWithinAt g (f' t₀ + ε) (Ici t₀) t₀ := by
    have h1 := (hd t₀ ⟨ht₀_ge, ht₀_lt⟩).sub_const (f a)
    have h2 : HasDerivWithinAt (fun t => ε * (t - a)) (ε * 1) (Ici t₀) t₀ :=
      ((hasDerivWithinAt_id t₀ (Ici t₀)).sub_const a).const_mul ε
    convert h1.add h2 using 1
    ring
  have hgd_pos : 0 < f' t₀ + ε := by linarith [hnn t₀ ⟨ht₀_ge, ht₀_lt⟩]
  obtain ⟨δ, hδ, hδ_nn⟩ := eventually_nonneg_of_hasDerivWithinAt_pos hgd hgt₀_eq hgd_pos
  let s := min b (t₀ + δ)
  have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
  have hsS : s ∈ S := by
    refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
    by_cases hrt : r ≤ t₀
    · exact hg_nonneg r ⟨hr.1, hrt⟩
    · exact hδ_nn r ⟨by linarith, hr.2.trans (min_le_right _ _)⟩
  have := le_csSup hS_bdd hsS
  linarith

/-- Finite-interval comparison upper bound for `f' ≤ K - k * f` on `[a, b]` with `k > 0`. -/
private lemma le_of_hasDerivWithinAt_le_Icc {f f' : ℝ → ℝ} {a b K k : ℝ}
    (hab : a ≤ b) (hk : 0 < k) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, f' t ≤ K - k * f t) :
    f b ≤ K / k + (f a - K / k) * Real.exp (-(k * (b - a))) := by
  let g : ℝ → ℝ := fun t => Real.exp (k * (t - a)) * (K / k - f t)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      (continuousOn_const.sub hf)
  have hg_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt g
        (Real.exp (k * (t - a)) * (k * (K / k - f t) - f' t)) (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => Real.exp (k * (s - a)))
        (Real.exp (k * (t - a)) * k) (Ici t) t := by
      have := (((hasDerivWithinAt_id t (Ici t)).sub_const a).const_mul k).exp
      simpa [mul_one] using this
    have h2 : HasDerivWithinAt (fun s => K / k - f s) (-f' t) (Ici t) t :=
      (hd t ht).const_sub (K / k)
    have h3 := h1.mul h2
    convert h3 using 1; ring
  have hg_nn : ∀ t ∈ Ico a b, 0 ≤ Real.exp (k * (t - a)) * (k * (K / k - f t) - f' t) := by
    intro t ht
    apply mul_nonneg (Real.exp_pos _).le
    have hK : k * (K / k) = K := mul_div_cancel₀ K hk.ne'
    linarith [hle t ht]
  have hmono := le_of_hasDerivWithinAt_nonneg_Icc hab hg_cont hg_deriv hg_nn
  dsimp [g] at hmono
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hmono
  have hexp_pos : 0 < Real.exp (k * (b - a)) := Real.exp_pos _
  have h1 : K / k - f a ≤ Real.exp (k * (b - a)) * (K / k - f b) := hmono
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(k * (b - a)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
  linarith

/-- Exponential lower bound for `f' ≥ -c * f` on `[a, b]`. -/
private lemma ge_mul_exp_of_hasDerivWithinAt_ge_Icc {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hge : ∀ t ∈ Ico a b, -c * f t ≤ f' t) :
    f a * Real.exp (-(c * (b - a))) ≤ f b := by
  let g : ℝ → ℝ := fun t => Real.exp (c * (t - a)) * f t
  have hg_cont : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hf
  have hg_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt g (Real.exp (c * (t - a)) * (c * f t + f' t)) (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => Real.exp (c * (s - a)))
        (Real.exp (c * (t - a)) * c) (Ici t) t := by
      have := (((hasDerivWithinAt_id t (Ici t)).sub_const a).const_mul c).exp
      simpa [mul_one] using this
    convert h1.mul (hd t ht) using 1; ring
  have hg_nn : ∀ t ∈ Ico a b, 0 ≤ Real.exp (c * (t - a)) * (c * f t + f' t) := fun t ht =>
    mul_nonneg (Real.exp_pos _).le (by linarith [hge t ht])
  have hmono := le_of_hasDerivWithinAt_nonneg_Icc hab hg_cont hg_deriv hg_nn
  dsimp [g] at hmono
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hmono
  have h2 := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-(c * (b - a)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
  linarith

/-! ### Part 1: Nonnegativity of solutions (`nonneg_of_inPhaseSet`) -/

private lemma S₀_nonneg_of_inPhaseSet {p : Params} (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) (hS₀0 : 0 ≤ S₀ 0) :
    ∀ t, 0 ≤ t → 0 ≤ S₀ t := by
  intro t₁ ht₁
  by_contra hneg; push Not at hneg
  let S := {s ∈ Icc 0 t₁ | ∀ r ∈ Icc 0 s, 0 ≤ S₀ r}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, fun r hr => by
    have : r = 0 := le_antisymm hr.2 hr.1; rwa [this]⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
  let t₀ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd hS_ne.some_mem |>.trans' hS_ne.some_mem.1.1
  have ht₀_le : t₀ ≤ t₁ := csSup_le hS_ne (fun s hs => hs.1.2)
  have hnn : ∀ r ∈ Icc 0 t₀, 0 ≤ S₀ r := by
    intro r hr
    by_cases hrt : r < t₀
    · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne hrt
      exact hsS.2 r ⟨hr.1, hrs.le⟩
    · have hreq : r = t₀ := le_antisymm hr.2 (not_lt.mp hrt)
      rw [hreq]
      by_contra hlt; push Not at hlt
      have hopen := hx.continuous_S₀.continuousAt.eventually (gt_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen
      have ht₀_gt : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀_ge with heq | hlt'
        · rw [← heq] at hlt; linarith
        · exact hlt'
      obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne
        (max_lt ht₀_gt (by linarith : t₀ - δ / 2 < t₀))
      have hs_ball : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hS_bdd hsS])]
        linarith [lt_of_le_of_lt (le_max_right _ _) hrs]
      linarith [hball hs_ball, hsS.2 s ⟨hsS.1.1, le_rfl⟩]
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_le fun heq => by
    have := hnn t₁ ⟨ht₁, heq ▸ le_rfl⟩; linarith
  have hS₀_zero : S₀ t₀ = 0 := by
    apply le_antisymm _ (hnn t₀ ⟨ht₀_ge, le_rfl⟩)
    by_contra hpos; push Not at hpos
    have hopen := hx.continuous_S₀.continuousAt.eventually (lt_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    let s := min t₁ (t₀ + δ / 2)
    have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
    have hsS : s ∈ S := by
      refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
      by_cases hrt : r ≤ t₀
      · exact hnn r ⟨hr.1, hrt⟩
      · have : dist r t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith [hr.2.trans (min_le_right _ _)]
        exact (hball this).le
    linarith [le_csSup hS_bdd hsS]
  have hd := hx.hasDerivWithinAt_S₀ t₀ ht₀_ge
  rw [hS₀_zero] at hd
  have hd' : HasDerivWithinAt S₀ p.B (Ici t₀) t₀ := by simpa using hd
  obtain ⟨δ, hδ, hδ_nn⟩ := eventually_nonneg_of_hasDerivWithinAt_pos hd' hS₀_zero hp.B_pos
  let s := min t₁ (t₀ + δ)
  have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
  have hsS : s ∈ S := by
    refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
    by_cases hrt : r ≤ t₀
    · exact hnn r ⟨hr.1, hrt⟩
    · exact hδ_nn r ⟨by linarith, hr.2.trans (min_le_right _ _)⟩
  linarith [le_csSup hS_bdd hsS]

private lemma neg_mul_le_mul_of_ge_neg {a b K E : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (ha1 : -E ≤ a) (ha2 : a ≤ K) (hb1 : -E ≤ b) (hb2 : b ≤ K) :
    -(K * E) ≤ a * b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have : 0 ≤ a * b := mul_nonneg ha hb
      have : 0 ≤ K * E := mul_nonneg hK hE
      linarith
    · have h1 : a * (-E) ≤ a * b := mul_le_mul_of_nonneg_left hb1 ha
      have h2 : K * (-E) ≤ a * (-E) := by nlinarith
      linarith
  · by_cases hb : 0 ≤ b
    · have h1 : (-E) * b ≤ a * b := mul_le_mul_of_nonneg_right ha1 hb
      have h2 : (-E) * K ≤ (-E) * b := by nlinarith
      linarith
    · have : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge hb)
      have : 0 ≤ K * E := mul_nonneg hK hE
      linarith

/-- **Nonnegativity of solutions of the delayed HIV/AIDS model.** Let the parameters `p` be
admissible (`Params.Admissible`) and let `(S₀, S₁, S₂, Z, I)` be a solution
(`Params.IsSolution`) whose initial state `(S₀(0), S₁(0), S₂(0), Z(0))` with history `I` lies in
the phase set `𝒳_u` (`Params.InPhaseSet`). Then `S₀(t), S₁(t), S₂(t), Z(t), I(t) ≥ 0` for every
`t ≥ 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 2, "Positivity and uniform boundedness of
solution". -/
public theorem nonneg_of_inPhaseSet (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I) :
    ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t := by
  obtain ⟨hS₀0, hS₁0, hS₂0, hZ0, hIhist, -, -⟩ := h0
  have hS₀_nn : ∀ t, 0 ≤ t → 0 ≤ S₀ t := S₀_nonneg_of_inPhaseSet hp hx hS₀0
  intro T hT
  refine ⟨hS₀_nn T hT, ?_⟩
  -- Bound all five continuous functions on [-p.u, T].
  have hcomp : IsCompact (Icc (-p.u) T) := isCompact_Icc
  have hne : (Icc (-p.u) T).Nonempty := ⟨0, by linarith [hp.u_nonneg], hT⟩
  obtain ⟨K₀, hK₀⟩ := hcomp.exists_bound_of_continuousOn hx.continuous_S₀.continuousOn
  obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn hx.continuous_S₁.continuousOn
  obtain ⟨K₂, hK₂⟩ := hcomp.exists_bound_of_continuousOn hx.continuous_S₂.continuousOn
  obtain ⟨KZ, hKZ⟩ := hcomp.exists_bound_of_continuousOn hx.continuous_Z.continuousOn
  obtain ⟨KI, hKI⟩ := hcomp.exists_bound_of_continuousOn hx.continuous_I.continuousOn
  let K : ℝ := max (max (max K₀ K₁) (max K₂ (max KZ KI))) 1
  have hK_pos : 1 ≤ K := le_max_right _ _
  have hbS₀ : ∀ t ∈ Icc (-p.u) T, |S₀ t| ≤ K := fun t ht =>
    (show |S₀ t| ≤ K₀ by simpa [Real.norm_eq_abs] using hK₀ t ht).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hbS₁ : ∀ t ∈ Icc (-p.u) T, |S₁ t| ≤ K := fun t ht =>
    (show |S₁ t| ≤ K₁ by simpa [Real.norm_eq_abs] using hK₁ t ht).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hbS₂ : ∀ t ∈ Icc (-p.u) T, |S₂ t| ≤ K := fun t ht =>
    (show |S₂ t| ≤ K₂ by simpa [Real.norm_eq_abs] using hK₂ t ht).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hbI : ∀ t ∈ Icc (-p.u) T, |I t| ≤ K := fun t ht =>
    (show |I t| ≤ KI by simpa [Real.norm_eq_abs] using hKI t ht).trans
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_left _ _))
  let C : ℝ := (p.γ₁ + p.γ₂ + p.β₀ + p.β₁ + p.β₂) * K + p.q + p.η + p.μ + p.d + 1
  have hC_pos : 0 < C := by
    have := hp.γ₁_pos; have := hp.γ₂_pos; have := hp.β₀_pos; have := hp.β₁_pos
    have := hp.β₂_pos; have := hp.q_pos; have := hp.η_pos; have := hp.μ_pos; have := hp.d_pos
    positivity
  -- For every δ > 0, the shifted functions u_k(t) = comp_k(t) + δ exp(C t) stay ≥ 0 on [0, T].
  have hshift : ∀ δ > 0,
      0 ≤ S₁ T + δ * Real.exp (C * T) ∧ 0 ≤ S₂ T + δ * Real.exp (C * T) ∧
      0 ≤ Z T + δ * Real.exp (C * T) ∧ 0 ≤ I T + δ * Real.exp (C * T) := by
    intro δ hδ
    let u₁ : ℝ → ℝ := fun t => S₁ t + δ * Real.exp (C * t)
    let u₂ : ℝ → ℝ := fun t => S₂ t + δ * Real.exp (C * t)
    let u₃ : ℝ → ℝ := fun t => Z t + δ * Real.exp (C * t)
    let u₄ : ℝ → ℝ := fun t => I t + δ * Real.exp (C * t)
    have hcont_exp : Continuous (fun t => δ * Real.exp (C * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hcont₁ : Continuous u₁ := hx.continuous_S₁.add hcont_exp
    have hcont₂ : Continuous u₂ := hx.continuous_S₂.add hcont_exp
    have hcont₃ : Continuous u₃ := hx.continuous_Z.add hcont_exp
    have hcont₄ : Continuous u₄ := hx.continuous_I.add hcont_exp
    let S := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, 0 ≤ u₁ r ∧ 0 ≤ u₂ r ∧ 0 ≤ u₃ r ∧ 0 ≤ u₄ r}
    have h0_in : 0 ∈ S := by
      refine ⟨⟨le_rfl, hT⟩, fun r hr => ?_⟩
      have hreq : r = 0 := le_antisymm hr.2 hr.1
      rw [hreq]
      have hI0 : 0 ≤ I 0 := hIhist 0 ⟨by linarith [hp.u_nonneg], le_rfl⟩
      simp only [u₁, u₂, u₃, u₄, mul_zero, Real.exp_zero, mul_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hS_ne : S.Nonempty := ⟨0, h0_in⟩
    have hS_bdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
    let t₀ := sSup S
    have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd h0_in
    have ht₀_le : t₀ ≤ T := csSup_le hS_ne (fun s hs => hs.1.2)
    have hnn_t₀ : ∀ r ∈ Icc 0 t₀, 0 ≤ u₁ r ∧ 0 ≤ u₂ r ∧ 0 ≤ u₃ r ∧ 0 ≤ u₄ r := by
      intro r hr
      by_cases hrt : r < t₀
      · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne hrt
        exact hsS.2 r ⟨hr.1, hrs.le⟩
      · have hreq : r = t₀ := le_antisymm hr.2 (not_lt.mp hrt)
        rw [hreq]
        have hcomp_nn (u : ℝ → ℝ) (hcu : Continuous u) (hu0 : 0 ≤ u 0)
            (hS_u : ∀ s ∈ S, 0 ≤ u s) : 0 ≤ u t₀ := by
          by_contra hlt; push Not at hlt
          have hopen := hcu.continuousAt.eventually (gt_mem_nhds hlt)
          rw [Metric.eventually_nhds_iff] at hopen
          obtain ⟨r₀, hr₀, hball⟩ := hopen
          have ht₀_gt : 0 < t₀ := by
            rcases eq_or_lt_of_le ht₀_ge with heq | hlt'
            · rw [← heq] at hlt; linarith
            · exact hlt'
          obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne
            (max_lt ht₀_gt (by linarith : t₀ - r₀ / 2 < t₀))
          have hs_ball : dist s t₀ < r₀ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hS_bdd hsS])]
            linarith [lt_of_le_of_lt (le_max_right _ _) hrs]
          linarith [hball hs_ball, hS_u s hsS]
        have h0_vals := h0_in.2 0 ⟨le_rfl, le_rfl⟩
        exact ⟨hcomp_nn u₁ hcont₁ h0_vals.1 (fun s hs => (hs.2 s ⟨hs.1.1, le_rfl⟩).1),
               hcomp_nn u₂ hcont₂ h0_vals.2.1 (fun s hs => (hs.2 s ⟨hs.1.1, le_rfl⟩).2.1),
               hcomp_nn u₃ hcont₃ h0_vals.2.2.1 (fun s hs => (hs.2 s ⟨hs.1.1, le_rfl⟩).2.2.1),
               hcomp_nn u₄ hcont₄ h0_vals.2.2.2 (fun s hs => (hs.2 s ⟨hs.1.1, le_rfl⟩).2.2.2)⟩
    have ht₀_eq_T : t₀ = T := by
      by_contra hneT
      have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le hneT
      set E := δ * Real.exp (C * t₀)
      have hE_pos : 0 < E := mul_pos hδ (Real.exp_pos _)
      have hval := hnn_t₀ t₀ ⟨ht₀_ge, le_rfl⟩
      have ht₀_in : t₀ ∈ Icc (-p.u) T := ⟨by linarith [hp.u_nonneg], ht₀_le⟩
      have htu_in : t₀ - p.u ∈ Icc (-p.u) T := ⟨by linarith, by linarith [hp.u_nonneg]⟩
      have hI_delay : -E ≤ I (t₀ - p.u) := by
        by_cases hle0 : t₀ - p.u ≤ 0
        · have := hIhist (t₀ - p.u) ⟨by linarith, hle0⟩; linarith
        · have hge0 : 0 ≤ t₀ - p.u := by linarith
          have hmem : t₀ - p.u ∈ Icc 0 t₀ := ⟨hge0, by linarith [hp.u_nonneg]⟩
          have hu4 := (hnn_t₀ (t₀ - p.u) hmem).2.2.2
          have hexp_le : Real.exp (C * (t₀ - p.u)) ≤ Real.exp (C * t₀) :=
            Real.exp_le_exp.mpr (by nlinarith [hp.u_nonneg])
          have : δ * Real.exp (C * (t₀ - p.u)) ≤ E := mul_le_mul_of_nonneg_left hexp_le hδ.le
          dsimp [u₄] at hu4; linarith
      have hexp_deriv : HasDerivWithinAt (fun t => δ * Real.exp (C * t)) (C * E) (Ici t₀) t₀ := by
        have h1 : HasDerivWithinAt (fun t => δ * Real.exp (C * t))
            (δ * (Real.exp (C * t₀) * (C * 1))) (Ici t₀) t₀ :=
          ((hasDerivWithinAt_id t₀ (Ici t₀)).const_mul C).exp.const_mul δ
        convert h1 using 1; dsimp [E]; ring
      have hCE : C * E =
          p.γ₁ * K * E + p.γ₂ * K * E + p.β₀ * K * E + p.β₁ * K * E + p.β₂ * K * E +
          p.q * E + p.η * E + p.μ * E + p.d * E + E := by
        dsimp [C]; ring
      have hKE_nn : 0 ≤ K * E := mul_nonneg (by linarith) hE_pos.le
      have hγ₁KE : 0 ≤ p.γ₁ * K * E := by rw [mul_assoc]; exact mul_nonneg hp.γ₁_pos.le hKE_nn
      have hγ₂KE : 0 ≤ p.γ₂ * K * E := by rw [mul_assoc]; exact mul_nonneg hp.γ₂_pos.le hKE_nn
      have hβ₀KE : 0 ≤ p.β₀ * K * E := by rw [mul_assoc]; exact mul_nonneg hp.β₀_pos.le hKE_nn
      have hβ₁KE : 0 ≤ p.β₁ * K * E := by rw [mul_assoc]; exact mul_nonneg hp.β₁_pos.le hKE_nn
      have hβ₂KE : 0 ≤ p.β₂ * K * E := by rw [mul_assoc]; exact mul_nonneg hp.β₂_pos.le hKE_nn
      have hqE : 0 ≤ p.q * E := mul_nonneg hp.q_pos.le hE_pos.le
      have hηE : 0 ≤ p.η * E := mul_nonneg hp.η_pos.le hE_pos.le
      have hμE : 0 ≤ p.μ * E := mul_nonneg hp.μ_pos.le hE_pos.le
      have hdE : 0 ≤ p.d * E := mul_nonneg hp.d_pos.le hE_pos.le
      -- Helper: each u_k stays ≥ 0 on [t₀, t₀ + ε_k] for some ε_k > 0.
      have hstep (u : ℝ → ℝ) (hcu : Continuous u) (du : ℝ)
          (hdu : HasDerivWithinAt u du (Ici t₀) t₀) (hunn : 0 ≤ u t₀)
          (hpos_at_zero : u t₀ = 0 → 0 < du) :
          ∃ ε > 0, ∀ r ∈ Icc t₀ (t₀ + ε), 0 ≤ u r := by
        rcases eq_or_lt_of_le hunn with hu0 | hupos
        · exact eventually_nonneg_of_hasDerivWithinAt_pos hdu hu0.symm (hpos_at_zero hu0.symm)
        · have hopen := hcu.continuousAt.eventually (lt_mem_nhds hupos)
          rw [Metric.eventually_nhds_iff] at hopen
          obtain ⟨r₀, hr₀, hball⟩ := hopen
          refine ⟨r₀ / 2, half_pos hr₀, fun r hr => ?_⟩
          have : dist r t₀ < r₀ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]
          exact (hball this).le
      obtain ⟨ε₁, hε₁, hstep₁⟩ := hstep u₁ hcont₁ _
        ((hx.hasDerivWithinAt_S₁ t₀ ht₀_ge).add hexp_deriv) hval.1 (fun hu1 => by
          have hS1_eq : S₁ t₀ = -E := by dsimp [u₁, E] at hu1; linarith
          have hZ_ge : -E ≤ Z t₀ := by dsimp [u₃, E] at hval; linarith [hval.2.2.1]
          have hS0_le : S₀ t₀ ≤ K := (le_abs_self _).trans (hbS₀ t₀ ht₀_in)
          have hS0_nn : 0 ≤ S₀ t₀ := hS₀_nn t₀ ht₀_ge
          have hIu_le : |I (t₀ - p.u)| ≤ K := hbI (t₀ - p.u) htu_in
          have h1 : -(p.γ₁ * K * E) ≤ p.γ₁ * S₀ t₀ * Z t₀ := by
            have h1a : -(K * E) ≤ S₀ t₀ * Z t₀ := by
              have h1a1 : S₀ t₀ * (-E) ≤ S₀ t₀ * Z t₀ := mul_le_mul_of_nonneg_left hZ_ge hS0_nn
              have h1a2 : S₀ t₀ * E ≤ K * E := mul_le_mul_of_nonneg_right hS0_le hE_pos.le
              linarith
            have h1b := mul_le_mul_of_nonneg_left h1a hp.γ₁_pos.le
            linarith
          have h2 : -(p.β₁ * K * E) ≤ -p.β₁ * S₁ t₀ * I (t₀ - p.u) := by
            rw [hS1_eq]
            have h2a : -(K * E) ≤ E * I (t₀ - p.u) := by
              have : -K ≤ I (t₀ - p.u) := by linarith [neg_abs_le (I (t₀ - p.u))]
              have := mul_le_mul_of_nonneg_left this hE_pos.le
              linarith
            have h2b := mul_le_mul_of_nonneg_left h2a hp.β₁_pos.le
            linarith
          rw [hS1_eq] at h2 ⊢
          linarith)
      obtain ⟨ε₂, hε₂, hstep₂⟩ := hstep u₂ hcont₂ _
        ((hx.hasDerivWithinAt_S₂ t₀ ht₀_ge).add hexp_deriv) hval.2.1 (fun hu2 => by
          have hS2_eq : S₂ t₀ = -E := by dsimp [u₂, E] at hu2; linarith
          have hZ_ge : -E ≤ Z t₀ := by dsimp [u₃, E] at hval; linarith [hval.2.2.1]
          have hS0_le : S₀ t₀ ≤ K := (le_abs_self _).trans (hbS₀ t₀ ht₀_in)
          have hS0_nn : 0 ≤ S₀ t₀ := hS₀_nn t₀ ht₀_ge
          have hIu_le : |I (t₀ - p.u)| ≤ K := hbI (t₀ - p.u) htu_in
          have h1 : -(p.γ₂ * K * E) ≤ p.γ₂ * S₀ t₀ * Z t₀ := by
            have h1a : -(K * E) ≤ S₀ t₀ * Z t₀ := by
              have h1a1 : S₀ t₀ * (-E) ≤ S₀ t₀ * Z t₀ := mul_le_mul_of_nonneg_left hZ_ge hS0_nn
              have h1a2 : S₀ t₀ * E ≤ K * E := mul_le_mul_of_nonneg_right hS0_le hE_pos.le
              linarith
            have h1b := mul_le_mul_of_nonneg_left h1a hp.γ₂_pos.le
            linarith
          have h2 : -(p.β₂ * K * E) ≤ -p.β₂ * S₂ t₀ * I (t₀ - p.u) := by
            rw [hS2_eq]
            have h2a : -(K * E) ≤ E * I (t₀ - p.u) := by
              have : -K ≤ I (t₀ - p.u) := by linarith [neg_abs_le (I (t₀ - p.u))]
              have := mul_le_mul_of_nonneg_left this hE_pos.le
              linarith
            have h2b := mul_le_mul_of_nonneg_left h2a hp.β₂_pos.le
            linarith
          rw [hS2_eq] at h2 ⊢
          linarith)
      obtain ⟨ε₃, hε₃, hstep₃⟩ := hstep u₃ hcont₃ _
        ((hx.hasDerivWithinAt_Z t₀ ht₀_ge).add hexp_deriv) hval.2.2.1 (fun hu3 => by
          have hZ_eq : Z t₀ = -E := by dsimp [u₃, E] at hu3; linarith
          have hI_ge : -E ≤ I t₀ := by dsimp [u₄, E] at hval; linarith [hval.2.2.2]
          rw [hZ_eq]
          have : -(p.q * E) ≤ p.q * I t₀ := by
            have := mul_le_mul_of_nonneg_left hI_ge hp.q_pos.le
            linarith
          linarith)
      obtain ⟨ε₄, hε₄, hstep₄⟩ := hstep u₄ hcont₄ _
        ((hx.hasDerivWithinAt_I t₀ ht₀_ge).add hexp_deriv) hval.2.2.2 (fun hu4 => by
          have hI_eq : I t₀ = -E := by dsimp [u₄, E] at hu4; linarith
          have hS0_le : S₀ t₀ ≤ K := (le_abs_self _).trans (hbS₀ t₀ ht₀_in)
          have hS0_nn : 0 ≤ S₀ t₀ := hS₀_nn t₀ ht₀_ge
          have hS1_ge : -E ≤ S₁ t₀ := by dsimp [u₁, E] at hval; linarith [hval.1]
          have hS2_ge : -E ≤ S₂ t₀ := by dsimp [u₂, E] at hval; linarith [hval.2.1]
          have hS1_le : S₁ t₀ ≤ K := (le_abs_self _).trans (hbS₁ t₀ ht₀_in)
          have hS2_le : S₂ t₀ ≤ K := (le_abs_self _).trans (hbS₂ t₀ ht₀_in)
          have hIu_le : I (t₀ - p.u) ≤ K := (le_abs_self _).trans (hbI (t₀ - p.u) htu_in)
          have h0_term : -(p.β₀ * K * E) ≤ p.β₀ * S₀ t₀ * I (t₀ - p.u) := by
            have h0a := neg_mul_le_mul_of_ge_neg hE_pos.le (by linarith) (by linarith) hS0_le
              hI_delay hIu_le
            have h0b := mul_le_mul_of_nonneg_left h0a hp.β₀_pos.le
            linarith
          have h1_term : -(p.β₁ * K * E) ≤ p.β₁ * S₁ t₀ * I (t₀ - p.u) := by
            have h1a := neg_mul_le_mul_of_ge_neg hE_pos.le (by linarith) hS1_ge hS1_le
              hI_delay hIu_le
            have h1b := mul_le_mul_of_nonneg_left h1a hp.β₁_pos.le
            linarith
          have h2_term : -(p.β₂ * K * E) ≤ p.β₂ * S₂ t₀ * I (t₀ - p.u) := by
            have h2a := neg_mul_le_mul_of_ge_neg hE_pos.le (by linarith) hS2_ge hS2_le
              hI_delay hIu_le
            have h2b := mul_le_mul_of_nonneg_left h2a hp.β₂_pos.le
            linarith
          rw [hI_eq]
          linarith)
      let ε := min (min ε₁ ε₂) (min ε₃ ε₄)
      have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
      let s := min T (t₀ + ε)
      have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
      have hsS : s ∈ S := by
        refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
        by_cases hrt : r ≤ t₀
        · exact hnn_t₀ r ⟨hr.1, hrt⟩
        · have hr_le : r ≤ t₀ + ε := hr.2.trans (min_le_right _ _)
          have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
          have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
          have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
          have hε4 : ε ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨hstep₁ r ⟨by linarith, by linarith⟩, hstep₂ r ⟨by linarith, by linarith⟩,
                 hstep₃ r ⟨by linarith, by linarith⟩, hstep₄ r ⟨by linarith, by linarith⟩⟩
      linarith [le_csSup hS_bdd hsS]
    rw [ht₀_eq_T] at hnn_t₀
    exact hnn_t₀ T ⟨hT, le_rfl⟩
  have hlim (v : ℝ) (hv : ∀ δ > 0, 0 ≤ v + δ * Real.exp (C * T)) : 0 ≤ v := by
    by_contra hneg; push Not at hneg
    have h1 := hv ((-v) / (2 * Real.exp (C * T))) (div_pos (by linarith) (by positivity))
    have hexp : Real.exp (C * T) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : (-v) / (2 * Real.exp (C * T)) * Real.exp (C * T) = -v / 2 := by
      field_simp
    linarith
  exact ⟨hlim (S₁ T) (fun δ hδ => (hshift δ hδ).1),
         hlim (S₂ T) (fun δ hδ => (hshift δ hδ).2.1),
         hlim (Z T) (fun δ hδ => (hshift δ hδ).2.2.1),
         hlim (I T) (fun δ hδ => (hshift δ hδ).2.2.2)⟩

/-! ### Part 2: Permanence of the infection (`permanence`) -/

/-- Delayed lower barrier: if `I'(t) ≥ (a + c) I(t - u) - a I(t)` on `[t₁, t₂]` with `c > 0`,
and `I ≥ m₀ > 0` on `[t₁ - u, t₁]`, then `I ≥ m₀` on `[t₁, t₂]`. -/
private lemma delay_lower_barrier {I I' : ℝ → ℝ} {u a c m₀ t₁ t₂ : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hc : 0 < c) (hm₀ : 0 < m₀) (ht : t₁ ≤ t₂)
    (hI_cont : Continuous I)
    (hI_deriv : ∀ t ∈ Ico t₁ t₂, HasDerivWithinAt I (I' t) (Ici t) t)
    (hI_ge : ∀ t ∈ Ico t₁ t₂, (a + c) * I (t - u) - a * I t ≤ I' t)
    (hinit : ∀ s ∈ Icc (t₁ - u) t₁, m₀ ≤ I s) :
    ∀ t ∈ Icc t₁ t₂, m₀ ≤ I t := by
  let S := {s ∈ Icc t₁ t₂ | ∀ r ∈ Icc t₁ s, m₀ ≤ I r}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht⟩, fun r hr => by
    have : r = t₁ := le_antisymm hr.2 hr.1; rw [this]; exact hinit t₁ ⟨by linarith, le_rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨t₂, fun s hs => hs.1.2⟩
  let t₀ := sSup S
  have ht₀_ge : t₁ ≤ t₀ := le_csSup hS_bdd hS_ne.some_mem |>.trans' hS_ne.some_mem.1.1
  have ht₀_le : t₀ ≤ t₂ := csSup_le hS_ne (fun s hs => hs.1.2)
  have hnn : ∀ r ∈ Icc t₁ t₀, m₀ ≤ I r := by
    intro r hr
    by_cases hrt : r < t₀
    · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne hrt
      exact hsS.2 r ⟨hr.1, hrs.le⟩
    · have hreq : r = t₀ := le_antisymm hr.2 (not_lt.mp hrt)
      rw [hreq]
      by_contra hlt; push Not at hlt
      have hopen := hI_cont.continuousAt.eventually (gt_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen
      have ht₀_gt : t₁ < t₀ := by
        rcases eq_or_lt_of_le ht₀_ge with heq | hlt'
        · rw [← heq] at hlt; linarith [hinit t₁ ⟨by linarith, le_rfl⟩]
        · exact hlt'
      obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup hS_ne
        (max_lt ht₀_gt (by linarith : t₀ - δ / 2 < t₀))
      have hs_ball : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hS_bdd hsS])]
        linarith [lt_of_le_of_lt (le_max_right _ _) hrs]
      linarith [hball hs_ball, hsS.2 s ⟨hsS.1.1, le_rfl⟩]
  have ht₀_eq : t₀ = t₂ := by
    by_contra hne
    have ht₀_lt : t₀ < t₂ := lt_of_le_of_ne ht₀_le hne
    have hIt₀_ge : m₀ ≤ I t₀ := hnn t₀ ⟨ht₀_ge, le_rfl⟩
    rcases eq_or_lt_of_le hIt₀_ge with heq | hgt
    · have hIu : m₀ ≤ I (t₀ - u) := by
        by_cases hle : t₀ - u ≤ t₁
        · exact hinit (t₀ - u) ⟨by linarith, hle⟩
        · exact hnn (t₀ - u) ⟨by linarith, by linarith⟩
      have hd : HasDerivWithinAt (fun t => I t - m₀) (I' t₀) (Ici t₀) t₀ :=
        (hI_deriv t₀ ⟨ht₀_ge, ht₀_lt⟩).sub_const m₀
      have hd_pos : 0 < I' t₀ := by
        have h1 := hI_ge t₀ ⟨ht₀_ge, ht₀_lt⟩
        rw [← heq] at h1
        nlinarith
      obtain ⟨δ, hδ, hδ_nn⟩ :=
        eventually_nonneg_of_hasDerivWithinAt_pos hd (by linarith) hd_pos
      let s := min t₂ (t₀ + δ)
      have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
      have hsS : s ∈ S := by
        refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
        by_cases hrt : r ≤ t₀
        · exact hnn r ⟨hr.1, hrt⟩
        · have := hδ_nn r ⟨by linarith, hr.2.trans (min_le_right _ _)⟩; linarith
      linarith [le_csSup hS_bdd hsS]
    · have hopen := hI_cont.continuousAt.eventually (lt_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen
      let s := min t₂ (t₀ + δ / 2)
      have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
      have hsS : s ∈ S := by
        refine ⟨⟨ht₀_ge.trans hs_gt.le, min_le_left _ _⟩, fun r hr => ?_⟩
        by_cases hrt : r ≤ t₀
        · exact hnn r ⟨hr.1, hrt⟩
        · have : dist r t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith [hr.2.trans (min_le_right _ _)]
          exact (hball this).le
      linarith [le_csSup hS_bdd hsS]
  rw [ht₀_eq] at hnn
  exact hnn

/-- If `I` is bounded above on `[t₁, ∞)`, `I ≥ m₀ > 0` on `[t₁ - u, t₁]`, and
`I'(t) ≥ (a + c) I(t - u) - a I(t)` for all `t ≥ t₁` with `a ≥ 0, c > 0`, contradiction! -/
private lemma not_bddAbove_of_delay_ge {I I' : ℝ → ℝ} {u a c m₀ M t₁ : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hc : 0 < c) (hm₀ : 0 < m₀)
    (hI_cont : Continuous I)
    (hI_deriv : ∀ t, t₁ ≤ t → HasDerivWithinAt I (I' t) (Ici t) t)
    (hI_ge : ∀ t, t₁ ≤ t → (a + c) * I (t - u) - a * I t ≤ I' t)
    (hinit : ∀ s ∈ Icc (t₁ - u) t₁, m₀ ≤ I s)
    (hbdd : ∀ t, t₁ - u ≤ t → I t ≤ M) : False := by
  have hge_all : ∀ t, t₁ ≤ t → m₀ ≤ I t := fun t ht =>
    delay_lower_barrier hu ha hc hm₀ ht hI_cont
      (fun s hs => hI_deriv s hs.1) (fun s hs => hI_ge s hs.1) hinit t ⟨ht, le_rfl⟩
  -- Lyapunov functional V(t) = I(t) + (a + c) * ∫ s in (t - u)..t, I s.
  let V : ℝ → ℝ := fun t => I t + (a + c) * ∫ s in (t - u)..t, I s
  have hV_cont : Continuous V := by
    have h1 : Continuous (fun t => ∫ s in (t - u)..t, I s) := by
      have hF : Continuous (fun t => ∫ s in (0 : ℝ)..t, I s) :=
        intervalIntegral.continuous_primitive (fun a b => hI_cont.intervalIntegrable a b) 0
      have heq : (fun t => ∫ s in (t - u)..t, I s) =
          fun t => (∫ s in (0 : ℝ)..t, I s) - (∫ s in (0 : ℝ)..(t - u), I s) := by
        ext t
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hI_cont.intervalIntegrable (μ := volume) 0 (t - u))
          (hI_cont.intervalIntegrable (μ := volume) (t - u) t)
        linarith
      rw [heq]
      exact hF.sub (hF.comp (continuous_id.sub continuous_const))
    exact hI_cont.add (continuous_const.mul h1)
  have hV_deriv : ∀ t, t₁ ≤ t →
      HasDerivWithinAt V (I' t + (a + c) * (I t - I (t - u))) (Ici t) t := by
    intro t ht
    have hF1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, I s) (I t) t :=
      intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 t)
        (hI_cont.stronglyMeasurableAtFilter _ _) hI_cont.continuousAt
    have hF2 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x - u), I s) (I (t - u)) t := by
      have h1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, I s) (I (t - u)) (t - u) :=
        intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 (t - u))
          (hI_cont.stronglyMeasurableAtFilter _ _) hI_cont.continuousAt
      have h2 := h1.comp t ((hasDerivAt_id t).sub_const u)
      simpa [Function.comp_def, mul_one] using h2
    have hsub : HasDerivAt (fun x => ∫ s in (x - u)..x, I s) (I t - I (t - u)) t := by
      have heq : (fun x => ∫ s in (x - u)..x, I s) =
          fun x => (∫ s in (0 : ℝ)..x, I s) - (∫ s in (0 : ℝ)..(x - u), I s) := by
        ext x
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hI_cont.intervalIntegrable (μ := volume) 0 (x - u))
          (hI_cont.intervalIntegrable (μ := volume) (x - u) x)
        linarith
      rw [heq]
      exact hF1.sub hF2
    exact (hI_deriv t ht).add ((hsub.const_mul (a + c)).hasDerivWithinAt)
  -- For all t ≥ t₁, V'(t) ≥ c * m₀, so V(t) ≥ V(t₁) + c * m₀ * (t - t₁).
  have hV_lin : ∀ t, t₁ ≤ t → V t₁ + c * m₀ * (t - t₁) ≤ V t := by
    intro t ht
    have hmono := le_of_hasDerivWithinAt_nonneg_Icc (f := fun s => V s - c * m₀ * (s - t₁))
      (f' := fun s => I' s + (a + c) * (I s - I (s - u)) - c * m₀) ht
      (hV_cont.continuousOn.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun s hs => by
        have h1 := hV_deriv s hs.1
        have h2 : HasDerivWithinAt (fun x => c * m₀ * (x - t₁)) (c * m₀ * 1) (Ici s) s :=
          ((hasDerivWithinAt_id s (Ici s)).sub_const t₁).const_mul (c * m₀)
        convert h1.sub h2 using 1
        ring)
      (fun s hs => by
        have h1 := hI_ge s hs.1
        have h2 := hge_all s hs.1
        nlinarith)
    simp only [sub_self, mul_zero, sub_zero] at hmono
    linarith
  -- Upper bound on V(t): V(t) ≤ M + (a + c) * u * M.
  have hV_up : ∀ t, t₁ ≤ t → V t ≤ M + (a + c) * u * M := by
    intro t ht
    have h1 : I t ≤ M := hbdd t (by linarith)
    have h2 : ∫ s in (t - u)..t, I s ≤ u * M := by
      have hle : ∫ s in (t - u)..t, I s ≤ ∫ _s in (t - u)..t, M :=
        intervalIntegral.integral_mono_on (by linarith) (hI_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun s hs => hbdd s (by linarith [hs.1]))
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    dsimp [V]
    nlinarith
  let t₂ := t₁ + (max (M + (a + c) * u * M - V t₁) 0 + 1) / (c * m₀)
  have ht₂_ge : t₁ ≤ t₂ := by
    have : 0 < (max (M + (a + c) * u * M - V t₁) 0 + 1) / (c * m₀) := by positivity
    linarith
  have hlow := hV_lin t₂ ht₂_ge
  have hup := hV_up t₂ ht₂_ge
  have hmul : c * m₀ * (t₂ - t₁) = max (M + (a + c) * u * M - V t₁) 0 + 1 := by
    dsimp [t₂]; field_simp [(mul_pos hc hm₀).ne']; ring
  linarith [le_max_left (M + (a + c) * u * M - V t₁) 0]

/-- Helper: strict positivity of `I` on `[-u, ∞)` for a solution with positive initial history. -/
private lemma I_pos_of_inPhaseSet {p : Params} (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hIpos : ∀ θ ∈ Icc (-p.u) 0, 0 < I θ) :
    ∀ t, -p.u ≤ t → 0 < I t := by
  intro t ht
  by_cases hle0 : t ≤ 0
  · exact hIpos t ⟨ht, hle0⟩
  · have ht_nn : 0 ≤ t := by linarith
    have hge := ge_mul_exp_of_hasDerivWithinAt_ge_Icc (c := p.μ + p.d) ht_nn
      hx.continuous_I.continuousOn (fun s hs => hx.hasDerivWithinAt_I s hs.1)
      (fun s hs => by
        have hs_nn := hnn s hs.1
        have hIu_nn : 0 ≤ I (s - p.u) := by
          by_cases hsu : s - p.u ≤ 0
          · exact (hIpos (s - p.u) ⟨by linarith [hs.1], hsu⟩).le
          · exact (hnn (s - p.u) (by linarith)).2.2.2.2
        have h012 : 0 ≤ p.β₀ * S₀ s * I (s - p.u) + p.β₁ * S₁ s * I (s - p.u) +
            p.β₂ * S₂ s * I (s - p.u) :=
          add_nonneg
            (add_nonneg
              (mul_nonneg (mul_nonneg hp.β₀_pos.le hs_nn.1) hIu_nn)
              (mul_nonneg (mul_nonneg hp.β₁_pos.le hs_nn.2.1) hIu_nn))
            (mul_nonneg (mul_nonneg hp.β₂_pos.le hs_nn.2.2.1) hIu_nn)
        linarith)
    have hI0_pos : 0 < I 0 := hIpos 0 ⟨by linarith [hp.u_nonneg], le_rfl⟩
    exact lt_of_lt_of_le (mul_pos hI0_pos (Real.exp_pos _)) hge

/-- Part (2) of permanence: `limsup I ≥ Mstar`. -/
private lemma permanence_limsup_ge {p : Params} (hp : p.Admissible) (_h : p.D₀ < p.β₀)
    {S₀ S₁ S₂ Z I : ℝ → ℝ} (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hI_all_pos : ∀ t, -p.u ≤ t → 0 < I t) :
    let Mstar : ℝ := p.μ * (p.β₀ - p.D₀) / (p.D₀ * p.b₀)
    ∀ δ > 0, ∃ᶠ t in atTop, Mstar - δ ≤ I t := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos; have hβ₀ := hp.β₀_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos]
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  have hb₀_pos : 0 < p.b₀ := p.b₀_pos hp
  intro Mstar δ hδ
  have hMstar_id : p.β₀ * p.B / (p.μ + p.b₀ * Mstar) = p.μ + p.d := by
    have h1 : p.μ + p.b₀ * Mstar = p.μ * p.β₀ / p.D₀ := by
      dsimp [Mstar]
      field_simp [hD₀_pos.ne', hb₀_pos.ne']
      ring
    rw [h1]
    unfold Params.D₀
    field_simp [hB.ne', hμ.ne', hβ₀.ne', (by linarith : p.μ + p.d ≠ 0)]
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hnot
  have hT₀_lt : ∀ t, max T₀ 0 ≤ t → I t < Mstar - δ := fun t ht =>
    not_le.mp (hT₀ t ((le_max_left _ _).trans ht))
  by_cases hMδ : Mstar - δ ≤ 0
  · linarith [hI_all_pos (max T₀ 0) (by linarith [le_max_right T₀ 0, hp.u_nonneg]),
      hT₀_lt (max T₀ 0) le_rfl]
  push Not at hMδ
  let I₂ := Mstar - δ
  have hI₂_lt : I₂ < Mstar := by dsimp [I₂]; linarith
  let ε₂ : ℝ := (p.b₀ * (Mstar - I₂)) / (2 * p.γ)
  have hε₂_pos : 0 < ε₂ := div_pos (mul_pos hb₀_pos (by linarith)) (by positivity)
  have hdenom_ε₂ : p.μ + p.b₀ * I₂ + p.γ * ε₂ < p.μ + p.b₀ * Mstar := by
    have h1 : p.γ * ε₂ = p.b₀ * (Mstar - I₂) / 2 := by dsimp [ε₂]; field_simp [hγ_pos.ne']
    nlinarith [hb₀_pos, hI₂_lt]
  have hstrict_ε₂ : p.μ + p.d < p.β₀ * p.B / (p.μ + p.b₀ * I₂ + p.γ * ε₂) := by
    rw [← hMstar_id]
    exact div_lt_div_of_pos_left (mul_pos hβ₀ hB) (by positivity) hdenom_ε₂
  have hZ_ev : ∀ᶠ t in atTop, Z t ≤ p.q * I₂ / p.η + ε₂ :=
    MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_le_of_hasDerivWithinAt_le
      (t₀ := max T₀ 0) (g := fun t => p.q * I t) (G := p.q * I₂) (k := p.η) hη
      hx.continuous_Z.continuousOn
      (fun t ht => hx.hasDerivWithinAt_Z t ((le_max_right _ _).trans ht))
      (fun ε hε => eventually_atTop.mpr ⟨max T₀ 0, fun t ht => by
        have := hT₀_lt t ht; nlinarith⟩)
      (fun t _ => le_rfl) hε₂_pos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hZ_ev
  let T₂ := max T₁ (max T₀ 0 + p.u)
  have hT₂_nn : 0 ≤ T₂ := by
    linarith [le_max_right T₁ (max T₀ 0 + p.u), le_max_right T₀ 0, hp.u_nonneg]
  let k₂ : ℝ := p.μ + p.b₀ * I₂ + p.γ * ε₂
  have hk₂_pos : 0 < k₂ := by positivity
  let c₂ : ℝ := (p.β₀ * p.B / k₂ - (p.μ + p.d)) / 2
  have hc₂_pos : 0 < c₂ := by dsimp [c₂, k₂]; linarith
  have hS₀_ev : ∀ᶠ t in atTop, p.B / k₂ - c₂ / p.β₀ ≤ S₀ t :=
    MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_ge_of_hasDerivWithinAt_ge
      (t₀ := T₂) (g := fun _ => p.B) (G := p.B) (k := k₂) hk₂_pos hx.continuous_S₀.continuousOn
      (fun t ht => hx.hasDerivWithinAt_S₀ t (hT₂_nn.trans ht))
      (fun ε hε => eventually_atTop.mpr ⟨T₂, fun _ _ => by linarith⟩)
      (fun t ht => by
        have hS0_nn := (hnn t (hT₂_nn.trans ht)).1
        have hZt := hT₁ t ((le_max_left _ _).trans ht)
        have hIt := hT₀_lt (t - p.u) (by linarith [le_max_right T₁ (max T₀ 0 + p.u)])
        have hb₀_def : p.b₀ = p.β₀ + p.q / p.η * p.γ := rfl
        have hcoeff : p.γ * Z t + p.β₀ * I (t - p.u) + p.μ ≤ k₂ := by
          dsimp [k₂]; rw [hb₀_def]
          have h1 : p.γ * Z t ≤ p.γ * (p.q * I₂ / p.η + ε₂) :=
            mul_le_mul_of_nonneg_left hZt hγ_pos.le
          have h2 : p.β₀ * I (t - p.u) ≤ p.β₀ * I₂ := mul_le_mul_of_nonneg_left hIt.le hβ₀.le
          have h3 : p.γ * (p.q * I₂ / p.η) = p.q / p.η * p.γ * I₂ := by ring
          linarith
        have : (p.γ * Z t + p.β₀ * I (t - p.u) + p.μ) * S₀ t ≤ k₂ * S₀ t :=
          mul_le_mul_of_nonneg_right hcoeff hS0_nn
        linarith)
      (div_pos hc₂_pos hβ₀)
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp hS₀_ev
  let T₄ := max T₃ (max T₀ 0 + p.u)
  have hT₄_nn : 0 ≤ T₄ := by
    linarith [le_max_right T₃ (max T₀ 0 + p.u), le_max_right T₀ 0, hp.u_nonneg]
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := isCompact_Icc.exists_isMinOn
    (⟨T₄, by linarith [hp.u_nonneg], le_rfl⟩ : (Icc (T₄ - p.u) T₄).Nonempty)
    hx.continuous_I.continuousOn
  have hm₀_pos : 0 < I t_min := hI_all_pos t_min (by linarith [ht_min_mem.1])
  exact not_bddAbove_of_delay_ge (a := p.μ + p.d) (c := c₂) (m₀ := I t_min) (M := I₂) (t₁ := T₄)
    hp.u_nonneg (by linarith) hc₂_pos hm₀_pos hx.continuous_I
    (fun t ht => hx.hasDerivWithinAt_I t (hT₄_nn.trans ht))
    (fun t ht => by
      have hS0_ge := hT₃ t ((le_max_left _ _).trans ht)
      have hβS0 : p.μ + p.d + c₂ ≤ p.β₀ * S₀ t := by
        have h1 := mul_le_mul_of_nonneg_left hS0_ge hβ₀.le
        rw [mul_sub, mul_div_cancel₀ c₂ hβ₀.ne', ← mul_div_assoc] at h1
        dsimp [c₂] at h1 ⊢; linarith
      have hIu_nn : 0 ≤ I (t - p.u) := (hI_all_pos (t - p.u) (by linarith)).le
      have hs_nn := hnn t (hT₄_nn.trans ht)
      have h12 : 0 ≤ p.β₁ * S₁ t * I (t - p.u) + p.β₂ * S₂ t * I (t - p.u) :=
        add_nonneg
          (mul_nonneg (mul_nonneg hp.β₁_pos.le hs_nn.2.1) hIu_nn)
          (mul_nonneg (mul_nonneg hp.β₂_pos.le hs_nn.2.2.1) hIu_nn)
      have h0_term : (p.μ + p.d + c₂) * I (t - p.u) ≤ p.β₀ * S₀ t * I (t - p.u) :=
        mul_le_mul_of_nonneg_right hβS0 hIu_nn
      linarith)
    (fun s hs => ht_min_le hs)
    (fun t ht => (hT₀_lt t (by linarith [le_max_right T₃ (max T₀ 0 + p.u)])).le)

/-- Excursion lower bound for `permanence`: if `I(ta) = I₁` and `I ≤ I₁` on `[ta, t]`,
then `m ≤ I(t)`. -/
private lemma permanence_excursion {p : Params} (hp : p.Admissible)
    {S₀ S₁ S₂ Z I : ℝ → ℝ} (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hphase : ∀ t, 0 ≤ t → p.InPhaseSet (S₀ t) (S₁ t) (S₂ t) (Z t) (fun θ => I (t + θ)))
    (hI_all_pos : ∀ t, -p.u ≤ t → 0 < I t)
    {I₁ ε₁ c TZ TS : ℝ} (hI₁_pos : 0 < I₁) (hε₁_pos : 0 < ε₁) (hc_pos : 0 < c)
    (hTZ_nn : 0 ≤ TZ) (hTS_nn : 0 ≤ TS)
    (hc_def : c = (p.β₀ * p.B / (p.μ + p.b₀ * I₁ + p.γ * ε₁) - (p.μ + p.d)) / 2)
    (hTZ_bound : p.q * p.B / (p.μ * p.η) * Real.exp (-(p.η * TZ)) ≤ ε₁)
    (hTS_bound : p.β₀ * p.B / (p.μ + p.b₀ * I₁ + p.γ * ε₁) *
      Real.exp (-((p.μ + p.b₀ * I₁ + p.γ * ε₁) * TS)) ≤ c)
    {ta t : ℝ} (hta_nn : 0 ≤ ta) (hta_lt : ta < t) (hIta_eq : I ta = I₁)
    (hI_le_on : ∀ s ∈ Icc ta t, I s ≤ I₁) :
    I₁ * Real.exp (-((p.μ + p.d) * (TZ + p.u + TS + p.u))) ≤ I t := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos; have hβ₀ := hp.β₀_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos]
  have hb₀_pos : 0 < p.b₀ := p.b₀_pos hp
  let k_S : ℝ := p.μ + p.b₀ * I₁ + p.γ * ε₁
  have hkS_pos : 0 < k_S := by positivity
  let A_S : ℝ := p.β₀ * p.B / k_S
  let L : ℝ := TZ + p.u + TS
  have hL_nn : 0 ≤ L := by linarith [hp.u_nonneg]
  let m : ℝ := I₁ * Real.exp (-((p.μ + p.d) * (L + p.u)))
  have hm_pos : 0 < m := mul_pos hI₁_pos (Real.exp_pos _)
  have hdecay : ∀ s ∈ Icc ta (min t (ta + L + p.u)), m ≤ I s := by
    intro s hs
    have hge := ge_mul_exp_of_hasDerivWithinAt_ge_Icc (c := p.μ + p.d) hs.1
      hx.continuous_I.continuousOn (fun r hr => hx.hasDerivWithinAt_I r (hta_nn.trans hr.1))
      (fun r hr => by
        have hr_nn := hnn r (hta_nn.trans hr.1)
        have hIu_nn : 0 ≤ I (r - p.u) := (hI_all_pos (r - p.u) (by linarith [hr.1])).le
        have : 0 ≤ p.β₀ * S₀ r * I (r - p.u) + p.β₁ * S₁ r * I (r - p.u) +
            p.β₂ * S₂ r * I (r - p.u) :=
          add_nonneg
            (add_nonneg
              (mul_nonneg (mul_nonneg hβ₀.le hr_nn.1) hIu_nn)
              (mul_nonneg (mul_nonneg hp.β₁_pos.le hr_nn.2.1) hIu_nn))
            (mul_nonneg (mul_nonneg hp.β₂_pos.le hr_nn.2.2.1) hIu_nn)
        linarith)
    rw [hIta_eq] at hge
    have hexp_le : Real.exp (-((p.μ + p.d) * (L + p.u))) ≤
        Real.exp (-((p.μ + p.d) * (s - ta))) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2.trans (min_le_right _ _)])
    exact (mul_le_mul_of_nonneg_left hexp_le hI₁_pos.le).trans hge
  by_cases hshort : t ≤ ta + L + p.u
  · exact hdecay t ⟨hta_lt.le, le_min le_rfl hshort⟩
  push Not at hshort
  have hZ_on : ∀ s ∈ Icc (ta + TZ) t, Z s ≤ p.q * I₁ / p.η + ε₁ := by
    intro s hs
    have hle := le_of_hasDerivWithinAt_le_Icc (a := ta) (b := s) (K := p.q * I₁) (k := p.η)
      (by linarith [hs.1]) hη hx.continuous_Z.continuousOn
      (fun r hr => hx.hasDerivWithinAt_Z r (hta_nn.trans hr.1))
      (fun r hr => by
        have hIr := hI_le_on r ⟨hr.1, hr.2.le.trans hs.2⟩
        nlinarith)
    have hZta_le : Z ta ≤ p.q * p.B / (p.μ * p.η) := (hphase ta hta_nn).2.2.2.2.2.2
    have hexp_le : Real.exp (-(p.η * (s - ta))) ≤ Real.exp (-(p.η * TZ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have hterm : (Z ta - p.q * I₁ / p.η) * Real.exp (-(p.η * (s - ta))) ≤ ε₁ := by
      calc (Z ta - p.q * I₁ / p.η) * Real.exp (-(p.η * (s - ta)))
          ≤ (p.q * p.B / (p.μ * p.η)) * Real.exp (-(p.η * (s - ta))) := by
            have : Z ta - p.q * I₁ / p.η ≤ p.q * p.B / (p.μ * p.η) := by
              have : 0 ≤ p.q * I₁ / p.η := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ (p.q * p.B / (p.μ * p.η)) * Real.exp (-(p.η * TZ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ ε₁ := hTZ_bound
    linarith
  have hS₀_on : ∀ s ∈ Icc (ta + L) t, p.μ + p.d + c ≤ p.β₀ * S₀ s := by
    intro s hs
    have hle := le_of_hasDerivWithinAt_le_Icc (f := fun r => -S₀ r)
      (f' := fun r => -(p.B - p.γ * S₀ r * Z r - p.β₀ * S₀ r * I (r - p.u) - p.μ * S₀ r))
      (a := ta + TZ + p.u) (b := s) (K := -p.B) (k := k_S)
      (by dsimp [L] at hs; linarith [hs.1]) hkS_pos hx.continuous_S₀.neg.continuousOn
      (fun r hr => (hx.hasDerivWithinAt_S₀ r (by linarith [hr.1, hp.u_nonneg])).neg)
      (fun r hr => by
        have hr_nn : 0 ≤ r := by linarith [hr.1, hp.u_nonneg]
        have hS0_nn := (hnn r hr_nn).1
        have hZr := hZ_on r ⟨by linarith [hr.1, hp.u_nonneg], hr.2.le.trans hs.2⟩
        have hIru := hI_le_on (r - p.u)
          ⟨by linarith [hr.1], by linarith [hr.2.le.trans hs.2, hp.u_nonneg]⟩
        have hb₀_def : p.b₀ = p.β₀ + p.q / p.η * p.γ := rfl
        have hcoeff : p.γ * Z r + p.β₀ * I (r - p.u) + p.μ ≤ k_S := by
          dsimp [k_S]; rw [hb₀_def]
          have h1 : p.γ * Z r ≤ p.γ * (p.q * I₁ / p.η + ε₁) :=
            mul_le_mul_of_nonneg_left hZr hγ_pos.le
          have h2 : p.β₀ * I (r - p.u) ≤ p.β₀ * I₁ := mul_le_mul_of_nonneg_left hIru hβ₀.le
          have h3 : p.γ * (p.q * I₁ / p.η) = p.q / p.η * p.γ * I₁ := by ring
          linarith
        have : (p.γ * Z r + p.β₀ * I (r - p.u) + p.μ) * S₀ r ≤ k_S * S₀ r :=
          mul_le_mul_of_nonneg_right hcoeff hS0_nn
        linarith)
    have hS0_start : 0 ≤ S₀ (ta + TZ + p.u) := (hnn _ (by linarith [hp.u_nonneg])).1
    have h1 : p.B / k_S - (p.B / k_S) * Real.exp (-(k_S * (s - (ta + TZ + p.u)))) ≤ S₀ s := by
      have h2 : -S₀ (ta + TZ + p.u) - -p.B / k_S ≤ p.B / k_S := by
        rw [neg_div]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(k_S * (s - (ta + TZ + p.u))))).le
      simp only [neg_div] at hle h3
      linarith
    have hexp_le : Real.exp (-(k_S * (s - (ta + TZ + p.u)))) ≤ Real.exp (-(k_S * TS)) :=
      Real.exp_le_exp.mpr (by dsimp [L] at hs; nlinarith [hs.1])
    have h2 : A_S - A_S * Real.exp (-(k_S * TS)) ≤ p.β₀ * S₀ s := by
      have h3 := mul_le_mul_of_nonneg_left h1 hβ₀.le
      have hAS_eq : p.β₀ * (p.B / k_S) = A_S := by dsimp [A_S, k_S]; ring
      rw [mul_sub, ← mul_assoc, hAS_eq] at h3
      have h4 : A_S * Real.exp (-(k_S * (s - (ta + TZ + p.u)))) ≤ A_S * Real.exp (-(k_S * TS)) :=
        mul_le_mul_of_nonneg_left hexp_le (by dsimp [A_S]; positivity)
      linarith
    have hAS_c : c = (A_S - (p.μ + p.d)) / 2 := hc_def
    have hTS' : A_S * Real.exp (-(k_S * TS)) ≤ c := hTS_bound
    linarith
  exact delay_lower_barrier (a := p.μ + p.d) (c := c) (m₀ := m) (t₁ := ta + L + p.u) (t₂ := t)
    hp.u_nonneg (by linarith) hc_pos hm_pos hshort.le hx.continuous_I
    (fun s hs => hx.hasDerivWithinAt_I s (by linarith [hs.1, hp.u_nonneg]))
    (fun s hs => by
      have hβS0 := hS₀_on s ⟨by linarith [hs.1, hp.u_nonneg], hs.2.le⟩
      have hIu_nn : 0 ≤ I (s - p.u) := (hI_all_pos (s - p.u) (by linarith [hs.1, hp.u_nonneg])).le
      have hs_nn := hnn s (by linarith [hs.1, hp.u_nonneg])
      have h12 : 0 ≤ p.β₁ * S₁ s * I (s - p.u) + p.β₂ * S₂ s * I (s - p.u) :=
        add_nonneg
          (mul_nonneg (mul_nonneg hp.β₁_pos.le hs_nn.2.1) hIu_nn)
          (mul_nonneg (mul_nonneg hp.β₂_pos.le hs_nn.2.2.1) hIu_nn)
      have h0_term : (p.μ + p.d + c) * I (s - p.u) ≤ p.β₀ * S₀ s * I (s - p.u) :=
        mul_le_mul_of_nonneg_right hβS0 hIu_nn
      linarith)
    (fun s hs => hdecay s ⟨by linarith [hs.1], le_min (by linarith [hs.2]) hs.2⟩)
    t ⟨hshort.le, le_rfl⟩

/-- **Permanence of the infection in the delayed HIV/AIDS model.** Let the parameters `p` be
admissible (`Params.Admissible`) with `β₁ ≤ β₀`, `β₂ ≤ β₀` and `β₀ > 𝒟₀` (`Params.D₀`). Then there
is `m > 0` such that every solution `(S₀, S₁, S₂, Z, I)` (`Params.IsSolution`) whose initial state
with history `I` lies in the phase set `𝒳_u` (`Params.InPhaseSet`), with `S₀(0) > 0` and
`I > 0` on `[-u, 0]`, satisfies:

1. eventually `I(t) ≥ m`, so `liminf I ≥ m`, with `m` the same for all such solutions;
2. for every `δ > 0`, frequently as `t → ∞`,
   `I(t) ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ)) - δ`, that is,
   `limsup I ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))`, with `γ = γ₀ + γ₁ + γ₂` (`Params.γ`).

The matching upper bound `limsup I ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀)` for nonnegative solutions is
`Params.IsSolution.eventually_I_le_of_D₀_lt`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.6, (1.19) and (1.20), and
Section 5, Lemma 5.1, (5.1). -/
public theorem permanence (p : Params) (hp : p.Admissible) (hβ₁ : p.β₁ ≤ p.β₀)
    (hβ₂ : p.β₂ ≤ p.β₀) (h : p.D₀ < p.β₀) :
    ∃ m > 0, ∀ S₀ S₁ S₂ Z I : ℝ → ℝ, p.IsSolution S₀ S₁ S₂ Z I →
      p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I → 0 < S₀ 0 → (∀ θ ∈ Icc (-p.u) 0, 0 < I θ) →
        (∀ᶠ t in atTop, m ≤ I t) ∧
          ∀ δ > 0, ∃ᶠ t in atTop,
            p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ)) - δ ≤ I t := by
  have _ := hβ₁; have _ := hβ₂
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos; have hβ₀ := hp.β₀_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos]
  have hb₀_pos : 0 < p.b₀ := p.b₀_pos hp
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  let Mstar : ℝ := p.μ * (p.β₀ - p.D₀) / (p.D₀ * p.b₀)
  have hMstar_pos : 0 < Mstar := div_pos (mul_pos hμ (by linarith)) (mul_pos hD₀_pos hb₀_pos)
  have hMstar_id : p.β₀ * p.B / (p.μ + p.b₀ * Mstar) = p.μ + p.d := by
    have h1 : p.μ + p.b₀ * Mstar = p.μ * p.β₀ / p.D₀ := by
      dsimp [Mstar]
      field_simp [hD₀_pos.ne', hb₀_pos.ne']
      ring
    rw [h1]
    unfold Params.D₀
    field_simp [hB.ne', hμ.ne', hβ₀.ne', (by linarith : p.μ + p.d ≠ 0)]
  let I₁ : ℝ := Mstar / 2
  have hI₁_pos : 0 < I₁ := half_pos hMstar_pos
  let ε₁ : ℝ := (p.b₀ * (Mstar - I₁)) / (2 * p.γ)
  have hε₁_pos : 0 < ε₁ := div_pos (mul_pos hb₀_pos (by dsimp [I₁]; linarith)) (by positivity)
  have hdenom_ε₁ : p.μ + p.b₀ * I₁ + p.γ * ε₁ < p.μ + p.b₀ * Mstar := by
    have h1 : p.γ * ε₁ = p.b₀ * (Mstar - I₁) / 2 := by dsimp [ε₁]; field_simp [hγ_pos.ne']
    have h2 : I₁ = Mstar / 2 := rfl
    nlinarith [hb₀_pos, hMstar_pos]
  have hstrict_ε₁ : p.μ + p.d < p.β₀ * p.B / (p.μ + p.b₀ * I₁ + p.γ * ε₁) := by
    rw [← hMstar_id]
    exact div_lt_div_of_pos_left (mul_pos hβ₀ hB) (by positivity) hdenom_ε₁
  let A_S : ℝ := p.β₀ * p.B / (p.μ + p.b₀ * I₁ + p.γ * ε₁)
  let c : ℝ := (A_S - (p.μ + p.d)) / 2
  have hc_pos : 0 < c := by dsimp [c, A_S]; linarith
  let k_S : ℝ := p.μ + p.b₀ * I₁ + p.γ * ε₁
  have hkS_pos : 0 < k_S := by positivity
  let TZ : ℝ := max (Real.log ((p.q * p.B / (p.μ * p.η) + 1) / ε₁) / p.η) 0
  have hTZ_nn : 0 ≤ TZ := le_max_right _ _
  have hTZ_bound : p.q * p.B / (p.μ * p.η) * Real.exp (-(p.η * TZ)) ≤ ε₁ := by
    have hlog : Real.log ((p.q * p.B / (p.μ * p.η) + 1) / ε₁) ≤ p.η * TZ := by
      have h1 : Real.log ((p.q * p.B / (p.μ * p.η) + 1) / ε₁) / p.η ≤ TZ := le_max_left _ _
      calc Real.log ((p.q * p.B / (p.μ * p.η) + 1) / ε₁)
          = p.η * (Real.log ((p.q * p.B / (p.μ * p.η) + 1) / ε₁) / p.η) :=
            (mul_div_cancel₀ _ hη.ne').symm
        _ ≤ p.η * TZ := mul_le_mul_of_nonneg_left h1 hη.le
    have hexp : (p.q * p.B / (p.μ * p.η) + 1) / ε₁ ≤ Real.exp (p.η * TZ) := by
      rw [← Real.exp_log (div_pos (by positivity) hε₁_pos)]
      exact Real.exp_le_exp.mpr hlog
    have hinv : Real.exp (-(p.η * TZ)) ≤ ε₁ / (p.q * p.B / (p.μ * p.η) + 1) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hε₁_pos (by positivity)), inv_div]
      exact hexp
    calc p.q * p.B / (p.μ * p.η) * Real.exp (-(p.η * TZ))
        ≤ (p.q * p.B / (p.μ * p.η) + 1) * (ε₁ / (p.q * p.B / (p.μ * p.η) + 1)) := by
          have h1 : p.q * p.B / (p.μ * p.η) ≤ p.q * p.B / (p.μ * p.η) + 1 := by linarith
          exact mul_le_mul h1 hinv (Real.exp_pos _).le (by positivity)
      _ = ε₁ := mul_div_cancel₀ ε₁ (by positivity)
  let TS : ℝ := max (Real.log ((A_S + 1) / c) / k_S) 0
  have hTS_nn : 0 ≤ TS := le_max_right _ _
  have hTS_bound : A_S * Real.exp (-(k_S * TS)) ≤ c := by
    have hlog : Real.log ((A_S + 1) / c) ≤ k_S * TS := by
      have h1 : Real.log ((A_S + 1) / c) / k_S ≤ TS := le_max_left _ _
      calc Real.log ((A_S + 1) / c) = k_S * (Real.log ((A_S + 1) / c) / k_S) :=
            (mul_div_cancel₀ _ hkS_pos.ne').symm
        _ ≤ k_S * TS := mul_le_mul_of_nonneg_left h1 hkS_pos.le
    have hAS_pos : 0 < A_S := by dsimp [A_S]; positivity
    have hexp : (A_S + 1) / c ≤ Real.exp (k_S * TS) := by
      rw [← Real.exp_log (div_pos (by positivity) hc_pos)]
      exact Real.exp_le_exp.mpr hlog
    have hinv : Real.exp (-(k_S * TS)) ≤ c / (A_S + 1) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hc_pos (by positivity)), inv_div]
      exact hexp
    calc A_S * Real.exp (-(k_S * TS)) ≤ (A_S + 1) * (c / (A_S + 1)) :=
          mul_le_mul (by linarith) hinv (Real.exp_pos _).le (by positivity)
      _ = c := mul_div_cancel₀ c (by positivity)
  let L : ℝ := TZ + p.u + TS
  have hL_nn : 0 ≤ L := by linarith [hp.u_nonneg]
  let m : ℝ := I₁ * Real.exp (-((p.μ + p.d) * (L + p.u)))
  have hm_pos : 0 < m := mul_pos hI₁_pos (Real.exp_pos _)
  refine ⟨m, hm_pos, fun S₀ S₁ S₂ Z I hx h0 _hS₀0 hIpos => ?_⟩
  have hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t :=
    nonneg_of_inPhaseSet p hp hx h0
  have hphase : ∀ t, 0 ≤ t → p.InPhaseSet (S₀ t) (S₁ t) (S₂ t) (Z t) (fun θ => I (t + θ)) :=
    fun t ht => hx.inPhaseSet hp hnn h0 ht
  have hI_all_pos : ∀ t, -p.u ≤ t → 0 < I t := I_pos_of_inPhaseSet hp hx hnn hIpos
  have hlimsup : ∀ δ > 0, ∃ᶠ t in atTop, Mstar - δ ≤ I t :=
    permanence_limsup_ge hp h hx hnn hI_all_pos
  refine ⟨?_, hlimsup⟩
  have hex : ∃ t ≥ (0 : ℝ), I₁ ≤ I t := by
    have hfreq := hlimsup (Mstar / 2) (half_pos hMstar_pos)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨t, ht0, hIt⟩ := hfreq 0
    exact ⟨t, ht0, by dsimp [I₁]; linarith⟩
  obtain ⟨tstar, htstar_nn, hItstar⟩ := hex
  rw [eventually_atTop]
  refine ⟨tstar, fun t ht => ?_⟩
  by_cases hIt : I₁ ≤ I t
  · have hm_le : m ≤ I₁ := by
      dsimp [m]
      have h1 : Real.exp (-((p.μ + p.d) * (L + p.u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hp.u_nonneg])
      exact mul_le_of_le_one_right hI₁_pos.le h1
    exact hm_le.trans hIt
  push Not at hIt
  -- Let `ta = sSup {s ∈ [tstar, t] | I₁ ≤ I s}`; then `I ta = I₁` and `I < I₁` on `(ta, t]`.
  let Aset := {s ∈ Icc tstar t | I₁ ≤ I s}
  have hA_ne : Aset.Nonempty := ⟨tstar, ⟨le_rfl, ht⟩, hItstar⟩
  have hA_bdd : BddAbove Aset := ⟨t, fun s hs => hs.1.2⟩
  let ta := sSup Aset
  have hta_ge : tstar ≤ ta := le_csSup hA_bdd hA_ne.some_mem |>.trans' hA_ne.some_mem.1.1
  have hta_le : ta ≤ t := csSup_le hA_ne (fun s hs => hs.1.2)
  have hta_nn : 0 ≤ ta := htstar_nn.trans hta_ge
  have hIta_ge : I₁ ≤ I ta := by
    by_contra hlt; push Not at hlt
    have hopen := hx.continuous_I.continuousAt.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    have hta_gt : tstar < ta := by
      rcases eq_or_lt_of_le hta_ge with heq | hlt'
      · rw [← heq] at hlt; linarith
      · exact hlt'
    obtain ⟨s, hsA, hrs⟩ := exists_lt_of_lt_csSup hA_ne
      (max_lt hta_gt (by linarith : ta - δ / 2 < ta))
    have hs_ball : dist s ta < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hA_bdd hsA])]
      linarith [lt_of_le_of_lt (le_max_right _ _) hrs]
    linarith [hball hs_ball, hsA.2]
  have hta_lt : ta < t := lt_of_le_of_ne hta_le fun heq => by rw [heq] at hIta_ge; linarith
  have hI_lt_on : ∀ s ∈ Ioc ta t, I s < I₁ := fun s hs => by
    by_contra hge; push Not at hge
    have hsA : s ∈ Aset := ⟨⟨hta_ge.trans hs.1.le, hs.2⟩, hge⟩
    linarith [le_csSup hA_bdd hsA, hs.1]
  have hIta_eq : I ta = I₁ := by
    apply le_antisymm _ hIta_ge
    by_contra hgt; push Not at hgt
    have hopen := hx.continuous_I.continuousAt.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    let s := min t (ta + δ / 2)
    have hs_gt : ta < s := lt_min hta_lt (by linarith)
    have hs_ball : dist s ta < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_right t (ta + δ / 2)]
    linarith [hball hs_ball, hI_lt_on s ⟨hs_gt, min_le_left _ _⟩]
  have hI_le_on : ∀ s ∈ Icc ta t, I s ≤ I₁ := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hIta_eq.le
    · exact (hI_lt_on s ⟨hgt, hs.2⟩).le
  exact permanence_excursion hp hx hnn hphase hI_all_pos hI₁_pos hε₁_pos hc_pos
    hTZ_nn hTS_nn rfl hTZ_bound hTS_bound hta_nn hta_lt hIta_eq hI_le_on

/-! ### Part 3: Linear stability of the endemic equilibrium without delay -/

/-- Explicit degree-5 polynomial expansion of `charFun` at `u = 0` for an endemic equilibrium. -/
private lemma charFun_u_eq_zero_poly (p : Params) (hu : p.u = 0) {s₀ s₁ s₂ z i : ℝ}
    (hG : p.β₀ * s₀ + p.β₁ * s₁ + p.β₂ * s₂ = p.μ + p.d) (ζ : ℂ) :
    let a₀ : ℝ := p.μ + p.β₀ * i + p.γ * z
    let a₁ : ℝ := p.μ + p.β₁ * i
    let a₂ : ℝ := p.μ + p.β₂ * i
    p.charFun s₀ s₁ s₂ z i ζ =
      ζ * (ζ + a₀) * (ζ + a₁) * (ζ + a₂) * (ζ + p.η) +
      (p.β₀ * i * (p.β₀ * s₀ * (ζ + p.η) + p.q * p.γ * s₀) * (ζ + a₁) * (ζ + a₂) +
       p.β₁ * i * ((p.β₁ * s₁ * (ζ + p.η) - p.q * p.γ₁ * s₀) * (ζ + a₀) +
         p.γ₁ * z * (p.β₀ * s₀ * (ζ + p.η) + p.q * p.γ * s₀)) * (ζ + a₂) +
       p.β₂ * i * ((p.β₂ * s₂ * (ζ + p.η) - p.q * p.γ₂ * s₀) * (ζ + a₀) +
         p.γ₂ * z * (p.β₀ * s₀ * (ζ + p.η) + p.q * p.γ * s₀)) * (ζ + a₁)) := by
  intro a₀ a₁ a₂
  have hGc : (p.β₀ : ℂ) * s₀ + p.β₁ * s₁ + p.β₂ * s₂ - (p.μ + p.d) = 0 := by
    have := congrArg (Complex.ofReal : ℝ → ℂ) hG
    push_cast at this
    linear_combination this
  unfold Params.charFun Params.charMatrix
  simp only [hu, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, hGc]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succAbove, Fin.castSucc_lt_succ_iff, Fin.val_zero, Fin.val_succ,
    Fin.isValue, pow_zero, a₀, a₁, a₂]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
    Nat.not_lt_zero, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

/-- Constant term of `charFun` at `u = 0` at an endemic equilibrium is strictly positive
under `hcond` and `p.D₀ < p.β₀`. -/
private lemma charFun_zero_pos (p : Params) (hp : p.Admissible) (hu : p.u = 0)
    (hD : p.D₀ < p.β₀)
    (hcond : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ p.D₀ * (p.D₀ + p.q / p.η * p.γ))
    {i : ℝ} (hi : 0 < i) (hGi : p.G i = p.μ + p.d) :
    0 < (p.charFun (p.eqS₀ i) (p.eqS₁ i) (p.eqS₂ i) (p.eqZ i) i 0).re := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₀ := hp.β₀_pos; have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  have hb₀_pos : 0 < p.b₀ := p.b₀_pos hp
  have hd₀ : 0 < p.μ + p.b₀ * i := p.denom_pos hp hi.le
  have hd₁ : 0 < p.μ + p.β₁ * i := by positivity
  have hd₂ : 0 < p.μ + p.β₂ * i := by positivity
  have hGeq : p.β₀ * p.eqS₀ i + p.β₁ * p.eqS₁ i + p.β₂ * p.eqS₂ i = p.μ + p.d := by
    rw [← p.G_eq]; exact hGi
  have hpoly := charFun_u_eq_zero_poly p hu (z := p.eqZ i) (i := i) hGeq 0
  have ha₀ : p.μ + p.β₀ * i + p.γ * p.eqZ i = p.μ + p.b₀ * i := by
    unfold Params.b₀ Params.eqZ; field_simp [hη.ne']; ring
  -- Evaluate the real part at ζ = 0.
  have hre : (p.charFun (p.eqS₀ i) (p.eqS₁ i) (p.eqS₂ i) (p.eqZ i) i 0).re =
      i * (p.μ + p.b₀ * i) * (p.μ + p.β₁ * i) * (p.μ + p.β₂ * i) * p.η *
        (p.β₀ * p.b₀ * p.B / (p.μ + p.b₀ * i) ^ 2 -
          p.B * p.q / p.η *
            (p.β₁ * p.γ₁ * (p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2) /
              ((p.μ + p.β₁ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) +
             p.β₂ * p.γ₂ * (p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2) /
              ((p.μ + p.β₂ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2))) := by
    dsimp only at hpoly
    rw [hpoly]
    simp only [zero_mul, zero_add, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    rw [ha₀]
    have hqγ : p.q * p.γ = p.η * (p.b₀ - p.β₀) := by
      unfold Params.b₀; field_simp [hη.ne']; ring
    rw [hqγ]
    unfold Params.eqS₀ Params.eqS₁ Params.eqS₂ Params.eqZ
    field_simp [hη.ne', hd₀.ne', hd₁.ne', hd₂.ne']
    ring
  rw [hre]
  apply mul_pos (by positivity)
  have h1 : (p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2) / ((p.μ + p.β₁ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) ≤
      1 / (p.μ + p.b₀ * i) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1a : p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2 ≤ (p.μ + p.β₁ * i) ^ 2 := by
      have : 0 ≤ p.β₁ * p.b₀ * i ^ 2 := by positivity
      have : 0 ≤ 2 * p.μ * p.β₁ * i := by positivity
      have : 0 ≤ p.β₁ ^ 2 * i ^ 2 := by positivity
      linarith [show (p.μ + p.β₁ * i) ^ 2 = p.μ ^ 2 + 2 * p.μ * p.β₁ * i + p.β₁ ^ 2 * i ^ 2 by ring]
    have h1b := mul_le_mul_of_nonneg_right h1a (sq_nonneg (p.μ + p.b₀ * i))
    linarith
  have h2 : (p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2) / ((p.μ + p.β₂ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) ≤
      1 / (p.μ + p.b₀ * i) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2a : p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2 ≤ (p.μ + p.β₂ * i) ^ 2 := by
      have : 0 ≤ p.β₂ * p.b₀ * i ^ 2 := by positivity
      have : 0 ≤ 2 * p.μ * p.β₂ * i := by positivity
      have : 0 ≤ p.β₂ ^ 2 * i ^ 2 := by positivity
      linarith [show (p.μ + p.β₂ * i) ^ 2 = p.μ ^ 2 + 2 * p.μ * p.β₂ * i + p.β₂ ^ 2 * i ^ 2 by ring]
    have h2b := mul_le_mul_of_nonneg_right h2a (sq_nonneg (p.μ + p.b₀ * i))
    linarith
  have hstrict : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) < p.β₀ * p.b₀ := by
    have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
    have hlt : p.D₀ * (p.D₀ + p.q / p.η * p.γ) < p.β₀ * (p.β₀ + p.q / p.η * p.γ) := by
      have : 0 < p.q / p.η * p.γ := by positivity
      nlinarith
    unfold Params.b₀; linarith
  have h3 : p.B * p.q / p.η *
      (p.β₁ * p.γ₁ * (p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2) /
        ((p.μ + p.β₁ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) +
       p.β₂ * p.γ₂ * (p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2) /
        ((p.μ + p.β₂ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2)) ≤
      p.B * (p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂)) / (p.μ + p.b₀ * i) ^ 2 := by
    have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ₁.le hγ₁.le)
    have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ₂.le hγ₂.le)
    have hsum : p.β₁ * p.γ₁ * (p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2) /
        ((p.μ + p.β₁ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) +
        p.β₂ * p.γ₂ * (p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2) /
        ((p.μ + p.β₂ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) ≤
        (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) / (p.μ + p.b₀ * i) ^ 2 := by
      have heq : (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) / (p.μ + p.b₀ * i) ^ 2 =
          p.β₁ * p.γ₁ * (1 / (p.μ + p.b₀ * i) ^ 2) +
          p.β₂ * p.γ₂ * (1 / (p.μ + p.b₀ * i) ^ 2) := by ring
      rw [heq]
      have h1'' : p.β₁ * p.γ₁ * (p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2) /
          ((p.μ + p.β₁ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) =
          p.β₁ * p.γ₁ * ((p.μ ^ 2 - p.β₁ * p.b₀ * i ^ 2) /
            ((p.μ + p.β₁ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2)) := by ring
      have h2'' : p.β₂ * p.γ₂ * (p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2) /
          ((p.μ + p.β₂ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2) =
          p.β₂ * p.γ₂ * ((p.μ ^ 2 - p.β₂ * p.b₀ * i ^ 2) /
            ((p.μ + p.β₂ * i) ^ 2 * (p.μ + p.b₀ * i) ^ 2)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ p.B * p.q / p.η)
    convert hmul using 1; ring
  have h4 : p.B * (p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂)) / (p.μ + p.b₀ * i) ^ 2 <
      p.β₀ * p.b₀ * p.B / (p.μ + p.b₀ * i) ^ 2 := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith
  linarith

/-- Uniform upper bound on the endemic infection level `i` for `b ∈ (D₀, b_hi]`. -/
private lemma endemic_i_le_of_le (p : Params) (hp : p.Admissible)
    (b_hi b : ℝ) (hDb : p.D₀ < b) (hbh : b ≤ b_hi) {i : ℝ} (hi : 0 < i)
    (hGi : ({ p with β₀ := b } : Params).G i = p.μ + p.d) :
    i ≤ p.B * (b_hi + p.q / p.η * (p.γ₁ + p.γ₂)) /
      ((p.μ + p.d) * (p.D₀ + p.q / p.η * p.γ)) := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  let pb : Params := { p with β₀ := b }
  have hb0 : 0 < b := hD₀_pos.trans hDb
  have hpb_adm : pb.Admissible :=
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb0, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  have hb₀_pos : 0 < pb.b₀ := pb.b₀_pos hpb_adm
  have hb₀_ge : p.D₀ + p.q / p.η * p.γ ≤ pb.b₀ := by
    have : pb.b₀ = b + p.q / p.η * p.γ := rfl
    linarith
  have hd₀ : 0 < p.μ + pb.b₀ * i := pb.denom_pos hpb_adm hi.le
  have h1 : pb.G i ≤ p.B * (b_hi + p.q / p.η * (p.γ₁ + p.γ₂)) / (pb.b₀ * i) := by
    have hG_le : pb.G i ≤
        b * p.B / (pb.b₀ * i) +
          p.B * p.q / p.η * (p.γ₁ / (pb.b₀ * i) + p.γ₂ / (pb.b₀ * i)) := by
      have hG_def : pb.G i = b * p.B / (p.μ + pb.b₀ * i) +
          p.B * p.q / p.η *
            (p.β₁ * p.γ₁ * i / ((p.μ + p.β₁ * i) * (p.μ + pb.b₀ * i)) +
             p.β₂ * p.γ₂ * i / ((p.μ + p.β₂ * i) * (p.μ + pb.b₀ * i))) := rfl
      rw [hG_def]
      have ha : b * p.B / (p.μ + pb.b₀ * i) ≤ b * p.B / (pb.b₀ * i) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h1' : p.β₁ * p.γ₁ * i / ((p.μ + p.β₁ * i) * (p.μ + pb.b₀ * i)) ≤
          p.γ₁ / (pb.b₀ * i) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul1 : p.β₁ * i ≤ p.μ + p.β₁ * i := by linarith
        have hmul2 : pb.b₀ * i ≤ p.μ + pb.b₀ * i := by linarith
        have hprod := mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
        have hprod' := mul_le_mul_of_nonneg_left hprod hγ₁.le
        linarith
      have h2' : p.β₂ * p.γ₂ * i / ((p.μ + p.β₂ * i) * (p.μ + pb.b₀ * i)) ≤
          p.γ₂ / (pb.b₀ * i) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul1 : p.β₂ * i ≤ p.μ + p.β₂ * i := by linarith
        have hmul2 : pb.b₀ * i ≤ p.μ + pb.b₀ * i := by linarith
        have hprod := mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
        have hprod' := mul_le_mul_of_nonneg_left hprod hγ₂.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left (add_le_add h1' h2')
        (by positivity : 0 ≤ p.B * p.q / p.η)
      linarith
    have h2 : b * p.B / (pb.b₀ * i) +
        p.B * p.q / p.η * (p.γ₁ / (pb.b₀ * i) + p.γ₂ / (pb.b₀ * i)) ≤
        p.B * (b_hi + p.q / p.η * (p.γ₁ + p.γ₂)) / (pb.b₀ * i) := by
      have heq : b * p.B / (pb.b₀ * i) +
          p.B * p.q / p.η * (p.γ₁ / (pb.b₀ * i) + p.γ₂ / (pb.b₀ * i)) =
          p.B * (b + p.q / p.η * (p.γ₁ + p.γ₂)) / (pb.b₀ * i) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hB.le) (by positivity)
    exact hG_le.trans h2
  rw [hGi, le_div_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  have hmul : (p.D₀ + p.q / p.η * p.γ) * i ≤ pb.b₀ * i := mul_le_mul_of_nonneg_right hb₀_ge hi.le
  have hmul2 := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ p.μ + p.d)
  linarith

/-- Quadratic upper bound `c_low * i² ≤ (b - D₀) * B / μ` for `b ∈ (D₀, D₀ + 1]`. -/
private lemma endemic_i_sq_le (p : Params) (hp : p.Admissible)
    (hcond : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ p.D₀ * (p.D₀ + p.q / p.η * p.γ)) :
    let Imax : ℝ := p.B * (p.D₀ + 1 + p.q / p.η * (p.γ₁ + p.γ₂)) /
        ((p.μ + p.d) * (p.D₀ + p.q / p.η * p.γ))
    let b₀max : ℝ := p.D₀ + 1 + p.q / p.η * p.γ
    let c_low : ℝ := p.B * (p.q / p.η) *
        (p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * Imax)) +
         p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * Imax))) /
        (p.μ + b₀max * Imax)
    0 < c_low ∧ ∀ b i : ℝ, p.D₀ < b → b ≤ p.D₀ + 1 → 0 < i →
      ({ p with β₀ := b } : Params).G i = p.μ + p.d →
      c_low * i ^ 2 ≤ (b - p.D₀) * p.B / p.μ := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  intro Imax b₀max c_low
  have hImax_pos : 0 < Imax := by positivity
  have hclow_pos : 0 < c_low := by positivity
  refine ⟨hclow_pos, fun b i hDb hb1 hi hGi => ?_⟩
  let pb : Params := { p with β₀ := b }
  have hb0 : 0 < b := hD₀_pos.trans hDb
  have hpb_adm : pb.Admissible :=
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb0, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  have hi_le : i ≤ Imax := endemic_i_le_of_le p hp (p.D₀ + 1) b hDb hb1 hi hGi
  have hb₀_pos : 0 < pb.b₀ := pb.b₀_pos hpb_adm
  have hb₀_le : pb.b₀ ≤ b₀max := by
    have : pb.b₀ = b + p.q / p.η * p.γ := rfl
    dsimp [b₀max]; linarith
  have hd₀ : 0 < p.μ + pb.b₀ * i := pb.denom_pos hpb_adm hi.le
  have hd₁ : 0 < p.μ + p.β₁ * i := by positivity
  have hd₂ : 0 < p.μ + p.β₂ * i := by positivity
  have hdiff_eq : (b - p.D₀) * p.B / p.μ = b * p.B / p.μ - pb.G i := by
    rw [hGi]; unfold Params.D₀; field_simp [hB.ne', hμ.ne']
  have hGdiff : b * p.B / p.μ - pb.G i =
      p.B * i / (p.μ + pb.b₀ * i) *
        (b * pb.b₀ / p.μ -
          p.q / p.η * (p.β₁ * p.γ₁ / (p.μ + p.β₁ * i) + p.β₂ * p.γ₂ / (p.μ + p.β₂ * i))) := by
    have hG_def : pb.G i = b * p.B / (p.μ + pb.b₀ * i) +
        p.B * p.q / p.η *
          (p.β₁ * p.γ₁ * i / ((p.μ + p.β₁ * i) * (p.μ + pb.b₀ * i)) +
           p.β₂ * p.γ₂ * i / ((p.μ + p.β₂ * i) * (p.μ + pb.b₀ * i))) := rfl
    rw [hG_def]
    field_simp [hμ.ne', hη.ne', hd₀.ne', hd₁.ne', hd₂.ne']
    ring
  have hcond_b : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ b * pb.b₀ := by
    have h1 : p.D₀ * (p.D₀ + p.q / p.η * p.γ) ≤ b * (b + p.q / p.η * p.γ) := by
      have : 0 < p.q / p.η * p.γ := by positivity
      nlinarith
    exact hcond.trans h1
  have hbracket : p.q / p.η *
      (p.β₁ ^ 2 * p.γ₁ * i / (p.μ * (p.μ + p.β₁ * i)) +
       p.β₂ ^ 2 * p.γ₂ * i / (p.μ * (p.μ + p.β₂ * i))) ≤
      b * pb.b₀ / p.μ -
        p.q / p.η * (p.β₁ * p.γ₁ / (p.μ + p.β₁ * i) + p.β₂ * p.γ₂ / (p.μ + p.β₂ * i)) := by
    have h1 : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) / p.μ ≤ b * pb.b₀ / p.μ :=
      div_le_div_of_nonneg_right hcond_b hμ.le
    have h2 : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) / p.μ -
        p.q / p.η * (p.β₁ * p.γ₁ / (p.μ + p.β₁ * i) + p.β₂ * p.γ₂ / (p.μ + p.β₂ * i)) =
        p.q / p.η *
          (p.β₁ ^ 2 * p.γ₁ * i / (p.μ * (p.μ + p.β₁ * i)) +
           p.β₂ ^ 2 * p.γ₂ * i / (p.μ * (p.μ + p.β₂ * i))) := by
      field_simp [hμ.ne', hη.ne', hd₁.ne', hd₂.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbracket (by positivity : 0 ≤ p.B * i / (p.μ + pb.b₀ * i))
  rw [← hGdiff, ← hdiff_eq] at hmul
  have hmono1 : p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * Imax)) ≤
      p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * i)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi_le hβ₁.le)) hμ.le)
  have hmono2 : p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * Imax)) ≤
      p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * i)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi_le hβ₂.le)) hμ.le)
  have hmono0 : p.B / (p.μ + b₀max * Imax) ≤ p.B / (p.μ + pb.b₀ * i) :=
    div_le_div_of_nonneg_left hB.le hd₀
      (add_le_add le_rfl (mul_le_mul hb₀_le hi_le hi.le (by positivity)))
  have hlow : c_low * i ^ 2 ≤
      p.B * i / (p.μ + pb.b₀ * i) *
        (p.q / p.η * (p.β₁ ^ 2 * p.γ₁ * i / (p.μ * (p.μ + p.β₁ * i)) +
          p.β₂ ^ 2 * p.γ₂ * i / (p.μ * (p.μ + p.β₂ * i)))) := by
    have hstep1 : c_low * i ^ 2 =
        (p.B / (p.μ + b₀max * Imax)) * (p.q / p.η) *
          (p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * Imax)) +
           p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * Imax))) * i ^ 2 := by
      dsimp [c_low]; ring
    have hstep2 : p.B * i / (p.μ + pb.b₀ * i) *
        (p.q / p.η * (p.β₁ ^ 2 * p.γ₁ * i / (p.μ * (p.μ + p.β₁ * i)) +
          p.β₂ ^ 2 * p.γ₂ * i / (p.μ * (p.μ + p.β₂ * i)))) =
        (p.B / (p.μ + pb.b₀ * i)) * (p.q / p.η) *
          (p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * i)) +
           p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * i))) * i ^ 2 := by ring
    rw [hstep1, hstep2]
    have hprod : (p.B / (p.μ + b₀max * Imax)) *
        (p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * Imax)) +
         p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * Imax))) ≤
        (p.B / (p.μ + pb.b₀ * i)) *
        (p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * i)) +
         p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * i))) :=
      mul_le_mul hmono0 (add_le_add hmono1 hmono2) (by positivity) (by positivity)
    have hprod2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ p.q / p.η)) (sq_nonneg i)
    linarith
  exact hlow.trans hmul

/-- For `Re ζ ≥ 0` and `r > 0`, `‖ζ + r‖ ≥ r` and `‖ζ + r‖ ≥ ‖ζ‖`. -/
private lemma norm_add_real_ge {ζ : ℂ} (hre : 0 ≤ ζ.re) {r : ℝ} (hr : 0 < r) :
    r ≤ ‖ζ + (r : ℂ)‖ ∧ ‖ζ‖ ≤ ‖ζ + (r : ℂ)‖ := by
  have hsq : ‖ζ + (r : ℂ)‖ ^ 2 = (ζ.re + r) ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hsqζ : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  constructor
  · nlinarith [norm_nonneg (ζ + (r : ℂ)), sq_nonneg ζ.im]
  · nlinarith [norm_nonneg (ζ + (r : ℂ)), norm_nonneg ζ]

/-- Shared norm bound for the `Q₁` / `Q₂` branches in `endemic_charFun_ne_zero_large_zeta`. -/
private lemma norm_Q_branch_le_large {ζ : ℂ} {βk γk sk s0 z q η μ b b₀max Bs0 Bsk γ a₀ : ℝ}
    (hβk : 0 < βk) (hγk : 0 < γk) (hq : 0 < q) (hη : 0 < η) (hμ : 0 < μ) (hγ : 0 < γ)
    (hb₀max : 0 < b₀max) (hBs0 : 0 < Bs0) (hBsk : 0 < Bsk)
    (hsk_nn : 0 ≤ sk) (hsk_le : sk ≤ Bsk) (hs0_nn : 0 ≤ s0) (hs0_le : s0 ≤ Bs0)
    (hz_nn : 0 ≤ z) (hz_le : z ≤ q / η)
    (h1_le_η : 1 ≤ ‖ζ + (η : ℂ)‖ / η) (h1_le_a0 : 1 ≤ ‖ζ + (a₀ : ℂ)‖ / μ)
    (hQ_inner : ‖(b : ℂ) * s0 * (ζ + η) + q * γ * s0‖ ≤
      (b₀max * Bs0 + q * γ * Bs0) * (‖ζ + (η : ℂ)‖ * (1 + 1 / η))) (a_other : ℝ) :
    ‖(βk : ℂ) * (((βk : ℂ) * sk * (ζ + η) - q * γk * s0) * (ζ + a₀) +
        γk * z * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0)) * (ζ + a_other)‖ ≤
      βk * ((βk * Bsk + q * γk * Bs0) + (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0)) *
        (1 + 1 / η) * (1 + 1 / μ) *
        ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ * ‖ζ + (a_other : ℂ)‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβk]
  have hA : ‖((βk : ℂ) * sk * (ζ + η) - q * γk * s0) * (ζ + a₀)‖ ≤
      (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖(βk : ℂ) * sk * (ζ + η) - q * γk * s0‖
        ≤ ‖(βk : ℂ) * sk * (ζ + η)‖ + ‖(q : ℂ) * γk * s0‖ := norm_sub_le _ _
      _ = βk * sk * ‖ζ + (η : ℂ)‖ + q * γk * s0 := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβk,
            abs_of_nonneg hsk_nn, abs_of_pos hq, abs_of_pos hγk, abs_of_nonneg hs0_nn]
      _ ≤ βk * Bsk * ‖ζ + (η : ℂ)‖ + q * γk * Bs0 * (‖ζ + (η : ℂ)‖ / η) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk_le hβk.le)
            (norm_nonneg (ζ + (η : ℂ)))
          have h2 := (mul_le_mul_of_nonneg_left hs0_le (by positivity : 0 ≤ q * γk)).trans
            (le_mul_of_one_le_right (by positivity) h1_le_η)
          linarith
      _ ≤ (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * ‖ζ + (η : ℂ)‖ := by
          have hnn_norm : 0 ≤ ‖ζ + (η : ℂ)‖ := norm_nonneg _
          have h1 : 0 ≤ βk * Bsk * (‖ζ + (η : ℂ)‖ / η) := by positivity
          have h2 : 0 ≤ q * γk * Bs0 * ‖ζ + (η : ℂ)‖ := by positivity
          have heq : (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * ‖ζ + (η : ℂ)‖ =
              βk * Bsk * ‖ζ + (η : ℂ)‖ + βk * Bsk * (‖ζ + (η : ℂ)‖ / η) +
              q * γk * Bs0 * ‖ζ + (η : ℂ)‖ + q * γk * Bs0 * (‖ζ + (η : ℂ)‖ / η) := by ring
          linarith
  have hB' : ‖(γk : ℂ) * z * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0)‖ ≤
      (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) *
        (1 + 1 / η) * (1 / μ) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by
    rw [norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγk, abs_of_nonneg hz_nn]
    have h1 : γk * z ≤ q / η * γk := by
      have := mul_le_mul_of_nonneg_left hz_le hγk.le; linarith
    have h2 := mul_le_mul h1 hQ_inner (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1_le_a0
      (by positivity : 0 ≤ (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) *
        (‖ζ + (η : ℂ)‖ * (1 + 1 / η)))
    have heq : (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) *
        (‖ζ + (η : ℂ)‖ * (1 + 1 / η)) * (‖ζ + (a₀ : ℂ)‖ / μ) =
        (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) *
          (1 + 1 / η) * (1 / μ) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by ring
    linarith
  have hsum := (norm_add_le _ _).trans (add_le_add hA hB')
  have hcomb : (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ +
      (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) *
        (1 + 1 / η) * (1 / μ) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ ≤
      ((βk * Bsk + q * γk * Bs0) + (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0)) *
        (1 + 1 / η) * (1 + 1 / μ) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by
    have h1 : 0 ≤ (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * (1 / μ) *
        ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by positivity
    have h2 : 0 ≤ (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) *
        (1 + 1 / η) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by positivity
    have heq : ((βk * Bsk + q * γk * Bs0) + (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0)) *
        (1 + 1 / η) * (1 + 1 / μ) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ =
        (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ +
        (βk * Bsk + q * γk * Bs0) * (1 + 1 / η) * (1 / μ) * ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ +
        (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) * (1 + 1 / η) *
          ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ +
        (q / η * γk) * (b₀max * Bs0 + q * γ * Bs0) * (1 + 1 / η) * (1 / μ) *
          ‖ζ + (η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans hcomb) hβk.le
  have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg (ζ + (a_other : ℂ)))
  linarith

/-- Helper bound combining the three branch estimates `Q₀, Q₁, Q₂` against `‖T_main‖`. -/
private lemma large_zeta_Qsum_le {Q₀ Q₁ Q₂ T_main : ℂ}
    {c0 c1 c2 C_Q η μ r₀ nζ n0 n1 n2 nη : ℝ}
    (hQ0 : ‖Q₀‖ ≤ c0 * (1 + 1 / η) * nη * n1 * n2)
    (hQ1 : ‖Q₁‖ ≤ c1 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n2)
    (hQ2 : ‖Q₂‖ ≤ c2 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n1)
    (hTmain : ‖T_main‖ = nζ * n0 * n1 * n2 * nη)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hsum : c0 + c1 + c2 ≤ C_Q)
    (hη : 0 < η) (hμ : 0 < μ) (hr₀ : 0 < r₀)
    (hnζ : r₀ ≤ nζ) (hn0 : μ ≤ n0) (hn1 : μ ≤ n1) (hn2 : μ ≤ n2) (hnη : 0 < nη) :
    ‖Q₀ + Q₁ + Q₂‖ ≤ (C_Q * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) + 1) * ‖T_main‖ := by
  have hnζ_pos : 0 < nζ := hr₀.trans_le hnζ
  have hn0_pos : 0 < n0 := hμ.trans_le hn0
  have hn1_pos : 0 < n1 := hμ.trans_le hn1
  have hn2_pos : 0 < n2 := hμ.trans_le hn2
  have hTpos : 0 < ‖T_main‖ := by rw [hTmain]; positivity
  have hinv_ζ : 1 ≤ nζ / r₀ := (one_le_div hr₀).mpr hnζ
  have hinv_0 : 1 ≤ n0 / μ := (one_le_div hμ).mpr hn0
  have hinv_1 : 1 ≤ n1 / μ := (one_le_div hμ).mpr hn1
  have hinv_2 : 1 ≤ n2 / μ := (one_le_div hμ).mpr hn2
  have h3_base : (1 / r₀) * (1 / μ) ≤ (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) := by
    have ha : 1 / μ ≤ (1 + 1 / μ) ^ 2 := by
      have hsq : 0 ≤ 1 + (1 / μ) ^ 2 := by positivity
      linarith [show (1 + 1 / μ) ^ 2 = 1 + 2 * (1 / μ) + (1 / μ) ^ 2 by ring, div_pos one_pos hμ]
    have hb : 1 / r₀ ≤ 1 + 1 / r₀ := by linarith
    have := mul_le_mul ha hb (by positivity) (by positivity)
    linarith
  have h4_base : (1 + 1 / μ) * ((1 / r₀) * (1 / μ)) ≤ (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) := by
    have ha : 1 / μ ≤ 1 + 1 / μ := by linarith
    have hb : 1 / r₀ ≤ 1 + 1 / r₀ := by linarith
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity))
      (by positivity : 0 ≤ 1 + 1 / μ)
    linarith [show (1 + 1 / μ) * ((1 + 1 / μ) * (1 + 1 / r₀)) =
      (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) by ring]
  have h0' : ‖Q₀‖ ≤ c0 * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ := by
    have h1 : ‖Q₀‖ ≤ c0 * (1 + 1 / η) * nη * n1 * n2 * (nζ / r₀) :=
      hQ0.trans (le_mul_of_one_le_right (by positivity) hinv_ζ)
    have h2 : ‖Q₀‖ ≤ c0 * (1 + 1 / η) * nη * n1 * n2 * (nζ / r₀) * (n0 / μ) :=
      h1.trans (le_mul_of_one_le_right (by positivity) hinv_0)
    have heq : c0 * (1 + 1 / η) * nη * n1 * n2 * (nζ / r₀) * (n0 / μ) =
        c0 * (1 + 1 / η) * ((1 / r₀) * (1 / μ)) * ‖T_main‖ := by
      rw [hTmain]; ring
    rw [heq] at h2
    have h5 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3_base (by positivity : 0 ≤ c0 * (1 + 1 / η))) hTpos.le
    exact h2.trans (by simpa only [mul_assoc] using h5)
  have h1' : ‖Q₁‖ ≤ c1 * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ := by
    have h1 : ‖Q₁‖ ≤ c1 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n2 * (nζ / r₀) :=
      hQ1.trans (le_mul_of_one_le_right (by positivity) hinv_ζ)
    have h2 : ‖Q₁‖ ≤ c1 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n2 * (nζ / r₀) * (n1 / μ) :=
      h1.trans (le_mul_of_one_le_right (by positivity) hinv_1)
    have heq : c1 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n2 * (nζ / r₀) * (n1 / μ) =
        c1 * (1 + 1 / η) * ((1 + 1 / μ) * ((1 / r₀) * (1 / μ))) * ‖T_main‖ := by
      rw [hTmain]; ring
    rw [heq] at h2
    have h5 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4_base (by positivity : 0 ≤ c1 * (1 + 1 / η))) hTpos.le
    exact h2.trans (by simpa only [mul_assoc] using h5)
  have h2' : ‖Q₂‖ ≤ c2 * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ := by
    have h1 : ‖Q₂‖ ≤ c2 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n1 * (nζ / r₀) :=
      hQ2.trans (le_mul_of_one_le_right (by positivity) hinv_ζ)
    have h2 : ‖Q₂‖ ≤ c2 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n1 * (nζ / r₀) * (n2 / μ) :=
      h1.trans (le_mul_of_one_le_right (by positivity) hinv_2)
    have heq : c2 * (1 + 1 / η) * (1 + 1 / μ) * nη * n0 * n1 * (nζ / r₀) * (n2 / μ) =
        c2 * (1 + 1 / η) * ((1 + 1 / μ) * ((1 / r₀) * (1 / μ))) * ‖T_main‖ := by
      rw [hTmain]; ring
    rw [heq] at h2
    have h5 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4_base (by positivity : 0 ≤ c2 * (1 + 1 / η))) hTpos.le
    exact h2.trans (by simpa only [mul_assoc] using h5)
  have htri : ‖Q₀ + Q₁ + Q₂‖ ≤ ‖Q₀‖ + ‖Q₁‖ + ‖Q₂‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hfactor_nn : 0 ≤ (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsum hfactor_nn
  have hsum12 := add_le_add (add_le_add h0' h1') h2'
  have hlin : c0 * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ +
      c1 * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ +
      c2 * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖ =
      (c0 + c1 + c2) * ((1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖) := by ring
  have htail : C_Q * ((1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖) ≤
      (C_Q * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) + 1) * ‖T_main‖ := by
    have heq : (C_Q * (1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) + 1) * ‖T_main‖ =
        C_Q * ((1 + 1 / η) * (1 + 1 / μ) ^ 2 * (1 + 1 / r₀) * ‖T_main‖) + ‖T_main‖ := by ring
    linarith only [heq, hTpos]
  exact htri.trans (hsum12.trans (hlin.le.trans (hmul.trans htail)))

/-- Case 1 (`‖ζ‖ ≥ r₀`): no unstable roots for sufficiently small `i > 0`. -/
private lemma endemic_charFun_ne_zero_large_zeta (p : Params) (hp : p.Admissible) (hu : p.u = 0)
    (r₀ : ℝ) (hr₀_pos : 0 < r₀) :
    ∃ i₁ > 0, ∀ b : ℝ, p.D₀ < b → b ≤ p.D₀ + 1 →
      ∀ i : ℝ, 0 < i → i ≤ i₁ → ({ p with β₀ := b } : Params).G i = p.μ + p.d →
      ∀ ζ : ℂ, ({ p with β₀ := b } : Params).charFun
        (({ p with β₀ := b } : Params).eqS₀ i) (({ p with β₀ := b } : Params).eqS₁ i)
        (({ p with β₀ := b } : Params).eqS₂ i) (({ p with β₀ := b } : Params).eqZ i) i ζ = 0 →
      0 ≤ ζ.re → r₀ ≤ ‖ζ‖ → False := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  let pb (b : ℝ) : Params := { p with β₀ := b }
  have hpb_adm : ∀ b : ℝ, 0 < b → (pb b).Admissible := fun b hb =>
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  let b₀max : ℝ := p.D₀ + 1 + p.q / p.η * p.γ
  have hb₀max_pos : 0 < b₀max := by dsimp [b₀max]; positivity
  let B_s0 : ℝ := p.B / p.μ
  have hBs0_pos : 0 < B_s0 := by dsimp [B_s0]; positivity
  let B_s1 : ℝ := p.q * p.γ₁ * p.B / (p.η * p.μ ^ 2)
  have hBs1_pos : 0 < B_s1 := by dsimp [B_s1]; positivity
  let B_s2 : ℝ := p.q * p.γ₂ * p.B / (p.η * p.μ ^ 2)
  have hBs2_pos : 0 < B_s2 := by dsimp [B_s2]; positivity
  let C_a : ℝ := b₀max + p.β₁ + p.β₂
  have hCa_pos : 0 < C_a := by dsimp [C_a]; positivity
  let C_Q : ℝ :=
    b₀max * (b₀max * B_s0 + p.q * p.γ * B_s0) +
    p.β₁ * ((p.β₁ * B_s1 + p.q * p.γ₁ * B_s0) +
      (p.q / p.η * p.γ₁) * (b₀max * B_s0 + p.q * p.γ * B_s0)) +
    p.β₂ * ((p.β₂ * B_s2 + p.q * p.γ₂ * B_s0) +
      (p.q / p.η * p.γ₂) * (b₀max * B_s0 + p.q * p.γ * B_s0)) + 1
  have hCQ_pos : 0 < C_Q := by dsimp [C_Q]; positivity
  have hnorm_add_pos (ζ : ℂ) (hre : 0 ≤ ζ.re) {r : ℝ} (hr : 0 < r) :
      r ≤ ‖ζ + r‖ ∧ ‖ζ‖ ≤ ‖ζ + r‖ := by
    have hsq : ‖ζ + (r : ℂ)‖ ^ 2 = (ζ.re + r) ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hsqζ : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    constructor
    · nlinarith [norm_nonneg (ζ + (r : ℂ)), sq_nonneg ζ.im]
    · nlinarith [norm_nonneg (ζ + (r : ℂ)), norm_nonneg ζ]
  let D_big : ℝ := C_Q * (1 + 1 / p.η) * (1 + 1 / p.μ) ^ 2 * (1 + 1 / r₀) + 1
  have hDbig_pos : 0 < D_big := by dsimp [D_big]; positivity
  let i₁ : ℝ := min 1 (1 / (2 * D_big))
  have hi₁_pos : 0 < i₁ := by dsimp [i₁]; positivity
  refine ⟨i₁, hi₁_pos, fun b hDb hb1 i hi hii₀ hGi ζ hζ hre_not hζ_big => ?_⟩
  have hi1 : i ≤ 1 := hii₀.trans (min_le_left _ _)
  have hb0 : 0 < b := hD₀_pos.trans hDb
  have hGeq : (pb b).β₀ * (pb b).eqS₀ i + (pb b).β₁ * (pb b).eqS₁ i +
      (pb b).β₂ * (pb b).eqS₂ i = (pb b).μ + (pb b).d := by
    rw [← (pb b).G_eq]; exact hGi
  set a₀ : ℝ := p.μ + b * i + p.γ * (pb b).eqZ i
  set a₁ : ℝ := p.μ + p.β₁ * i
  set a₂ : ℝ := p.μ + p.β₂ * i
  have ha₀_eq : a₀ = p.μ + (pb b).b₀ * i := by
    dsimp [a₀]; unfold Params.b₀ Params.eqZ Params.γ pb; dsimp; field_simp [hη.ne']; ring
  have hb₀_b_pos : 0 < (pb b).b₀ := (pb b).b₀_pos (hpb_adm b hb0)
  have hd₀_b_pos : 0 < p.μ + (pb b).b₀ * i := (pb b).denom_pos (hpb_adm b hb0) hi.le
  have ha₀_ge : p.μ ≤ a₀ := by rw [ha₀_eq]; linarith [mul_pos hb₀_b_pos hi]
  have ha₁_ge : p.μ ≤ a₁ := by dsimp [a₁]; linarith [mul_pos hβ₁ hi]
  have ha₂_ge : p.μ ≤ a₂ := by dsimp [a₂]; linarith [mul_pos hβ₂ hi]
  have ha₀_le : a₀ ≤ p.μ + C_a * i := by
    rw [ha₀_eq]
    have hb₀_le : (pb b).b₀ ≤ C_a := by
      have : (pb b).b₀ = b + p.q / p.η * p.γ := rfl
      dsimp [C_a, b₀max]; linarith
    linarith [mul_le_mul_of_nonneg_right hb₀_le hi.le]
  have ha₁_le : a₁ ≤ p.μ + C_a * i := by
    have hβ₁_le : p.β₁ ≤ C_a := by dsimp [C_a]; linarith
    dsimp [a₁]; linarith [mul_le_mul_of_nonneg_right hβ₁_le hi.le]
  have ha₂_le : a₂ ≤ p.μ + C_a * i := by
    have hβ₂_le : p.β₂ ≤ C_a := by dsimp [C_a]; linarith
    dsimp [a₂]; linarith [mul_le_mul_of_nonneg_right hβ₂_le hi.le]
  have hs0_nn : 0 ≤ (pb b).eqS₀ i := by unfold Params.eqS₀ pb; dsimp; positivity
  have hs0_le : (pb b).eqS₀ i ≤ B_s0 := by
    unfold Params.eqS₀ pb B_s0; dsimp
    exact div_le_div_of_nonneg_left hB.le hμ (by linarith [mul_pos hb₀_b_pos hi])
  have hs1_nn : 0 ≤ (pb b).eqS₁ i := by unfold Params.eqS₁ pb; dsimp; positivity
  have hs1_le : (pb b).eqS₁ i ≤ B_s1 := by
    unfold Params.eqS₁ pb B_s1; dsimp
    have h1 : p.q * p.γ₁ * i * p.B ≤ p.q * p.γ₁ * p.B := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi1 (mul_nonneg hq.le hγ₁.le)) hB.le
      linarith
    have h2a : p.μ * p.μ ≤ (p.μ + p.β₁ * i) * (p.μ + (pb b).b₀ * i) :=
      mul_le_mul (by linarith [mul_pos hβ₁ hi]) (by linarith [mul_pos hb₀_b_pos hi])
        hμ.le (by positivity)
    have h2 : p.η * p.μ ^ 2 ≤ p.η * (p.μ + p.β₁ * i) * (p.μ + (pb b).b₀ * i) := by
      have := mul_le_mul_of_nonneg_left h2a hη.le
      linarith [show p.μ ^ 2 = p.μ * p.μ by ring]
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hs2_nn : 0 ≤ (pb b).eqS₂ i := by unfold Params.eqS₂ pb; dsimp; positivity
  have hs2_le : (pb b).eqS₂ i ≤ B_s2 := by
    unfold Params.eqS₂ pb B_s2; dsimp
    have h1 : p.q * p.γ₂ * i * p.B ≤ p.q * p.γ₂ * p.B := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi1 (mul_nonneg hq.le hγ₂.le)) hB.le
      linarith
    have h2a : p.μ * p.μ ≤ (p.μ + p.β₂ * i) * (p.μ + (pb b).b₀ * i) :=
      mul_le_mul (by linarith [mul_pos hβ₂ hi]) (by linarith [mul_pos hb₀_b_pos hi])
        hμ.le (by positivity)
    have h2 : p.η * p.μ ^ 2 ≤ p.η * (p.μ + p.β₂ * i) * (p.μ + (pb b).b₀ * i) := by
      have := mul_le_mul_of_nonneg_left h2a hη.le
      linarith [show p.μ ^ 2 = p.μ * p.μ by ring]
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hz_nn : 0 ≤ (pb b).eqZ i := by unfold Params.eqZ pb; dsimp; positivity
  have hz_le : (pb b).eqZ i ≤ p.q / p.η := by
    unfold Params.eqZ pb; dsimp
    rw [div_le_div_iff_of_pos_right hη]
    have := mul_le_mul_of_nonneg_left hi1 hq.le
    linarith
  let T_main : ℂ := ζ * (ζ + a₀) * (ζ + a₁) * (ζ + a₂) * (ζ + p.η)
  let Q₀ : ℂ := (b : ℂ) * ((b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) + p.q * p.γ * (pb b).eqS₀ i) *
      (ζ + a₁) * (ζ + a₂)
  let Q₁ : ℂ := (p.β₁ : ℂ) * (((p.β₁ : ℂ) * (pb b).eqS₁ i * (ζ + p.η) -
      p.q * p.γ₁ * (pb b).eqS₀ i) * (ζ + a₀) +
      p.γ₁ * (pb b).eqZ i * ((b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) +
        p.q * p.γ * (pb b).eqS₀ i)) * (ζ + a₂)
  let Q₂ : ℂ := (p.β₂ : ℂ) * (((p.β₂ : ℂ) * (pb b).eqS₂ i * (ζ + p.η) -
      p.q * p.γ₂ * (pb b).eqS₀ i) * (ζ + a₀) +
      p.γ₂ * (pb b).eqZ i * ((b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) +
        p.q * p.γ * (pb b).eqS₀ i)) * (ζ + a₁)
  have hmain_eq : T_main + (i : ℂ) * (Q₀ + Q₁ + Q₂) = 0 := by
    have h1 : T_main + (i : ℂ) * (Q₀ + Q₁ + Q₂) =
        (pb b).charFun ((pb b).eqS₀ i) ((pb b).eqS₁ i) ((pb b).eqS₂ i) ((pb b).eqZ i) i ζ := by
      rw [charFun_u_eq_zero_poly (pb b) hu (z := (pb b).eqZ i) (i := i) hGeq ζ]
      dsimp [T_main, Q₀, Q₁, Q₂, pb, a₀, a₁, a₂, Params.γ]
      ring
    rw [h1, hζ]
  have hn0 := hnorm_add_pos ζ hre_not (hμ.trans_le ha₀_ge)
  have hn1 := hnorm_add_pos ζ hre_not (hμ.trans_le ha₁_ge)
  have hn2 := hnorm_add_pos ζ hre_not (hμ.trans_le ha₂_ge)
  have hnη := hnorm_add_pos ζ hre_not hη
  have h1_le_η : 1 ≤ ‖ζ + (p.η : ℂ)‖ / p.η := (one_le_div hη).mpr hnη.1
  have h1_le_a0 : 1 ≤ ‖ζ + (a₀ : ℂ)‖ / p.μ := (one_le_div hμ).mpr (ha₀_ge.trans hn0.1)
  have h1_le_a1 : 1 ≤ ‖ζ + (a₁ : ℂ)‖ / p.μ := (one_le_div hμ).mpr (ha₁_ge.trans hn1.1)
  have h1_le_a2 : 1 ≤ ‖ζ + (a₂ : ℂ)‖ / p.μ := (one_le_div hμ).mpr (ha₂_ge.trans hn2.1)
  have hb_le : b ≤ b₀max := by
    have hqηγ : 0 < p.q / p.η * p.γ := by positivity
    dsimp [b₀max]; linarith
  have hQ_inner : ‖(b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) + p.q * p.γ * (pb b).eqS₀ i‖ ≤
      (b₀max * B_s0 + p.q * p.γ * B_s0) * (‖ζ + (p.η : ℂ)‖ * (1 + 1 / p.η)) := by
    calc ‖(b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) + p.q * p.γ * (pb b).eqS₀ i‖
        ≤ ‖(b : ℂ) * (pb b).eqS₀ i * (ζ + p.η)‖ + ‖(p.q : ℂ) * p.γ * (pb b).eqS₀ i‖ :=
          norm_add_le _ _
      _ = b * (pb b).eqS₀ i * ‖ζ + (p.η : ℂ)‖ + p.q * p.γ * (pb b).eqS₀ i := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0,
            abs_of_nonneg hs0_nn, abs_of_pos hq, abs_of_pos hγ_pos]
      _ ≤ b₀max * B_s0 * ‖ζ + (p.η : ℂ)‖ +
          p.q * p.γ * B_s0 * (‖ζ + (p.η : ℂ)‖ / p.η) := by
          have h1 : b * (pb b).eqS₀ i ≤ b₀max * B_s0 :=
            mul_le_mul hb_le hs0_le hs0_nn (by dsimp [b₀max]; positivity)
          have h2 : p.q * p.γ * (pb b).eqS₀ i ≤ p.q * p.γ * B_s0 :=
            mul_le_mul_of_nonneg_left hs0_le (by positivity)
          have h3 : b * (pb b).eqS₀ i * ‖ζ + (p.η : ℂ)‖ ≤
              b₀max * B_s0 * ‖ζ + (p.η : ℂ)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          have h4 : p.q * p.γ * (pb b).eqS₀ i ≤
              p.q * p.γ * B_s0 * (‖ζ + (p.η : ℂ)‖ / p.η) :=
            h2.trans (le_mul_of_one_le_right (by dsimp [B_s0]; positivity) h1_le_η)
          linarith
      _ ≤ (b₀max * B_s0 + p.q * p.γ * B_s0) * (‖ζ + (p.η : ℂ)‖ * (1 + 1 / p.η)) := by
          have hnn_norm : 0 ≤ ‖ζ + (p.η : ℂ)‖ := norm_nonneg _
          have hnn_div : 0 ≤ ‖ζ + (p.η : ℂ)‖ / p.η := div_nonneg hnn_norm hη.le
          have h1 : 0 ≤ b₀max * B_s0 * (‖ζ + (p.η : ℂ)‖ / p.η) := by
            dsimp [b₀max, B_s0]; positivity
          have h2 : 0 ≤ p.q * p.γ * B_s0 * ‖ζ + (p.η : ℂ)‖ := by dsimp [B_s0]; positivity
          have heq : (b₀max * B_s0 + p.q * p.γ * B_s0) * (‖ζ + (p.η : ℂ)‖ * (1 + 1 / p.η)) =
              b₀max * B_s0 * ‖ζ + (p.η : ℂ)‖ + b₀max * B_s0 * (‖ζ + (p.η : ℂ)‖ / p.η) +
              p.q * p.γ * B_s0 * ‖ζ + (p.η : ℂ)‖ +
              p.q * p.γ * B_s0 * (‖ζ + (p.η : ℂ)‖ / p.η) := by ring
          linarith
  have hQ0_le : ‖Q₀‖ ≤ b₀max * (b₀max * B_s0 + p.q * p.γ * B_s0) *
      (1 + 1 / p.η) * ‖ζ + (p.η : ℂ)‖ * ‖ζ + (a₁ : ℂ)‖ * ‖ζ + (a₂ : ℂ)‖ := by
    dsimp [Q₀]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
    have h1 := mul_le_mul hb_le hQ_inner (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (norm_nonneg (ζ + (a₁ : ℂ))) (norm_nonneg (ζ + (a₂ : ℂ))))
    linarith
  have hQ1_le : ‖Q₁‖ ≤ p.β₁ * ((p.β₁ * B_s1 + p.q * p.γ₁ * B_s0) +
      (p.q / p.η * p.γ₁) * (b₀max * B_s0 + p.q * p.γ * B_s0)) *
      (1 + 1 / p.η) * (1 + 1 / p.μ) *
      ‖ζ + (p.η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ * ‖ζ + (a₂ : ℂ)‖ :=
    norm_Q_branch_le_large hβ₁ hγ₁ hq hη hμ hγ_pos hb₀max_pos hBs0_pos hBs1_pos
      hs1_nn hs1_le hs0_nn hs0_le hz_nn hz_le h1_le_η h1_le_a0 hQ_inner a₂
  have hQ2_le : ‖Q₂‖ ≤ p.β₂ * ((p.β₂ * B_s2 + p.q * p.γ₂ * B_s0) +
      (p.q / p.η * p.γ₂) * (b₀max * B_s0 + p.q * p.γ * B_s0)) *
      (1 + 1 / p.η) * (1 + 1 / p.μ) *
      ‖ζ + (p.η : ℂ)‖ * ‖ζ + (a₀ : ℂ)‖ * ‖ζ + (a₁ : ℂ)‖ :=
    norm_Q_branch_le_large hβ₂ hγ₂ hq hη hμ hγ_pos hb₀max_pos hBs0_pos hBs2_pos
      hs2_nn hs2_le hs0_nn hs0_le hz_nn hz_le h1_le_η h1_le_a0 hQ_inner a₁
  -- Now compare ‖Q₀‖, ‖Q₁‖, ‖Q₂‖ to ‖T_main‖ = ‖ζ‖ * ‖ζ+a₀‖ * ‖ζ+a₁‖ * ‖ζ+a₂‖ * ‖ζ+η‖!
  have hTmain_norm : ‖T_main‖ =
      ‖ζ‖ * ‖ζ + (a₀ : ℂ)‖ * ‖ζ + (a₁ : ℂ)‖ * ‖ζ + (a₂ : ℂ)‖ * ‖ζ + (p.η : ℂ)‖ := by
    dsimp [T_main]; simp only [norm_mul]
  have hTmain_pos : 0 < ‖T_main‖ := by
    rw [hTmain_norm]
    have : 0 < ‖ζ‖ := hr₀_pos.trans_le hζ_big
    have : 0 < ‖ζ + (a₀ : ℂ)‖ := hμ.trans_le (ha₀_ge.trans hn0.1)
    have : 0 < ‖ζ + (a₁ : ℂ)‖ := hμ.trans_le (ha₁_ge.trans hn1.1)
    have : 0 < ‖ζ + (a₂ : ℂ)‖ := hμ.trans_le (ha₂_ge.trans hn2.1)
    have : 0 < ‖ζ + (p.η : ℂ)‖ := hη.trans_le hnη.1
    positivity
  have hQsum_le : ‖Q₀ + Q₁ + Q₂‖ ≤ D_big * ‖T_main‖ := by
    have hsum_coeff :
        b₀max * (b₀max * B_s0 + p.q * p.γ * B_s0) +
        p.β₁ * ((p.β₁ * B_s1 + p.q * p.γ₁ * B_s0) +
          (p.q / p.η * p.γ₁) * (b₀max * B_s0 + p.q * p.γ * B_s0)) +
        p.β₂ * ((p.β₂ * B_s2 + p.q * p.γ₂ * B_s0) +
          (p.q / p.η * p.γ₂) * (b₀max * B_s0 + p.q * p.γ * B_s0)) ≤ C_Q := by
      have : C_Q = b₀max * (b₀max * B_s0 + p.q * p.γ * B_s0) +
          p.β₁ * ((p.β₁ * B_s1 + p.q * p.γ₁ * B_s0) +
            (p.q / p.η * p.γ₁) * (b₀max * B_s0 + p.q * p.γ * B_s0)) +
          p.β₂ * ((p.β₂ * B_s2 + p.q * p.γ₂ * B_s0) +
            (p.q / p.η * p.γ₂) * (b₀max * B_s0 + p.q * p.γ * B_s0)) + 1 := rfl
      linarith only [this]
    exact large_zeta_Qsum_le hQ0_le hQ1_le hQ2_le hTmain_norm
      (by positivity) (by positivity) (by positivity) hsum_coeff hη hμ hr₀_pos
      hζ_big (ha₀_ge.trans hn0.1) (ha₁_ge.trans hn1.1) (ha₂_ge.trans hn2.1) (hη.trans_le hnη.1)
  have hnorm_eq : ‖T_main‖ = i * ‖Q₀ + Q₁ + Q₂‖ := by
    have : T_main = -((i : ℂ) * (Q₀ + Q₁ + Q₂)) := eq_neg_of_add_eq_zero_left hmain_eq
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi]
  have hi_small : i * D_big ≤ 1 / 2 := by
    have h0 : i ≤ 1 / (2 * D_big) := hii₀.trans (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_right h0 hDbig_pos.le
    have heq : 1 / (2 * D_big) * D_big = 1 / 2 := by field_simp [hDbig_pos.ne']
    linarith only [h3, heq]
  have h1 := mul_le_mul_of_nonneg_left hQsum_le hi.le
  have h2 := mul_le_mul_of_nonneg_right hi_small hTmain_pos.le
  have h1' : i * (D_big * ‖T_main‖) = (i * D_big) * ‖T_main‖ := (mul_assoc _ _ _).symm
  linarith only [hnorm_eq, h1, h1', h2, hTmain_pos]


/-- Helper bound on `‖R_main‖` for `‖ζ‖ ≤ 1`. -/
private lemma rmain_norm_le {ζ : ℂ} {a₀ a₁ a₂ η A_max E_max : ℝ}
    (hζ_le1 : ‖ζ‖ ≤ 1) (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (ha₂_nn : 0 ≤ a₂)
    (hη : 0 < η) (hAmax_pos : 0 < A_max) (_hEmax_pos : 0 < E_max)
    (ha₀_leA : a₀ ≤ A_max) (ha₁_leA : a₁ ≤ A_max) (ha₂_leA : a₂ ≤ A_max) (hη_leE : η ≤ E_max) :
    ‖ζ ^ 3 + ((a₀ : ℂ) + a₁ + a₂ + η) * ζ ^ 2 +
      ((a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η) * ζ +
      ((a₀ : ℂ) * a₁ * a₂ + (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * η)‖ ≤
    1 + (3 * A_max + E_max) + (3 * A_max ^ 2 + 3 * A_max * E_max) +
      (A_max ^ 3 + 3 * A_max ^ 2 * E_max) + 1 := by
  have h1 : ‖ζ ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ_le1
  have h2 : ‖ζ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ_le1
  have h3 : ‖(a₀ : ℂ) + a₁ + a₂ + η‖ ≤ 3 * A_max + E_max := by
    have : ((a₀ : ℂ) + a₁ + a₂ + η) = ((a₀ + a₁ + a₂ + η : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have ha01 : a₀ * a₁ ≤ A_max ^ 2 := by
    simpa [sq] using mul_le_mul ha₀_leA ha₁_leA ha₁_nn hAmax_pos.le
  have ha02 : a₀ * a₂ ≤ A_max ^ 2 := by
    simpa [sq] using mul_le_mul ha₀_leA ha₂_leA ha₂_nn hAmax_pos.le
  have ha12 : a₁ * a₂ ≤ A_max ^ 2 := by
    simpa [sq] using mul_le_mul ha₁_leA ha₂_leA ha₂_nn hAmax_pos.le
  have h4 : ‖(a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η‖ ≤
      3 * A_max ^ 2 + 3 * A_max * E_max := by
    have : ((a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η) =
        ((a₀ * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsumη : (a₀ + a₁ + a₂) * η ≤ (3 * A_max) * E_max :=
      mul_le_mul (by linarith) hη_leE hη.le (by positivity)
    linarith
  have h5 : ‖(a₀ : ℂ) * a₁ * a₂ + (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * η‖ ≤
      A_max ^ 3 + 3 * A_max ^ 2 * E_max := by
    have : ((a₀ : ℂ) * a₁ * a₂ + (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * η) =
        ((a₀ * a₁ * a₂ + (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * η : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ha012 : a₀ * a₁ * a₂ ≤ A_max ^ 3 := by
      have := mul_le_mul ha01 ha₂_leA ha₂_nn (sq_nonneg A_max)
      linarith [show A_max ^ 2 * A_max = A_max ^ 3 by ring]
    have hsum2η : (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * η ≤ (3 * A_max ^ 2) * E_max :=
      mul_le_mul (by linarith) hη_leE hη.le (by positivity)
    linarith
  have ht1 := norm_add_le (ζ ^ 3 + ((a₀ : ℂ) + a₁ + a₂ + η) * ζ ^ 2 +
    ((a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η) * ζ)
    ((a₀ : ℂ) * a₁ * a₂ + (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * η)
  have ht2 := norm_add_le (ζ ^ 3 + ((a₀ : ℂ) + a₁ + a₂ + η) * ζ ^ 2)
    (((a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η) * ζ)
  have ht3 := norm_add_le (ζ ^ 3) (((a₀ : ℂ) + a₁ + a₂ + η) * ζ ^ 2)
  rw [norm_mul] at ht2 ht3
  have hm1 : ‖(a₀ : ℂ) + a₁ + a₂ + η‖ * ‖ζ ^ 2‖ ≤ 3 * A_max + E_max :=
    (mul_le_of_le_one_right (norm_nonneg _) h2).trans h3
  have hm2 : ‖(a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * η‖ * ‖ζ‖ ≤
      3 * A_max ^ 2 + 3 * A_max * E_max :=
    (mul_le_of_le_one_right (norm_nonneg _) hζ_le1).trans h4
  linarith

/-- Helper bound on cubic polynomial difference `p(ζ) - p(0)` for `‖ζ‖ ≤ 1`. -/
private lemma cubic_diff_norm_le {ζ : ℂ} {η A_max E_max u₁ u₀ x y : ℝ}
    (hζ_le1 : ‖ζ‖ ≤ 1) (hη : 0 < η) (hA1 : 1 ≤ A_max) (hE1 : 1 ≤ E_max) (hηE : η ≤ E_max)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A_max) (hyA : y ≤ A_max) :
    ‖((u₁ : ℂ) * (ζ + η) + u₀) * (ζ + x) * (ζ + y) - ((u₁ : ℂ) * η + u₀) * x * y‖ ≤
      (|u₁| + |u₀|) * (A_max + E_max + 2) ^ 3 * ‖ζ‖ := by
  have heq : ((u₁ : ℂ) * (ζ + η) + u₀) * (ζ + x) * (ζ + y) - ((u₁ : ℂ) * η + u₀) * x * y =
      ζ * ((u₁ : ℂ) * (ζ + x) * (ζ + y) + ((u₁ : ℂ) * η + u₀) * (ζ + x + y)) := by ring
  rw [heq, norm_mul]
  have hzx : ‖ζ + (x : ℂ)‖ ≤ A_max + 1 := by
    calc ‖ζ + (x : ℂ)‖ ≤ ‖ζ‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ = ‖ζ‖ + x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      _ ≤ A_max + 1 := by linarith
  have hzy : ‖ζ + (y : ℂ)‖ ≤ A_max + 1 := by
    calc ‖ζ + (y : ℂ)‖ ≤ ‖ζ‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ = ‖ζ‖ + y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
      _ ≤ A_max + 1 := by linarith
  have hzxy : ‖ζ + (x : ℂ) + y‖ ≤ 2 * A_max + 1 := by
    calc ‖ζ + (x : ℂ) + y‖ ≤ ‖ζ + (x : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ ≤ A_max + 1 + y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]; linarith
      _ ≤ 2 * A_max + 1 := by linarith
  have hinner : ‖(u₁ : ℂ) * (ζ + x) * (ζ + y) + ((u₁ : ℂ) * η + u₀) * (ζ + x + y)‖ ≤
      (|u₁| + |u₀|) * (A_max + E_max + 2) ^ 3 := by
    have ht := norm_add_le ((u₁ : ℂ) * (ζ + x) * (ζ + y)) (((u₁ : ℂ) * η + u₀) * (ζ + x + y))
    have h1 : ‖(u₁ : ℂ) * (ζ + x) * (ζ + y)‖ ≤ |u₁| * (A_max + 1) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul hzx hzy (norm_nonneg _) (by positivity)
      nlinarith [abs_nonneg u₁]
    have h2 : ‖((u₁ : ℂ) * η + u₀) * (ζ + x + y)‖ ≤ (|u₁| * E_max + |u₀|) * (2 * A_max + 1) := by
      rw [norm_mul]
      have h2a : ‖(u₁ : ℂ) * η + u₀‖ ≤ |u₁| * E_max + |u₀| := by
        calc ‖(u₁ : ℂ) * η + u₀‖ ≤ ‖(u₁ : ℂ) * η‖ + ‖(u₀ : ℂ)‖ := norm_add_le _ _
          _ = |u₁| * η + |u₀| := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη]
          _ ≤ |u₁| * E_max + |u₀| := by nlinarith [abs_nonneg u₁]
      exact mul_le_mul h2a hzxy (norm_nonneg _) (by positivity)
    have hS : 4 ≤ A_max + E_max + 2 := by linarith
    have hpoly1 : (A_max + 1) ^ 2 + E_max * (2 * A_max + 1) ≤ (A_max + E_max + 2) ^ 3 := by
      have h1' : (A_max + 1) ^ 2 + E_max * (2 * A_max + 1) ≤ (A_max + E_max + 2) ^ 2 := by nlinarith
      have h2' : (A_max + E_max + 2) ^ 2 ≤ (A_max + E_max + 2) ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ A_max + E_max + 2)
          (sq_nonneg (A_max + E_max + 2))
        linarith [show (A_max + E_max + 2) * (A_max + E_max + 2) ^ 2 =
          (A_max + E_max + 2) ^ 3 by ring]
      exact h1'.trans h2'
    have hpoly2 : 2 * A_max + 1 ≤ (A_max + E_max + 2) ^ 3 := by
      have h1' : 2 * A_max + 1 ≤ (A_max + E_max + 2) ^ 2 := by nlinarith
      have h2' : (A_max + E_max + 2) ^ 2 ≤ (A_max + E_max + 2) ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ A_max + E_max + 2)
          (sq_nonneg (A_max + E_max + 2))
        linarith [show (A_max + E_max + 2) * (A_max + E_max + 2) ^ 2 =
          (A_max + E_max + 2) ^ 3 by ring]
      exact h1'.trans h2'
    nlinarith [abs_nonneg u₁, abs_nonneg u₀]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hinner (norm_nonneg ζ)

/-- Helper bound on quadratic polynomial difference `p(ζ) - p(0)` for `‖ζ‖ ≤ 1`. -/
private lemma quad_diff_norm_le {ζ : ℂ} {η A_max E_max u₁ u₀ y : ℝ}
    (hζ_le1 : ‖ζ‖ ≤ 1) (hη : 0 < η) (hA1 : 1 ≤ A_max) (hE1 : 1 ≤ E_max) (hηE : η ≤ E_max)
    (hy : 0 ≤ y) (hyA : y ≤ A_max) :
    ‖((u₁ : ℂ) * (ζ + η) + u₀) * (ζ + y) - ((u₁ : ℂ) * η + u₀) * y‖ ≤
      (|u₁| + |u₀|) * (A_max + E_max + 2) ^ 3 * ‖ζ‖ := by
  have heq : ((u₁ : ℂ) * (ζ + η) + u₀) * (ζ + y) - ((u₁ : ℂ) * η + u₀) * y =
      ζ * ((u₁ : ℂ) * (ζ + y) + ((u₁ : ℂ) * η + u₀)) := by ring
  rw [heq, norm_mul]
  have hzy : ‖ζ + (y : ℂ)‖ ≤ A_max + 1 := by
    calc ‖ζ + (y : ℂ)‖ ≤ ‖ζ‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ = ‖ζ‖ + y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
      _ ≤ A_max + 1 := by linarith
  have hinner : ‖(u₁ : ℂ) * (ζ + y) + ((u₁ : ℂ) * η + u₀)‖ ≤
      (|u₁| + |u₀|) * (A_max + E_max + 2) ^ 3 := by
    have ht := norm_add_le ((u₁ : ℂ) * (ζ + y)) ((u₁ : ℂ) * η + u₀)
    have h1 : ‖(u₁ : ℂ) * (ζ + y)‖ ≤ |u₁| * (A_max + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg u₁]
    have h2 : ‖(u₁ : ℂ) * η + u₀‖ ≤ |u₁| * E_max + |u₀| := by
      calc ‖(u₁ : ℂ) * η + u₀‖ ≤ ‖(u₁ : ℂ) * η‖ + ‖(u₀ : ℂ)‖ := norm_add_le _ _
        _ = |u₁| * η + |u₀| := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη]
        _ ≤ |u₁| * E_max + |u₀| := by nlinarith [abs_nonneg u₁]
    have hS : 4 ≤ A_max + E_max + 2 := by linarith
    have hS3 : A_max + E_max + 2 ≤ (A_max + E_max + 2) ^ 3 := by
      have h1' : (1 : ℝ) ≤ (A_max + E_max + 2) ^ 2 := by nlinarith
      have h2' := mul_le_mul_of_nonneg_left h1' (by linarith : 0 ≤ A_max + E_max + 2)
      linarith [show (A_max + E_max + 2) * (A_max + E_max + 2) ^ 2 =
        (A_max + E_max + 2) ^ 3 by ring]
    have hpoly1 : A_max + 1 + E_max ≤ (A_max + E_max + 2) ^ 3 := by linarith
    have hpoly2 : (1 : ℝ) ≤ (A_max + E_max + 2) ^ 3 := by linarith
    nlinarith [abs_nonneg u₁, abs_nonneg u₀]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hinner (norm_nonneg ζ)

/-- Helper upper bound on `q₀_val` for `endemic_charFun_ne_zero_small_zeta`. -/
private lemma small_zeta_q0_le
    {b s0 s1 s2 z a₀ a₁ a₂ q η γ γ₁ γ₂ β₁ β₂ b₀max B_s0 B_s1 B_s2 A_max E_max : ℝ}
    (hb0 : 0 < b) (hq : 0 < q) (hη : 0 < η) (hγ : 0 < γ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hb₀max : 0 < b₀max) (hBs0 : 0 < B_s0) (hBs1 : 0 < B_s1)
    (hBs2 : 0 < B_s2) (hA1 : 1 ≤ A_max) (hE1 : 1 ≤ E_max)
    (hb_le : b ≤ b₀max) (hη_leE : η ≤ E_max)
    (hs0_nn : 0 ≤ s0) (hs0_le : s0 ≤ B_s0) (hs1_nn : 0 ≤ s1) (hs1_le : s1 ≤ B_s1)
    (hs2_nn : 0 ≤ s2) (hs2_le : s2 ≤ B_s2) (_hz_nn : 0 ≤ z) (hz_le : z ≤ q / η)
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (ha₂_nn : 0 ≤ a₂)
    (ha₀_leA : a₀ ≤ A_max) (ha₁_leA : a₁ ≤ A_max) (ha₂_leA : a₂ ≤ A_max) :
    b * (b * s0 * η + q * γ * s0) * a₁ * a₂ +
      β₁ * ((β₁ * s1 * η - q * γ₁ * s0) * a₀ + γ₁ * z * (b * s0 * η + q * γ * s0)) * a₂ +
      β₂ * ((β₂ * s2 * η - q * γ₂ * s0) * a₀ + γ₂ * z * (b * s0 * η + q * γ * s0)) * a₁ ≤
    (b₀max * (b₀max * B_s0 + q * γ * B_s0) +
      β₁ * ((β₁ * B_s1 + q * γ₁ * B_s0) + (q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) +
      β₂ * ((β₂ * B_s2 + q * γ₂ * B_s0) + (q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) + 1) *
      (A_max + E_max + 2) ^ 3 + 1 := by
  have hApos : 0 < A_max := by linarith
  have hEpos : 0 < E_max := by linarith
  have hAE_cube : A_max ^ 2 * E_max ≤ (A_max + E_max + 2) ^ 3 := by
    have h1 : A_max ≤ A_max + E_max + 2 := by linarith
    have h2 : E_max ≤ A_max + E_max + 2 := by linarith
    have h3 : A_max ^ 2 ≤ (A_max + E_max + 2) ^ 2 := by nlinarith
    have h4 := mul_le_mul h3 h2 hEpos.le (sq_nonneg _)
    linarith [show (A_max + E_max + 2) ^ 2 * (A_max + E_max + 2) =
      (A_max + E_max + 2) ^ 3 by ring]
  have hinner0 : b * s0 * η + q * γ * s0 ≤ (b₀max * B_s0 + q * γ * B_s0) * E_max := by
    have h1 : b * s0 * η ≤ b₀max * B_s0 * E_max :=
      mul_le_mul (mul_le_mul hb_le hs0_le hs0_nn hb₀max.le) hη_leE hη.le (by positivity)
    have h2 : q * γ * s0 ≤ q * γ * B_s0 * E_max :=
      (mul_le_mul_of_nonneg_left hs0_le (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hE1)
    linarith
  have ht0 : b * (b * s0 * η + q * γ * s0) * a₁ * a₂ ≤
      b₀max * (b₀max * B_s0 + q * γ * B_s0) * (A_max + E_max + 2) ^ 3 := by
    have h1 : b * (b * s0 * η + q * γ * s0) ≤
        b₀max * ((b₀max * B_s0 + q * γ * B_s0) * E_max) :=
      mul_le_mul hb_le hinner0 (by positivity) hb₀max.le
    have h2 : a₁ * a₂ ≤ A_max ^ 2 := by
      simpa [sq] using mul_le_mul ha₁_leA ha₂_leA ha₂_nn hApos.le
    have h3 := mul_le_mul h1 h2 (mul_nonneg ha₁_nn ha₂_nn) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hAE_cube
      (by positivity : 0 ≤ b₀max * (b₀max * B_s0 + q * γ * B_s0))
    linarith [show b * (b * s0 * η + q * γ * s0) * (a₁ * a₂) =
        b * (b * s0 * η + q * γ * s0) * a₁ * a₂ by ring,
      show b₀max * ((b₀max * B_s0 + q * γ * B_s0) * E_max) * A_max ^ 2 =
        b₀max * (b₀max * B_s0 + q * γ * B_s0) * (A_max ^ 2 * E_max) by ring]
  have hbranch (βk γk sk Bsk a_other : ℝ) (hβk : 0 < βk) (hγk : 0 < γk) (hBsk : 0 < Bsk)
      (hsk_nn : 0 ≤ sk) (hsk_le : sk ≤ Bsk) (hao_nn : 0 ≤ a_other) (hao_le : a_other ≤ A_max) :
      βk * ((βk * sk * η - q * γk * s0) * a₀ + γk * z * (b * s0 * η + q * γ * s0)) * a_other ≤
      βk * ((βk * Bsk + q * γk * B_s0) + (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0)) *
        (A_max + E_max + 2) ^ 3 := by
    have h1a : βk * sk * η - q * γk * s0 ≤ (βk * Bsk + q * γk * B_s0) * E_max := by
      have ha : βk * sk * η ≤ βk * Bsk * E_max :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsk_le hβk.le) hη_leE hη.le (by positivity)
      have hb : 0 ≤ q * γk * s0 := by positivity
      have hc : 0 ≤ q * γk * B_s0 * E_max := by positivity
      linarith
    have h1 : (βk * sk * η - q * γk * s0) * a₀ ≤ (βk * Bsk + q * γk * B_s0) * (E_max * A_max) := by
      have := mul_le_mul_of_nonneg_right h1a ha₀_nn
      have h1b : (βk * Bsk + q * γk * B_s0) * E_max * a₀ ≤
          (βk * Bsk + q * γk * B_s0) * E_max * A_max :=
        mul_le_mul_of_nonneg_left ha₀_leA (by positivity)
      linarith
    have h2 : γk * z * (b * s0 * η + q * γ * s0) ≤
        (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0) * (E_max * A_max) := by
      have h2b : γk * z ≤ q / η * γk := by
        have := mul_le_mul_of_nonneg_left hz_le hγk.le; linarith
      have h2c := mul_le_mul h2b hinner0 (by positivity) (by positivity)
      have h2d := le_mul_of_one_le_right
        (by positivity : 0 ≤ (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0) * E_max) hA1
      linarith
    have h3 : (βk * sk * η - q * γk * s0) * a₀ + γk * z * (b * s0 * η + q * γ * s0) ≤
        ((βk * Bsk + q * γk * B_s0) + (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0)) *
          (E_max * A_max) := by linarith
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hao_nn) hβk.le
    have h5 : E_max * A_max * a_other ≤ A_max ^ 2 * E_max := by
      have := mul_le_mul_of_nonneg_left hao_le (mul_nonneg hEpos.le hApos.le)
      linarith [show E_max * A_max * A_max = A_max ^ 2 * E_max by ring]
    have h6 := mul_le_mul_of_nonneg_left (h5.trans hAE_cube)
      (by positivity : 0 ≤ βk * ((βk * Bsk + q * γk * B_s0) +
        (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0)))
    linarith [show βk * (((βk * Bsk + q * γk * B_s0) +
        (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0)) * (E_max * A_max) * a_other) =
      βk * ((βk * Bsk + q * γk * B_s0) + (q / η * γk) * (b₀max * B_s0 + q * γ * B_s0)) *
        (E_max * A_max * a_other) by ring]
  have ht1 := hbranch β₁ γ₁ s1 B_s1 a₂ hβ₁ hγ₁ hBs1 hs1_nn hs1_le ha₂_nn ha₂_leA
  have ht2 := hbranch β₂ γ₂ s2 B_s2 a₁ hβ₂ hγ₂ hBs2 hs2_nn hs2_le ha₁_nn ha₁_leA
  have hcube_nn : 0 ≤ (A_max + E_max + 2) ^ 3 := by positivity
  linarith

/-- Helper bound on `‖Q₀ + Q₁ + Q₂ - q₀_val‖` for `endemic_charFun_ne_zero_small_zeta`. -/
private lemma small_zeta_Q_diff_le
    {ζ : ℂ} {b s0 s1 s2 z a₀ a₁ a₂ q η γ γ₁ γ₂ β₁ β₂ b₀max B_s0 B_s1 B_s2 A_max E_max : ℝ}
    (hζ_le1 : ‖ζ‖ ≤ 1)
    (hb0 : 0 < b) (hq : 0 < q) (hη : 0 < η) (hγ : 0 < γ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hb₀max : 0 < b₀max) (hA1 : 1 ≤ A_max) (hE1 : 1 ≤ E_max)
    (hb_le : b ≤ b₀max) (hη_leE : η ≤ E_max)
    (hs0_nn : 0 ≤ s0) (hs0_le : s0 ≤ B_s0) (hs1_nn : 0 ≤ s1) (hs1_le : s1 ≤ B_s1)
    (hs2_nn : 0 ≤ s2) (hs2_le : s2 ≤ B_s2) (hz_nn : 0 ≤ z) (hz_le : z ≤ q / η)
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (ha₂_nn : 0 ≤ a₂)
    (ha₀_leA : a₀ ≤ A_max) (ha₁_leA : a₁ ≤ A_max) (ha₂_leA : a₂ ≤ A_max) :
    ‖(b : ℂ) * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0) * (ζ + a₁) * (ζ + a₂) +
      (β₁ : ℂ) * (((β₁ : ℂ) * s1 * (ζ + η) - q * γ₁ * s0) * (ζ + a₀) +
        γ₁ * z * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0)) * (ζ + a₂) +
      (β₂ : ℂ) * (((β₂ : ℂ) * s2 * (ζ + η) - q * γ₂ * s0) * (ζ + a₀) +
        γ₂ * z * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0)) * (ζ + a₁) -
      ((b * (b * s0 * η + q * γ * s0) * a₁ * a₂ +
        β₁ * ((β₁ * s1 * η - q * γ₁ * s0) * a₀ +
          γ₁ * z * (b * s0 * η + q * γ * s0)) * a₂ +
        β₂ * ((β₂ * s2 * η - q * γ₂ * s0) * a₀ +
          γ₂ * z * (b * s0 * η + q * γ * s0)) * a₁ : ℝ) : ℂ)‖ ≤
    ((b₀max * (b₀max * B_s0 + q * γ * B_s0) +
      β₁ * ((β₁ * B_s1 + q * γ₁ * B_s0) + (q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) +
      β₂ * ((β₂ * B_s2 + q * γ₂ * B_s0) + (q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) + 1) *
      (A_max + E_max + 2) ^ 3 + 1) * ‖ζ‖ := by
  have hd0 := cubic_diff_norm_le (u₁ := b * s0) (u₀ := q * γ * s0)
    hζ_le1 hη hA1 hE1 hη_leE ha₁_nn ha₂_nn ha₁_leA ha₂_leA
  have hd1a := cubic_diff_norm_le (u₁ := β₁ * s1) (u₀ := -(q * γ₁ * s0))
    hζ_le1 hη hA1 hE1 hη_leE ha₀_nn ha₂_nn ha₀_leA ha₂_leA
  have hd1b := quad_diff_norm_le (u₁ := b * s0) (u₀ := q * γ * s0)
    hζ_le1 hη hA1 hE1 hη_leE ha₂_nn ha₂_leA
  have hd2a := cubic_diff_norm_le (u₁ := β₂ * s2) (u₀ := -(q * γ₂ * s0))
    hζ_le1 hη hA1 hE1 hη_leE ha₀_nn ha₁_nn ha₀_leA ha₁_leA
  have hd2b := quad_diff_norm_le (u₁ := b * s0) (u₀ := q * γ * s0)
    hζ_le1 hη hA1 hE1 hη_leE ha₁_nn ha₁_leA
  set D0 : ℂ := ((b * s0 : ℝ) * (ζ + η) + (q * γ * s0 : ℝ)) * (ζ + a₁) * (ζ + a₂) -
      ((b * s0 : ℝ) * η + (q * γ * s0 : ℝ)) * a₁ * a₂
  set D1a : ℂ := ((β₁ * s1 : ℝ) * (ζ + η) + (-(q * γ₁ * s0) : ℝ)) * (ζ + a₀) * (ζ + a₂) -
      ((β₁ * s1 : ℝ) * η + (-(q * γ₁ * s0) : ℝ)) * a₀ * a₂
  set D1b : ℂ := ((b * s0 : ℝ) * (ζ + η) + (q * γ * s0 : ℝ)) * (ζ + a₂) -
      ((b * s0 : ℝ) * η + (q * γ * s0 : ℝ)) * a₂
  set D2a : ℂ := ((β₂ * s2 : ℝ) * (ζ + η) + (-(q * γ₂ * s0) : ℝ)) * (ζ + a₀) * (ζ + a₁) -
      ((β₂ * s2 : ℝ) * η + (-(q * γ₂ * s0) : ℝ)) * a₀ * a₁
  set D2b : ℂ := ((b * s0 : ℝ) * (ζ + η) + (q * γ * s0 : ℝ)) * (ζ + a₁) -
      ((b * s0 : ℝ) * η + (q * γ * s0 : ℝ)) * a₁
  have hsplit :
      (b : ℂ) * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0) * (ζ + a₁) * (ζ + a₂) +
      (β₁ : ℂ) * (((β₁ : ℂ) * s1 * (ζ + η) - q * γ₁ * s0) * (ζ + a₀) +
        γ₁ * z * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0)) * (ζ + a₂) +
      (β₂ : ℂ) * (((β₂ : ℂ) * s2 * (ζ + η) - q * γ₂ * s0) * (ζ + a₀) +
        γ₂ * z * ((b : ℂ) * s0 * (ζ + η) + q * γ * s0)) * (ζ + a₁) -
      ((b * (b * s0 * η + q * γ * s0) * a₁ * a₂ +
        β₁ * ((β₁ * s1 * η - q * γ₁ * s0) * a₀ +
          γ₁ * z * (b * s0 * η + q * γ * s0)) * a₂ +
        β₂ * ((β₂ * s2 * η - q * γ₂ * s0) * a₀ +
          γ₂ * z * (b * s0 * η + q * γ * s0)) * a₁ : ℝ) : ℂ) =
      (b : ℂ) * D0 + (β₁ : ℂ) * D1a + ((β₁ * γ₁ * z : ℝ) : ℂ) * D1b +
      (β₂ : ℂ) * D2a + ((β₂ * γ₂ * z : ℝ) : ℂ) * D2b := by
    simp only [D0, D1a, D1b, D2a, D2b]; push_cast; ring
  rw [hsplit]
  have hrmul (r : ℝ) (hr : 0 ≤ r) (w : ℂ) : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have htri : ‖(b : ℂ) * D0 + (β₁ : ℂ) * D1a + ((β₁ * γ₁ * z : ℝ) : ℂ) * D1b +
      (β₂ : ℂ) * D2a + ((β₂ * γ₂ * z : ℝ) : ℂ) * D2b‖ ≤
      b * ‖D0‖ + β₁ * ‖D1a‖ + (β₁ * γ₁ * z) * ‖D1b‖ +
      β₂ * ‖D2a‖ + (β₂ * γ₂ * z) * ‖D2b‖ := by
    have h1 := norm_add_le ((b : ℂ) * D0 + (β₁ : ℂ) * D1a +
      ((β₁ * γ₁ * z : ℝ) : ℂ) * D1b + (β₂ : ℂ) * D2a) (((β₂ * γ₂ * z : ℝ) : ℂ) * D2b)
    have h2 := norm_add_le ((b : ℂ) * D0 + (β₁ : ℂ) * D1a +
      ((β₁ * γ₁ * z : ℝ) : ℂ) * D1b) ((β₂ : ℂ) * D2a)
    have h3 := norm_add_le ((b : ℂ) * D0 + (β₁ : ℂ) * D1a) (((β₁ * γ₁ * z : ℝ) : ℂ) * D1b)
    have h4 := norm_add_le ((b : ℂ) * D0) ((β₁ : ℂ) * D1a)
    rw [hrmul (β₂ * γ₂ * z) (by positivity)] at h1
    rw [hrmul β₂ hβ₂.le] at h2
    rw [hrmul (β₁ * γ₁ * z) (by positivity)] at h3
    rw [hrmul b hb0.le, hrmul β₁ hβ₁.le] at h4
    linarith only [h1, h2, h3, h4]
  have ha0_abs : |b * s0| + |q * γ * s0| ≤ b₀max * B_s0 + q * γ * B_s0 := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact add_le_add (mul_le_mul hb_le hs0_le hs0_nn hb₀max.le)
      (mul_le_mul_of_nonneg_left hs0_le (by positivity))
  have ha1_abs : |β₁ * s1| + |-(q * γ₁ * s0)| ≤ β₁ * B_s1 + q * γ₁ * B_s0 := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left hs1_le hβ₁.le)
      (mul_le_mul_of_nonneg_left hs0_le (by positivity))
  have ha2_abs : |β₂ * s2| + |-(q * γ₂ * s0)| ≤ β₂ * B_s2 + q * γ₂ * B_s0 := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left hs2_le hβ₂.le)
      (mul_le_mul_of_nonneg_left hs0_le (by positivity))
  set K : ℝ := (A_max + E_max + 2) ^ 3 * ‖ζ‖
  have hK_nn : 0 ≤ K := by positivity
  rw [mul_assoc] at hd0 hd1a hd1b hd2a hd2b
  have hD0' : b * ‖D0‖ ≤ b₀max * (b₀max * B_s0 + q * γ * B_s0) * K := by
    have h1 : ‖D0‖ ≤ (b₀max * B_s0 + q * γ * B_s0) * K :=
      hd0.trans (mul_le_mul_of_nonneg_right ha0_abs hK_nn)
    simpa only [mul_assoc] using mul_le_mul hb_le h1 (norm_nonneg _) hb₀max.le
  have hD1a' : β₁ * ‖D1a‖ ≤ β₁ * (β₁ * B_s1 + q * γ₁ * B_s0) * K := by
    have h1 : ‖D1a‖ ≤ (β₁ * B_s1 + q * γ₁ * B_s0) * K :=
      hd1a.trans (mul_le_mul_of_nonneg_right ha1_abs hK_nn)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 hβ₁.le
  have hD1b' : (β₁ * γ₁ * z) * ‖D1b‖ ≤
      β₁ * ((q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) * K := by
    have h1 : ‖D1b‖ ≤ (b₀max * B_s0 + q * γ * B_s0) * K :=
      hd1b.trans (mul_le_mul_of_nonneg_right ha0_abs hK_nn)
    have h2 : β₁ * γ₁ * z ≤ β₁ * (q / η * γ₁) := by
      have := mul_le_mul_of_nonneg_left hz_le (mul_nonneg hβ₁.le hγ₁.le)
      linarith only [this]
    simpa only [mul_assoc] using mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  have hD2a' : β₂ * ‖D2a‖ ≤ β₂ * (β₂ * B_s2 + q * γ₂ * B_s0) * K := by
    have h1 : ‖D2a‖ ≤ (β₂ * B_s2 + q * γ₂ * B_s0) * K :=
      hd2a.trans (mul_le_mul_of_nonneg_right ha2_abs hK_nn)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 hβ₂.le
  have hD2b' : (β₂ * γ₂ * z) * ‖D2b‖ ≤
      β₂ * ((q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) * K := by
    have h1 : ‖D2b‖ ≤ (b₀max * B_s0 + q * γ * B_s0) * K :=
      hd2b.trans (mul_le_mul_of_nonneg_right ha0_abs hK_nn)
    have h2 : β₂ * γ₂ * z ≤ β₂ * (q / η * γ₂) := by
      have := mul_le_mul_of_nonneg_left hz_le (mul_nonneg hβ₂.le hγ₂.le)
      linarith only [this]
    simpa only [mul_assoc] using mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hD0' hD1a') hD1b') hD2a') hD2b'
  have htail :
      b₀max * (b₀max * B_s0 + q * γ * B_s0) * K +
      β₁ * (β₁ * B_s1 + q * γ₁ * B_s0) * K +
      β₁ * ((q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) * K +
      β₂ * (β₂ * B_s2 + q * γ₂ * B_s0) * K +
      β₂ * ((q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) * K ≤
      ((b₀max * (b₀max * B_s0 + q * γ * B_s0) +
        β₁ * ((β₁ * B_s1 + q * γ₁ * B_s0) + (q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) +
        β₂ * ((β₂ * B_s2 + q * γ₂ * B_s0) + (q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) + 1) *
        (A_max + E_max + 2) ^ 3 + 1) * ‖ζ‖ := by
    have heq :
        ((b₀max * (b₀max * B_s0 + q * γ * B_s0) +
          β₁ * ((β₁ * B_s1 + q * γ₁ * B_s0) + (q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) +
          β₂ * ((β₂ * B_s2 + q * γ₂ * B_s0) + (q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) + 1) *
          (A_max + E_max + 2) ^ 3 + 1) * ‖ζ‖ =
        b₀max * (b₀max * B_s0 + q * γ * B_s0) * K +
        β₁ * (β₁ * B_s1 + q * γ₁ * B_s0) * K +
        β₁ * ((q / η * γ₁) * (b₀max * B_s0 + q * γ * B_s0)) * K +
        β₂ * (β₂ * B_s2 + q * γ₂ * B_s0) * K +
        β₂ * ((q / η * γ₂) * (b₀max * B_s0 + q * γ * B_s0)) * K + K + ‖ζ‖ := by
      dsimp [K]; ring
    linarith only [heq, hK_nn, norm_nonneg ζ]
  exact htri.trans (hsum.trans htail)

/-- Final real-part contradiction step for `endemic_charFun_ne_zero_small_zeta`. -/
private lemma small_zeta_re_contradiction {ζ R_main Qdiff : ℂ}
    {c₀ c₁ c₁_min M_main M_Q C_c₀ i r₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁_min) (hc₁_ge : c₁_min ≤ c₁)
    (hMmain_pos : 0 < M_main) (hMQ_pos : 0 < M_Q) (hCc₀_pos : 0 < C_c₀) (hi : 0 < i)
    (hre_not : 0 ≤ ζ.re) (hζ_lt : ‖ζ‖ < r₀)
    (hr₀_le : r₀ ≤ c₁_min / (4 * M_main))
    (hi_MQ : i ≤ c₁_min / (4 * M_Q))
    (hi_Mmain : i ≤ c₁_min ^ 2 / (16 * M_main * C_c₀ + 1))
    (hi_MQ2 : i ≤ c₁_min / (8 * M_Q + 1))
    (hRmain_le : ‖R_main‖ ≤ M_main) (hQ_diff : ‖Qdiff‖ ≤ M_Q * ‖ζ‖) (hc₀_le : c₀ ≤ C_c₀ * i)
    (heq_split : (c₀ : ℂ) + (c₁ : ℂ) * ζ + ζ ^ 2 * R_main + (i : ℂ) * Qdiff = 0) : False := by
  have hζ_bound : c₁_min * ‖ζ‖ ≤ 2 * c₀ := by
    have h1 : (c₁ : ℂ) * ζ = -((c₀ : ℂ) + ζ ^ 2 * R_main + (i : ℂ) * Qdiff) := by
      linear_combination heq_split
    have h2 : c₁ * ‖ζ‖ ≤ c₀ + ‖ζ‖ ^ 2 * M_main + i * (M_Q * ‖ζ‖) := by
      have hn := congrArg (‖·‖) h1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc₁_pos.trans_le hc₁_ge),
        norm_neg] at hn
      have ht1 := norm_add_le ((c₀ : ℂ) + ζ ^ 2 * R_main) ((i : ℂ) * Qdiff)
      have ht2 := norm_add_le (c₀ : ℂ) (ζ ^ 2 * R_main)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀_pos, norm_mul, norm_pow] at ht2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi] at ht1
      have h3 : ‖ζ‖ ^ 2 * ‖R_main‖ ≤ ‖ζ‖ ^ 2 * M_main :=
        mul_le_mul_of_nonneg_left hRmain_le (sq_nonneg _)
      have h4 : i * ‖Qdiff‖ ≤ i * (M_Q * ‖ζ‖) := mul_le_mul_of_nonneg_left hQ_diff hi.le
      linarith only [hn, ht1, ht2, h3, h4]
    have hr₀_M : ‖ζ‖ * M_main ≤ c₁_min / 4 := by
      have h3 := mul_le_mul_of_nonneg_right (hζ_lt.le.trans hr₀_le) hMmain_pos.le
      have heq : c₁_min / (4 * M_main) * M_main = c₁_min / 4 := by field_simp [hMmain_pos.ne']
      linarith only [h3, heq]
    have hi_MQ' : i * M_Q ≤ c₁_min / 4 := by
      have h3 := mul_le_mul_of_nonneg_right hi_MQ hMQ_pos.le
      have heq : c₁_min / (4 * M_Q) * M_Q = c₁_min / 4 := by field_simp [hMQ_pos.ne']
      linarith only [h3, heq]
    nlinarith only [h2, hc₁_ge, hr₀_M, hi_MQ', norm_nonneg ζ]
  have hre_zero := congrArg Complex.re heq_split
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre_zero
  have hre_R : -(‖ζ‖ ^ 2 * M_main) ≤ (ζ ^ 2 * R_main).re := by
    have h1 : |(ζ ^ 2 * R_main).re| ≤ ‖ζ ^ 2 * R_main‖ := Complex.abs_re_le_norm _
    have h2 : ‖ζ ^ 2 * R_main‖ ≤ ‖ζ‖ ^ 2 * M_main := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left hRmain_le (sq_nonneg _)
    linarith only [h1, h2, neg_abs_le (ζ ^ 2 * R_main).re]
  have hre_Q : -(i * (M_Q * ‖ζ‖)) ≤ i * Qdiff.re := by
    have h1 : |Qdiff.re| ≤ ‖Qdiff‖ := Complex.abs_re_le_norm _
    have h2 : -(M_Q * ‖ζ‖) ≤ Qdiff.re := by linarith only [h1, hQ_diff, neg_abs_le Qdiff.re]
    nlinarith only [h2, hi]
  have hterm1 : ‖ζ‖ ^ 2 * M_main ≤ c₀ / 4 := by
    have h1 : c₁_min ^ 2 * (‖ζ‖ ^ 2 * M_main) ≤ 4 * c₀ ^ 2 * M_main := by
      have hsq : (c₁_min * ‖ζ‖) ^ 2 ≤ (2 * c₀) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc₁_pos.le (norm_nonneg _)) hζ_bound 2
      nlinarith only [hsq, hMmain_pos]
    have h2 : 16 * M_main * c₀ ≤ c₁_min ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hi_Mmain (by positivity : 0 ≤ 16 * M_main * C_c₀ + 1)
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      nlinarith only [h3, hc₀_le, hMmain_pos, hi]
    have h4 : 4 * c₀ ^ 2 * M_main ≤ c₁_min ^ 2 * (c₀ / 4) := by
      have := mul_le_mul_of_nonneg_right h2 (by linarith only [hc₀_pos] : 0 ≤ c₀ / 4)
      linarith only [this]
    exact le_of_mul_le_mul_left (h1.trans h4) (sq_pos_of_pos hc₁_pos)
  have hterm2 : i * (M_Q * ‖ζ‖) ≤ c₀ / 4 := by
    have h3 := mul_le_mul_of_nonneg_right hi_MQ2 (by positivity : 0 ≤ 8 * M_Q + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at h3
    have h4 : 8 * M_Q * i ≤ c₁_min := by linarith only [h3, hi]
    nlinarith only [h4, hζ_bound, hc₁_pos, hMQ_pos, norm_nonneg ζ]
  have hc1re : 0 ≤ c₁ * ζ.re := mul_nonneg (hc₁_pos.le.trans hc₁_ge) hre_not
  rw [Complex.mul_re] at hre_R
  linarith only [hre_zero, hre_R, hre_Q, hterm1, hterm2, hc1re, hc₀_pos]

/-- Case 2 (`‖ζ‖ < r₀`): no unstable roots for sufficiently small `i > 0`. -/
private lemma endemic_charFun_ne_zero_small_zeta (p : Params) (hp : p.Admissible) (hu : p.u = 0)
    (hcond : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ p.D₀ * (p.D₀ + p.q / p.η * p.γ)) :
    ∃ r₀ > 0, ∃ i₂ > 0, ∀ b : ℝ, p.D₀ < b → b ≤ p.D₀ + 1 →
      ∀ i : ℝ, 0 < i → i ≤ i₂ → ({ p with β₀ := b } : Params).G i = p.μ + p.d →
      ∀ ζ : ℂ, ({ p with β₀ := b } : Params).charFun
        (({ p with β₀ := b } : Params).eqS₀ i) (({ p with β₀ := b } : Params).eqS₁ i)
        (({ p with β₀ := b } : Params).eqS₂ i) (({ p with β₀ := b } : Params).eqZ i) i ζ = 0 →
      0 ≤ ζ.re → ‖ζ‖ < r₀ → False := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  let pb (b : ℝ) : Params := { p with β₀ := b }
  have hpb_adm : ∀ b : ℝ, 0 < b → (pb b).Admissible := fun b hb =>
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  let b₀max : ℝ := p.D₀ + 1 + p.q / p.η * p.γ
  have hb₀max_pos : 0 < b₀max := by dsimp [b₀max]; positivity
  let B_s0 : ℝ := p.B / p.μ
  have hBs0_pos : 0 < B_s0 := by dsimp [B_s0]; positivity
  let B_s1 : ℝ := p.q * p.γ₁ * p.B / (p.η * p.μ ^ 2)
  have hBs1_pos : 0 < B_s1 := by dsimp [B_s1]; positivity
  let B_s2 : ℝ := p.q * p.γ₂ * p.B / (p.η * p.μ ^ 2)
  have hBs2_pos : 0 < B_s2 := by dsimp [B_s2]; positivity
  let C_a : ℝ := b₀max + p.β₁ + p.β₂
  have hCa_pos : 0 < C_a := by dsimp [C_a]; positivity
  let C_Q : ℝ :=
    b₀max * (b₀max * B_s0 + p.q * p.γ * B_s0) +
    p.β₁ * ((p.β₁ * B_s1 + p.q * p.γ₁ * B_s0) +
      (p.q / p.η * p.γ₁) * (b₀max * B_s0 + p.q * p.γ * B_s0)) +
    p.β₂ * ((p.β₂ * B_s2 + p.q * p.γ₂ * B_s0) +
      (p.q / p.η * p.γ₂) * (b₀max * B_s0 + p.q * p.γ * B_s0)) + 1
  have hCQ_pos : 0 < C_Q := by dsimp [C_Q]; positivity
  let A_max : ℝ := p.μ + C_a + 1
  have hAmax_pos : 0 < A_max := by dsimp [A_max]; positivity
  let E_max : ℝ := p.η + 1
  have hEmax_pos : 0 < E_max := by dsimp [E_max]; positivity
  let M_main : ℝ := 1 + (3 * A_max + E_max) + (3 * A_max ^ 2 + 3 * A_max * E_max) +
      (A_max ^ 3 + 3 * A_max ^ 2 * E_max) + 1
  have hMmain_pos : 0 < M_main := by dsimp [M_main]; positivity
  let M_Q : ℝ := C_Q * (A_max + E_max + 2) ^ 3 + 1
  have hMQ_pos : 0 < M_Q := by dsimp [M_Q]; positivity
  let c₁_min : ℝ := p.μ ^ 3 * p.η
  have hc₁_pos : 0 < c₁_min := by dsimp [c₁_min]; positivity
  let r₀ : ℝ := min 1 (c₁_min / (4 * M_main))
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  let C_c₀ : ℝ := C_Q * (A_max + E_max + 2) ^ 3 + 1
  have hCc0_pos : 0 < C_c₀ := by dsimp [C_c₀]; positivity
  let i₂ : ℝ := min 1 (min (c₁_min / (4 * M_Q))
      (min (c₁_min ^ 2 / (16 * M_main * C_c₀ + 1)) (c₁_min / (8 * M_Q + 1))))
  have hi₂_pos : 0 < i₂ := by dsimp [i₂]; positivity
  refine ⟨r₀, hr₀_pos, i₂, hi₂_pos, fun b hDb hb1 i hi hii₀ hGi ζ hζ hre_not hζ_big => ?_⟩
  have hi1 : i ≤ 1 := hii₀.trans (min_le_left _ _)
  have hb0 : 0 < b := hD₀_pos.trans hDb
  have hGeq : (pb b).β₀ * (pb b).eqS₀ i + (pb b).β₁ * (pb b).eqS₁ i +
      (pb b).β₂ * (pb b).eqS₂ i = (pb b).μ + (pb b).d := by
    rw [← (pb b).G_eq]; exact hGi
  set a₀ : ℝ := p.μ + b * i + p.γ * (pb b).eqZ i
  set a₁ : ℝ := p.μ + p.β₁ * i
  set a₂ : ℝ := p.μ + p.β₂ * i
  have ha₀_eq : a₀ = p.μ + (pb b).b₀ * i := by
    dsimp [a₀]; unfold Params.b₀ Params.eqZ Params.γ pb; dsimp; field_simp [hη.ne']; ring
  have hb₀_b_pos : 0 < (pb b).b₀ := (pb b).b₀_pos (hpb_adm b hb0)
  have hd₀_b_pos : 0 < p.μ + (pb b).b₀ * i := (pb b).denom_pos (hpb_adm b hb0) hi.le
  have ha₀_ge : p.μ ≤ a₀ := by rw [ha₀_eq]; linarith [mul_pos hb₀_b_pos hi]
  have ha₁_ge : p.μ ≤ a₁ := by dsimp [a₁]; linarith [mul_pos hβ₁ hi]
  have ha₂_ge : p.μ ≤ a₂ := by dsimp [a₂]; linarith [mul_pos hβ₂ hi]
  have ha₀_le : a₀ ≤ p.μ + C_a * i := by
    rw [ha₀_eq]
    have hb₀_le : (pb b).b₀ ≤ C_a := by
      have : (pb b).b₀ = b + p.q / p.η * p.γ := rfl
      dsimp [C_a, b₀max]; linarith
    linarith [mul_le_mul_of_nonneg_right hb₀_le hi.le]
  have ha₁_le : a₁ ≤ p.μ + C_a * i := by
    have hβ₁_le : p.β₁ ≤ C_a := by dsimp [C_a]; linarith
    dsimp [a₁]; linarith [mul_le_mul_of_nonneg_right hβ₁_le hi.le]
  have ha₂_le : a₂ ≤ p.μ + C_a * i := by
    have hβ₂_le : p.β₂ ≤ C_a := by dsimp [C_a]; linarith
    dsimp [a₂]; linarith [mul_le_mul_of_nonneg_right hβ₂_le hi.le]
  have hs0_nn : 0 ≤ (pb b).eqS₀ i := by unfold Params.eqS₀ pb; dsimp; positivity
  have hs0_le : (pb b).eqS₀ i ≤ B_s0 := by
    unfold Params.eqS₀ pb B_s0; dsimp
    exact div_le_div_of_nonneg_left hB.le hμ (by linarith [mul_pos hb₀_b_pos hi])
  have hs1_nn : 0 ≤ (pb b).eqS₁ i := by unfold Params.eqS₁ pb; dsimp; positivity
  have hs1_le : (pb b).eqS₁ i ≤ B_s1 := by
    unfold Params.eqS₁ pb B_s1; dsimp
    have h1 : p.q * p.γ₁ * i * p.B ≤ p.q * p.γ₁ * p.B := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi1 (mul_nonneg hq.le hγ₁.le)) hB.le
      linarith
    have h2a : p.μ * p.μ ≤ (p.μ + p.β₁ * i) * (p.μ + (pb b).b₀ * i) :=
      mul_le_mul (by linarith [mul_pos hβ₁ hi]) (by linarith [mul_pos hb₀_b_pos hi])
        hμ.le (by positivity)
    have h2 : p.η * p.μ ^ 2 ≤ p.η * (p.μ + p.β₁ * i) * (p.μ + (pb b).b₀ * i) := by
      have := mul_le_mul_of_nonneg_left h2a hη.le
      linarith [show p.μ ^ 2 = p.μ * p.μ by ring]
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hs2_nn : 0 ≤ (pb b).eqS₂ i := by unfold Params.eqS₂ pb; dsimp; positivity
  have hs2_le : (pb b).eqS₂ i ≤ B_s2 := by
    unfold Params.eqS₂ pb B_s2; dsimp
    have h1 : p.q * p.γ₂ * i * p.B ≤ p.q * p.γ₂ * p.B := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi1 (mul_nonneg hq.le hγ₂.le)) hB.le
      linarith
    have h2a : p.μ * p.μ ≤ (p.μ + p.β₂ * i) * (p.μ + (pb b).b₀ * i) :=
      mul_le_mul (by linarith [mul_pos hβ₂ hi]) (by linarith [mul_pos hb₀_b_pos hi])
        hμ.le (by positivity)
    have h2 : p.η * p.μ ^ 2 ≤ p.η * (p.μ + p.β₂ * i) * (p.μ + (pb b).b₀ * i) := by
      have := mul_le_mul_of_nonneg_left h2a hη.le
      linarith [show p.μ ^ 2 = p.μ * p.μ by ring]
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hz_nn : 0 ≤ (pb b).eqZ i := by unfold Params.eqZ pb; dsimp; positivity
  have hz_le : (pb b).eqZ i ≤ p.q / p.η := by
    unfold Params.eqZ pb; dsimp
    rw [div_le_div_iff_of_pos_right hη]
    have := mul_le_mul_of_nonneg_left hi1 hq.le
    linarith
  let T_main : ℂ := ζ * (ζ + a₀) * (ζ + a₁) * (ζ + a₂) * (ζ + p.η)
  let Q₀ : ℂ := (b : ℂ) * ((b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) + p.q * p.γ * (pb b).eqS₀ i) *
      (ζ + a₁) * (ζ + a₂)
  let Q₁ : ℂ := (p.β₁ : ℂ) * (((p.β₁ : ℂ) * (pb b).eqS₁ i * (ζ + p.η) -
      p.q * p.γ₁ * (pb b).eqS₀ i) * (ζ + a₀) +
      p.γ₁ * (pb b).eqZ i * ((b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) +
        p.q * p.γ * (pb b).eqS₀ i)) * (ζ + a₂)
  let Q₂ : ℂ := (p.β₂ : ℂ) * (((p.β₂ : ℂ) * (pb b).eqS₂ i * (ζ + p.η) -
      p.q * p.γ₂ * (pb b).eqS₀ i) * (ζ + a₀) +
      p.γ₂ * (pb b).eqZ i * ((b : ℂ) * (pb b).eqS₀ i * (ζ + p.η) +
        p.q * p.γ * (pb b).eqS₀ i)) * (ζ + a₁)
  have hmain_eq : T_main + (i : ℂ) * (Q₀ + Q₁ + Q₂) = 0 := by
    have h1 : T_main + (i : ℂ) * (Q₀ + Q₁ + Q₂) =
        (pb b).charFun ((pb b).eqS₀ i) ((pb b).eqS₁ i) ((pb b).eqS₂ i) ((pb b).eqZ i) i ζ := by
      rw [charFun_u_eq_zero_poly (pb b) hu (z := (pb b).eqZ i) (i := i) hGeq ζ]
      dsimp [T_main, Q₀, Q₁, Q₂, pb, a₀, a₁, a₂, Params.γ]
      ring
    rw [h1, hζ]
  have hζ_le1 : ‖ζ‖ ≤ 1 := hζ_big.le.trans (min_le_left _ _)
  -- Real constant term c₀ = (pb b).charFun ... 0 > 0.
  let q₀_val : ℝ :=
    b * (b * (pb b).eqS₀ i * p.η + p.q * p.γ * (pb b).eqS₀ i) * a₁ * a₂ +
    p.β₁ * ((p.β₁ * (pb b).eqS₁ i * p.η - p.q * p.γ₁ * (pb b).eqS₀ i) * a₀ +
      p.γ₁ * (pb b).eqZ i * (b * (pb b).eqS₀ i * p.η + p.q * p.γ * (pb b).eqS₀ i)) * a₂ +
    p.β₂ * ((p.β₂ * (pb b).eqS₂ i * p.η - p.q * p.γ₂ * (pb b).eqS₀ i) * a₀ +
      p.γ₂ * (pb b).eqZ i * (b * (pb b).eqS₀ i * p.η + p.q * p.γ * (pb b).eqS₀ i)) * a₁
  let c₀ : ℝ := i * q₀_val
  have hc₀_eq : (c₀ : ℂ) = (pb b).charFun ((pb b).eqS₀ i) ((pb b).eqS₁ i)
      ((pb b).eqS₂ i) ((pb b).eqZ i) i 0 := by
    rw [charFun_u_eq_zero_poly (pb b) hu (z := (pb b).eqZ i) (i := i) hGeq 0]
    dsimp [c₀, q₀_val, pb, a₀, a₁, a₂, Params.γ]
    push_cast; ring
  have hc₀_pos : 0 < c₀ := by
    have h := charFun_zero_pos (pb b) (hpb_adm b hb0) hu hDb hcond hi hGi
    rw [← hc₀_eq, Complex.ofReal_re] at h
    exact h
  let c₁ : ℝ := a₀ * a₁ * a₂ * p.η
  have hc₁_ge : c₁_min ≤ c₁ := by
    dsimp [c₁, c₁_min]
    have h1 : p.μ ^ 3 ≤ a₀ * a₁ * a₂ := by
      calc p.μ ^ 3 = p.μ * p.μ * p.μ := by ring
        _ ≤ a₀ * a₁ * a₂ := mul_le_mul (mul_le_mul ha₀_ge ha₁_ge hμ.le (hμ.le.trans ha₀_ge))
              ha₂_ge hμ.le (mul_nonneg (hμ.le.trans ha₀_ge) (hμ.le.trans ha₁_ge))
    exact mul_le_mul_of_nonneg_right h1 hη.le
  -- Decompose T_main = c₁ * ζ + ζ² * R_main.
  let R_main : ℂ := ζ ^ 3 + ((a₀ : ℂ) + a₁ + a₂ + p.η) * ζ ^ 2 +
      ((a₀ : ℂ) * a₁ + a₀ * a₂ + a₁ * a₂ + (a₀ + a₁ + a₂) * p.η) * ζ +
      ((a₀ : ℂ) * a₁ * a₂ + (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) * p.η)
  have hTmain_split : T_main = (c₁ : ℂ) * ζ + ζ ^ 2 * R_main := by
    dsimp [T_main, c₁, R_main]; push_cast; ring
  have hCai_le : C_a * i ≤ C_a := mul_le_of_le_one_right hCa_pos.le hi1
  have ha₀_leA : a₀ ≤ A_max := by dsimp [A_max]; linarith
  have ha₁_leA : a₁ ≤ A_max := by dsimp [A_max]; linarith
  have ha₂_leA : a₂ ≤ A_max := by dsimp [A_max]; linarith
  have hη_leE : p.η ≤ E_max := by dsimp [E_max]; linarith
  have ha₀_nn : 0 ≤ a₀ := hμ.le.trans ha₀_ge
  have ha₁_nn : 0 ≤ a₁ := hμ.le.trans ha₁_ge
  have ha₂_nn : 0 ≤ a₂ := hμ.le.trans ha₂_ge
  have hRmain_le : ‖R_main‖ ≤ M_main :=
    rmain_norm_le hζ_le1 ha₀_nn ha₁_nn ha₂_nn hη hAmax_pos hEmax_pos
      ha₀_leA ha₁_leA ha₂_leA hη_leE
  have hA1 : 1 ≤ A_max := by dsimp [A_max]; linarith
  have hE1 : 1 ≤ E_max := by dsimp [E_max]; linarith
  have hb_le : b ≤ b₀max := by
    have hqηγ : 0 < p.q / p.η * p.γ := by positivity
    have : b₀max = p.D₀ + 1 + p.q / p.η * p.γ := rfl
    linarith only [hb1, hqηγ, this]
  have hQ_diff : ‖Q₀ + Q₁ + Q₂ - (q₀_val : ℂ)‖ ≤ M_Q * ‖ζ‖ :=
    small_zeta_Q_diff_le hζ_le1 hb0 hq hη hγ_pos hγ₁ hγ₂ hβ₁ hβ₂ hb₀max_pos hA1 hE1
      hb_le hη_leE hs0_nn hs0_le hs1_nn hs1_le hs2_nn hs2_le hz_nn hz_le
      ha₀_nn ha₁_nn ha₂_nn ha₀_leA ha₁_leA ha₂_leA
  have hc₀_le : c₀ ≤ C_c₀ * i := by
    have hq0_le : q₀_val ≤ C_c₀ :=
      small_zeta_q0_le hb0 hq hη hγ_pos hγ₁ hγ₂ hβ₁ hβ₂ hb₀max_pos hBs0_pos hBs1_pos hBs2_pos
        hA1 hE1 hb_le hη_leE hs0_nn hs0_le hs1_nn hs1_le hs2_nn hs2_le hz_nn hz_le
        ha₀_nn ha₁_nn ha₂_nn ha₀_leA ha₁_leA ha₂_leA
    calc c₀ = i * q₀_val := rfl
      _ ≤ i * C_c₀ := mul_le_mul_of_nonneg_left hq0_le hi.le
      _ = C_c₀ * i := mul_comm _ _
  -- Now execute the 5-line Re trick!
  have heq_split : (c₀ : ℂ) + (c₁ : ℂ) * ζ + ζ ^ 2 * R_main +
      (i : ℂ) * (Q₀ + Q₁ + Q₂ - (q₀_val : ℂ)) = 0 := by
    have h1 : (c₀ : ℂ) + (c₁ : ℂ) * ζ + ζ ^ 2 * R_main +
        (i : ℂ) * (Q₀ + Q₁ + Q₂ - (q₀_val : ℂ)) = T_main + (i : ℂ) * (Q₀ + Q₁ + Q₂) := by
      rw [hTmain_split]; dsimp [c₀]; push_cast; ring
    rw [h1, hmain_eq]
  exact small_zeta_re_contradiction hc₀_pos hc₁_pos hc₁_ge hMmain_pos hMQ_pos hCc0_pos hi
    hre_not hζ_big (min_le_right _ _)
    (hii₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hii₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hii₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    hRmain_le hQ_diff hc₀_le heq_split


/-- Linear stability of the endemic equilibrium for `b` in a small right neighborhood of `D₀`. -/
private lemma endemic_stable_nbhd_of_D₀ (p : Params) (hp : p.Admissible)
    (hu : p.u = 0)
    (hcond : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ p.D₀ * (p.D₀ + p.q / p.η * p.γ)) :
    ∃ δ > 0, ∀ b : ℝ, p.D₀ < b → b < p.D₀ + δ →
      ∀ s₀ s₁ s₂ z i, ({ p with β₀ := b } : Params).IsEquilibrium s₀ s₁ s₂ z i → 0 < i →
        ({ p with β₀ := b } : Params).IsLinearlyStable s₀ s₁ s₂ z i := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  let pb (b : ℝ) : Params := { p with β₀ := b }
  have hpb_adm : ∀ b : ℝ, 0 < b → (pb b).Admissible := fun b hb =>
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  let Imax : ℝ := p.B * (p.D₀ + 1 + p.q / p.η * (p.γ₁ + p.γ₂)) /
      ((p.μ + p.d) * (p.D₀ + p.q / p.η * p.γ))
  let b₀max : ℝ := p.D₀ + 1 + p.q / p.η * p.γ
  let c_low : ℝ := p.B * (p.q / p.η) *
      (p.β₁ ^ 2 * p.γ₁ / (p.μ * (p.μ + p.β₁ * Imax)) +
       p.β₂ ^ 2 * p.γ₂ / (p.μ * (p.μ + p.β₂ * Imax))) /
      (p.μ + b₀max * Imax)
  obtain ⟨hclow_pos, hi_sq_le⟩ := endemic_i_sq_le p hp hcond
  obtain ⟨r₀, hr₀, i₂, hi₂, hsmall⟩ := endemic_charFun_ne_zero_small_zeta p hp hu hcond
  obtain ⟨i₁, hi₁, hlarge⟩ := endemic_charFun_ne_zero_large_zeta p hp hu r₀ hr₀
  let i₀ : ℝ := min i₁ i₂
  have hi₀ : 0 < i₀ := lt_min hi₁ hi₂
  have hstab_i₀ : ∀ b : ℝ, p.D₀ < b → b ≤ p.D₀ + 1 →
      ∀ i : ℝ, 0 < i → i ≤ i₀ → (pb b).G i = p.μ + p.d →
      (pb b).IsLinearlyStable ((pb b).eqS₀ i) ((pb b).eqS₁ i) ((pb b).eqS₂ i) ((pb b).eqZ i) i := by
    intro b hDb hb1 i hi hii₀ hGi ζ hζ
    by_contra hre_not; push Not at hre_not
    by_cases hζ_big : r₀ ≤ ‖ζ‖
    · exact hlarge b hDb hb1 i hi (hii₀.trans (min_le_left _ _)) hGi ζ hζ hre_not hζ_big
    · exact hsmall b hDb hb1 i hi (hii₀.trans (min_le_right _ _))
        hGi ζ hζ hre_not (not_le.mp hζ_big)
  let δ : ℝ := min 1 (c_low * i₀ ^ 2 * p.μ / p.B)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun b hDb hbδ s₀ s₁ s₂ z i heq hi => ?_⟩
  have hb1 : b ≤ p.D₀ + 1 := by linarith [min_le_left 1 (c_low * i₀ ^ 2 * p.μ / p.B)]
  have hb0 : 0 < b := hD₀_pos.trans hDb
  obtain ⟨i', hi', hGi', _, huniq⟩ := Params.existsUnique_endemicEquilibrium (hpb_adm b hb0) hDb
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq s₀ s₁ s₂ z i heq hi
  have hsq := hi_sq_le b i hDb hb1 hi' hGi'
  have hii₀ : i ≤ i₀ := by
    have h1 : (b - p.D₀) * p.B / p.μ ≤ c_low * i₀ ^ 2 := by
      have h2 : b - p.D₀ ≤ c_low * i₀ ^ 2 * p.μ / p.B := by
        linarith [min_le_right 1 (c_low * i₀ ^ 2 * p.μ / p.B)]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ p.B / p.μ)
      have heq1 : c_low * i₀ ^ 2 * p.μ / p.B * (p.B / p.μ) = c_low * i₀ ^ 2 := by
        field_simp [hB.ne', hμ.ne']
      have heq2 : (b - p.D₀) * (p.B / p.μ) = (b - p.D₀) * p.B / p.μ := by ring
      linarith
    have h2 : i ^ 2 ≤ i₀ ^ 2 := by nlinarith
    nlinarith
  exact hstab_i₀ b hDb hb1 i hi' hii₀ hGi'

/-- Shared norm bound for the `β₁` / `β₂` branches in `endemic_root_norm_bound`. -/
private lemma norm_Q_branch_le_root {ζ : ℂ}
    {βk γk sk s0 z in_ bn q η γ b_hi I_hi A_hi S0_hi Sk_hi Z_hi a0n a_other : ℝ}
    (hβk : 0 < βk) (hγk : 0 < γk) (hq : 0 < q) (hγ : 0 < γ) (hin_pos : 0 < in_)
    (hbhi : 0 < b_hi) (hIhi : 0 < I_hi) (hAhi : 0 < A_hi)
    (hS0 : 0 < S0_hi) (hSk : 0 < Sk_hi) (hZ : 0 < Z_hi)
    (h1 : 1 < ‖ζ‖) (hin_le : in_ ≤ I_hi)
    (hsk_nn : 0 ≤ sk) (hsk_le : sk ≤ Sk_hi) (hs0_nn : 0 ≤ s0) (hs0_le : s0 ≤ S0_hi)
    (hzn_nn : 0 ≤ z) (hzn_le : z ≤ Z_hi)
    (hnη_le : ‖ζ + (η : ℂ)‖ ≤ A_hi * ‖ζ‖) (hn0_le : ‖ζ + (a0n : ℂ)‖ ≤ A_hi * ‖ζ‖)
    (hn_other : ‖ζ + (a_other : ℂ)‖ ≤ A_hi * ‖ζ‖)
    (hQ_inner_le : ‖(bn : ℂ) * s0 * (ζ + η) + q * γ * s0‖ ≤
      (b_hi * S0_hi * A_hi + q * γ * S0_hi) * ‖ζ‖) :
    ‖(βk : ℂ) * in_ * (((βk : ℂ) * sk * (ζ + η) - q * γk * s0) * (ζ + a0n) +
        γk * z * ((bn : ℂ) * s0 * (ζ + η) + q * γ * s0)) * (ζ + a_other)‖ ≤
      I_hi * (βk * ((βk * Sk_hi * A_hi + q * γk * S0_hi) * A_hi +
        γk * Z_hi * (b_hi * S0_hi * A_hi + q * γ * S0_hi)) * A_hi) * ‖ζ‖ ^ 3 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβk, abs_of_pos hin_pos]
  have hζ_sq : ‖ζ‖ ≤ ‖ζ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1.le (norm_nonneg ζ); linarith [sq ‖ζ‖]
  have hA : ‖((βk : ℂ) * sk * (ζ + η) - q * γk * s0) * (ζ + a0n)‖ ≤
      (βk * Sk_hi * A_hi + q * γk * S0_hi) * A_hi * ‖ζ‖ ^ 2 := by
    rw [norm_mul]
    have hA1 : ‖(βk : ℂ) * sk * (ζ + η) - q * γk * s0‖ ≤
        (βk * Sk_hi * A_hi + q * γk * S0_hi) * ‖ζ‖ := by
      calc ‖(βk : ℂ) * sk * (ζ + η) - q * γk * s0‖
          ≤ ‖(βk : ℂ) * sk * (ζ + η)‖ + ‖(q : ℂ) * γk * s0‖ := norm_sub_le _ _
        _ = βk * sk * ‖ζ + (η : ℂ)‖ + q * γk * s0 := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβk,
              abs_of_nonneg hsk_nn, abs_of_pos hq, abs_of_pos hγk, abs_of_nonneg hs0_nn]
        _ ≤ βk * Sk_hi * (A_hi * ‖ζ‖) + q * γk * S0_hi * ‖ζ‖ := by
            have h1a : βk * sk * ‖ζ + (η : ℂ)‖ ≤ βk * Sk_hi * (A_hi * ‖ζ‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsk_le hβk.le) hnη_le (norm_nonneg _)
                (by positivity)
            have h2a : q * γk * s0 ≤ q * γk * S0_hi * ‖ζ‖ :=
              (mul_le_mul_of_nonneg_left hs0_le (by positivity)).trans
                (le_mul_of_one_le_right (by positivity) h1.le)
            linarith
        _ = (βk * Sk_hi * A_hi + q * γk * S0_hi) * ‖ζ‖ := by ring
    have hprod := mul_le_mul hA1 hn0_le (norm_nonneg _) (by positivity)
    linarith [show (βk * Sk_hi * A_hi + q * γk * S0_hi) * ‖ζ‖ * (A_hi * ‖ζ‖) =
      (βk * Sk_hi * A_hi + q * γk * S0_hi) * A_hi * ‖ζ‖ ^ 2 by ring]
  have hB' : ‖(γk : ℂ) * z * ((bn : ℂ) * s0 * (ζ + η) + q * γ * s0)‖ ≤
      γk * Z_hi * (b_hi * S0_hi * A_hi + q * γ * S0_hi) * ‖ζ‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hγk, abs_of_nonneg hzn_nn]
    have hgz : γk * z ≤ γk * Z_hi := mul_le_mul_of_nonneg_left hzn_le hγk.le
    have h1' := mul_le_mul hgz hQ_inner_le (norm_nonneg _) (by positivity)
    have h2' := mul_le_mul_of_nonneg_left hζ_sq
      (by positivity : 0 ≤ γk * Z_hi * (b_hi * S0_hi * A_hi + q * γ * S0_hi))
    linarith
  have hmid := (norm_add_le _ _).trans (add_le_add hA hB')
  have h3 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hin_le hβk.le) hmid
    (norm_nonneg _) (by positivity)) hn_other (norm_nonneg _) (by positivity)
  linarith [show βk * I_hi *
    ((βk * Sk_hi * A_hi + q * γk * S0_hi) * A_hi * ‖ζ‖ ^ 2 +
      γk * Z_hi * (b_hi * S0_hi * A_hi + q * γ * S0_hi) * ‖ζ‖ ^ 2) * (A_hi * ‖ζ‖) =
    I_hi * (βk * ((βk * Sk_hi * A_hi + q * γk * S0_hi) * A_hi +
      γk * Z_hi * (b_hi * S0_hi * A_hi + q * γ * S0_hi)) * A_hi) * ‖ζ‖ ^ 3 by ring]

/-- Uniform norm bound on unstable characteristic roots `ζ` (`Re ζ ≥ 0`) for bounded `(b, i)`. -/
private lemma endemic_root_norm_bound (p : Params) (hp : p.Admissible) (hu : p.u = 0)
    (b_hi I_hi : ℝ) (hbhi : 0 < b_hi) (hIhi : 0 < I_hi) :
    ∃ R : ℝ, ∀ (b i : ℝ) (ζ : ℂ), 0 < b → b ≤ b_hi → 0 < i → i ≤ I_hi →
      ({ p with β₀ := b } : Params).G i = p.μ + p.d →
      ({ p with β₀ := b } : Params).charFun
        (({ p with β₀ := b } : Params).eqS₀ i) (({ p with β₀ := b } : Params).eqS₁ i)
        (({ p with β₀ := b } : Params).eqS₂ i) (({ p with β₀ := b } : Params).eqZ i) i ζ = 0 →
      0 ≤ ζ.re → ‖ζ‖ ≤ R := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  let pb (b : ℝ) : Params := { p with β₀ := b }
  have hpb_adm : ∀ b : ℝ, 0 < b → (pb b).Admissible := fun b hb =>
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  let b₀_hi : ℝ := b_hi + p.q / p.η * p.γ
  have hb₀hi_pos : 0 < b₀_hi := by dsimp [b₀_hi]; positivity
  let A_hi : ℝ := p.μ + (b₀_hi + p.β₁ + p.β₂) * I_hi + p.η + 1
  have hAhi_ge1 : 1 ≤ A_hi := by
    have : 0 ≤ p.μ + (b₀_hi + p.β₁ + p.β₂) * I_hi + p.η := by positivity
    dsimp [A_hi]; linarith
  have hAhi_pos : 0 < A_hi := by linarith
  let S0_hi : ℝ := p.B / p.μ
  have hS0_pos : 0 < S0_hi := by dsimp [S0_hi]; positivity
  let S1_hi : ℝ := p.q * p.γ₁ * I_hi * p.B / (p.η * p.μ ^ 2)
  have hS1_pos : 0 < S1_hi := by dsimp [S1_hi]; positivity
  let S2_hi : ℝ := p.q * p.γ₂ * I_hi * p.B / (p.η * p.μ ^ 2)
  have hS2_pos : 0 < S2_hi := by dsimp [S2_hi]; positivity
  let Z_hi : ℝ := p.q * I_hi / p.η
  have hZ_pos : 0 < Z_hi := by dsimp [Z_hi]; positivity
  let C_R : ℝ := I_hi * (b_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * A_hi ^ 2 +
      p.β₁ * ((p.β₁ * S1_hi * A_hi + p.q * p.γ₁ * S0_hi) * A_hi +
        p.γ₁ * Z_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi)) * A_hi +
      p.β₂ * ((p.β₂ * S2_hi * A_hi + p.q * p.γ₂ * S0_hi) * A_hi +
        p.γ₂ * Z_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi)) * A_hi) + 1
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  refine ⟨max 1 C_R, fun bn in_ ζ hbn_pos hbn_le hin_pos hin_le hGi hζ0 hre => ?_⟩
  by_cases h1 : ‖ζ‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  push Not at h1
  set s0n := (pb bn).eqS₀ in_
  set s1n := (pb bn).eqS₁ in_
  set s2n := (pb bn).eqS₂ in_
  set zn := (pb bn).eqZ in_
  set a0n := p.μ + bn * in_ + p.γ * zn
  set a1n := p.μ + p.β₁ * in_
  set a2n := p.μ + p.β₂ * in_
  have hGeq : (pb bn).β₀ * s0n + (pb bn).β₁ * s1n + (pb bn).β₂ * s2n = p.μ + p.d := by
    rw [← (pb bn).G_eq]; exact hGi
  have hpoly := charFun_u_eq_zero_poly (pb bn) hu (z := zn) (i := in_) hGeq ζ
  rw [hζ0] at hpoly
  have hnorm_ge (r : ℝ) (hr : 0 < r) : ‖ζ‖ ≤ ‖ζ + (r : ℂ)‖ := (norm_add_real_ge hre hr).2
  have hnorm_le (r : ℝ) (hr : 0 ≤ r) (hrA : r + 1 ≤ A_hi) :
      ‖ζ + (r : ℂ)‖ ≤ A_hi * ‖ζ‖ := by
    have h1a : ‖ζ‖ + r ≤ (1 + r) * ‖ζ‖ := by
      have := mul_le_mul_of_nonneg_left h1.le hr; linarith
    have h1b : (1 + r) * ‖ζ‖ ≤ A_hi * ‖ζ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ζ)
    calc ‖ζ + (r : ℂ)‖ ≤ ‖ζ‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ = ‖ζ‖ + r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      _ ≤ (1 + r) * ‖ζ‖ := h1a
      _ ≤ A_hi * ‖ζ‖ := h1b
  have hzn_nn : 0 ≤ zn := by unfold zn Params.eqZ pb; dsimp; positivity
  have hzn_le : zn ≤ Z_hi := by
    unfold zn Z_hi Params.eqZ pb; dsimp; rw [div_le_div_iff_of_pos_right hη]
    exact mul_le_mul_of_nonneg_left hin_le hq.le
  have hb₀n_pos : 0 < (pb bn).b₀ := (pb bn).b₀_pos (hpb_adm bn hbn_pos)
  have hd₀n_pos : 0 < p.μ + (pb bn).b₀ * in_ := (pb bn).denom_pos (hpb_adm bn hbn_pos) hin_pos.le
  have hs0_nn : 0 ≤ s0n := by unfold s0n Params.eqS₀ pb; dsimp; positivity
  have hs0_le : s0n ≤ S0_hi := by
    unfold s0n S0_hi Params.eqS₀ pb; dsimp
    exact div_le_div_of_nonneg_left hB.le hμ (by linarith [mul_pos hb₀n_pos hin_pos])
  have hs1_nn : 0 ≤ s1n := by unfold s1n Params.eqS₁ pb; dsimp; positivity
  have hs1_le : s1n ≤ S1_hi := by
    unfold s1n S1_hi Params.eqS₁ pb; dsimp
    have h2a : p.μ * p.μ ≤ (p.μ + p.β₁ * in_) * (p.μ + (pb bn).b₀ * in_) :=
      mul_le_mul (by linarith [mul_pos hβ₁ hin_pos]) (by linarith [mul_pos hb₀n_pos hin_pos])
        hμ.le (by positivity)
    have h2 : p.η * p.μ ^ 2 ≤ p.η * (p.μ + p.β₁ * in_) * (p.μ + (pb bn).b₀ * in_) := by
      have := mul_le_mul_of_nonneg_left h2a hη.le
      linarith [show p.μ ^ 2 = p.μ * p.μ by ring]
    have h1' : p.q * p.γ₁ * in_ * p.B ≤ p.q * p.γ₁ * I_hi * p.B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hin_le (mul_nonneg hq.le hγ₁.le)) hB.le
    exact div_le_div₀ (by positivity) h1' (by positivity) h2
  have hs2_nn : 0 ≤ s2n := by unfold s2n Params.eqS₂ pb; dsimp; positivity
  have hs2_le : s2n ≤ S2_hi := by
    unfold s2n S2_hi Params.eqS₂ pb; dsimp
    have h2a : p.μ * p.μ ≤ (p.μ + p.β₂ * in_) * (p.μ + (pb bn).b₀ * in_) :=
      mul_le_mul (by linarith [mul_pos hβ₂ hin_pos]) (by linarith [mul_pos hb₀n_pos hin_pos])
        hμ.le (by positivity)
    have h2 : p.η * p.μ ^ 2 ≤ p.η * (p.μ + p.β₂ * in_) * (p.μ + (pb bn).b₀ * in_) := by
      have := mul_le_mul_of_nonneg_left h2a hη.le
      linarith [show p.μ ^ 2 = p.μ * p.μ by ring]
    have h1' : p.q * p.γ₂ * in_ * p.B ≤ p.q * p.γ₂ * I_hi * p.B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hin_le (mul_nonneg hq.le hγ₂.le)) hB.le
    exact div_le_div₀ (by positivity) h1' (by positivity) h2
  have ha0_eq : a0n = p.μ + (pb bn).b₀ * in_ := by
    dsimp [a0n, zn]; unfold Params.b₀ Params.eqZ Params.γ pb; dsimp
    field_simp [hη.ne']; ring
  have ha0_pos : 0 < a0n := by rw [ha0_eq]; exact hd₀n_pos
  have ha1_pos : 0 < a1n := by dsimp [a1n]; positivity
  have ha2_pos : 0 < a2n := by dsimp [a2n]; positivity
  have ha0_le : a0n + 1 ≤ A_hi := by
    rw [ha0_eq]
    have hb₀_le : (pb bn).b₀ ≤ b₀_hi := by
      have : (pb bn).b₀ = bn + p.q / p.η * p.γ := rfl
      dsimp [b₀_hi]; linarith
    have h1' : (pb bn).b₀ * in_ ≤ b₀_hi * I_hi :=
      mul_le_mul hb₀_le hin_le hin_pos.le hb₀hi_pos.le
    have h2 : 0 ≤ (p.β₁ + p.β₂) * I_hi := by positivity
    dsimp [A_hi]; linarith
  have ha1_le : a1n + 1 ≤ A_hi := by
    have h1' : p.β₁ * in_ ≤ p.β₁ * I_hi := mul_le_mul_of_nonneg_left hin_le hβ₁.le
    have h2 : 0 ≤ (b₀_hi + p.β₂) * I_hi := by positivity
    dsimp [a1n, A_hi]; linarith
  have ha2_le : a2n + 1 ≤ A_hi := by
    have h1' : p.β₂ * in_ ≤ p.β₂ * I_hi := mul_le_mul_of_nonneg_left hin_le hβ₂.le
    have h2 : 0 ≤ (b₀_hi + p.β₁) * I_hi := by positivity
    dsimp [a2n, A_hi]; linarith
  have hη_le : p.η + 1 ≤ A_hi := by
    have : 0 ≤ (b₀_hi + p.β₁ + p.β₂) * I_hi := by positivity
    dsimp [A_hi]; linarith
  have hT_ge : ‖ζ‖ ^ 5 ≤ ‖ζ * (ζ + a0n) * (ζ + a1n) * (ζ + a2n) * (ζ + p.η)‖ := by
    simp only [norm_mul]
    have h0 := hnorm_ge a0n ha0_pos
    have h1' := hnorm_ge a1n ha1_pos
    have h2' := hnorm_ge a2n ha2_pos
    have h3' := hnorm_ge p.η hη
    calc ‖ζ‖ ^ 5 = ‖ζ‖ * ‖ζ‖ * ‖ζ‖ * ‖ζ‖ * ‖ζ‖ := by ring
      _ ≤ ‖ζ‖ * ‖ζ + (a0n : ℂ)‖ * ‖ζ + (a1n : ℂ)‖ * ‖ζ + (a2n : ℂ)‖ * ‖ζ + (p.η : ℂ)‖ := by
        have hnnζ := norm_nonneg ζ
        gcongr
  have hn0_le := hnorm_le a0n ha0_pos.le ha0_le
  have hn1_le := hnorm_le a1n ha1_pos.le ha1_le
  have hn2_le := hnorm_le a2n ha2_pos.le ha2_le
  have hnη_le := hnorm_le p.η hη.le hη_le
  have hζ_sq : ‖ζ‖ ≤ ‖ζ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1.le (norm_nonneg ζ)
    linarith [sq ‖ζ‖]
  have hQ_inner_le : ‖(bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n‖ ≤
      (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * ‖ζ‖ := by
    calc ‖(bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n‖
        ≤ ‖(bn : ℂ) * s0n * (ζ + p.η)‖ + ‖(p.q : ℂ) * p.γ * s0n‖ := norm_add_le _ _
      _ = bn * s0n * ‖ζ + (p.η : ℂ)‖ + p.q * p.γ * s0n := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbn_pos,
            abs_of_nonneg hs0_nn, abs_of_pos hq, abs_of_pos hγ_pos]
      _ ≤ b_hi * S0_hi * (A_hi * ‖ζ‖) + p.q * p.γ * S0_hi * ‖ζ‖ := by
          have h1a : bn * s0n ≤ b_hi * S0_hi := mul_le_mul hbn_le hs0_le hs0_nn hbhi.le
          have h1b : bn * s0n * ‖ζ + (p.η : ℂ)‖ ≤ b_hi * S0_hi * (A_hi * ‖ζ‖) :=
            mul_le_mul h1a hnη_le (norm_nonneg _) (by positivity)
          have h2a : p.q * p.γ * s0n ≤ p.q * p.γ * S0_hi :=
            mul_le_mul_of_nonneg_left hs0_le (by positivity)
          have h2b : p.q * p.γ * s0n ≤ p.q * p.γ * S0_hi * ‖ζ‖ :=
            h2a.trans (le_mul_of_one_le_right (by positivity) h1.le)
          linarith
      _ = (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * ‖ζ‖ := by ring
  have hrem_le : ‖(bn : ℂ) * in_ * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n) *
        (ζ + a1n) * (ζ + a2n) +
      (p.β₁ : ℂ) * in_ * (((p.β₁ : ℂ) * s1n * (ζ + p.η) - p.q * p.γ₁ * s0n) * (ζ + a0n) +
        p.γ₁ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a2n) +
      (p.β₂ : ℂ) * in_ * (((p.β₂ : ℂ) * s2n * (ζ + p.η) - p.q * p.γ₂ * s0n) * (ζ + a0n) +
        p.γ₂ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a1n)‖ ≤
      C_R * ‖ζ‖ ^ 3 := by
    have ht0 : ‖(bn : ℂ) * in_ * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n) *
        (ζ + a1n) * (ζ + a2n)‖ ≤
        I_hi * (b_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * A_hi ^ 2) * ‖ζ‖ ^ 3 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbn_pos,
        abs_of_pos hin_pos]
      have hbi : bn * in_ ≤ b_hi * I_hi := mul_le_mul hbn_le hin_le hin_pos.le hbhi.le
      have h12 : ‖ζ + (a1n : ℂ)‖ * ‖ζ + (a2n : ℂ)‖ ≤ A_hi ^ 2 * ‖ζ‖ ^ 2 := by
        have hprod := mul_le_mul hn1_le hn2_le (norm_nonneg _)
          (mul_nonneg hAhi_pos.le (norm_nonneg _))
        linarith [show (A_hi * ‖ζ‖) * (A_hi * ‖ζ‖) = A_hi ^ 2 * ‖ζ‖ ^ 2 by ring]
      have hprod := mul_le_mul (mul_le_mul hbi hQ_inner_le (norm_nonneg _) (by positivity)) h12
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      linarith [show b_hi * I_hi * ((b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * ‖ζ‖) *
        (A_hi ^ 2 * ‖ζ‖ ^ 2) =
        I_hi * (b_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * A_hi ^ 2) * ‖ζ‖ ^ 3 by ring]
    have ht1 : ‖(p.β₁ : ℂ) * in_ * (((p.β₁ : ℂ) * s1n * (ζ + p.η) - p.q * p.γ₁ * s0n) * (ζ + a0n) +
        p.γ₁ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a2n)‖ ≤
        I_hi * (p.β₁ * ((p.β₁ * S1_hi * A_hi + p.q * p.γ₁ * S0_hi) * A_hi +
          p.γ₁ * Z_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi)) * A_hi) * ‖ζ‖ ^ 3 :=
      norm_Q_branch_le_root hβ₁ hγ₁ hq hγ_pos hin_pos hbhi hIhi hAhi_pos hS0_pos hS1_pos hZ_pos
        h1 hin_le hs1_nn hs1_le hs0_nn hs0_le hzn_nn hzn_le hnη_le hn0_le hn2_le hQ_inner_le
    have ht2 : ‖(p.β₂ : ℂ) * in_ * (((p.β₂ : ℂ) * s2n * (ζ + p.η) - p.q * p.γ₂ * s0n) * (ζ + a0n) +
        p.γ₂ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a1n)‖ ≤
        I_hi * (p.β₂ * ((p.β₂ * S2_hi * A_hi + p.q * p.γ₂ * S0_hi) * A_hi +
          p.γ₂ * Z_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi)) * A_hi) * ‖ζ‖ ^ 3 :=
      norm_Q_branch_le_root hβ₂ hγ₂ hq hγ_pos hin_pos hbhi hIhi hAhi_pos hS0_pos hS2_pos hZ_pos
        h1 hin_le hs2_nn hs2_le hs0_nn hs0_le hzn_nn hzn_le hnη_le hn0_le hn1_le hQ_inner_le
    have htri := (norm_add_le
      ((bn : ℂ) * in_ * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n) * (ζ + a1n) * (ζ + a2n) +
       (p.β₁ : ℂ) * in_ * (((p.β₁ : ℂ) * s1n * (ζ + p.η) - p.q * p.γ₁ * s0n) * (ζ + a0n) +
         p.γ₁ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a2n))
      ((p.β₂ : ℂ) * in_ * (((p.β₂ : ℂ) * s2n * (ζ + p.η) - p.q * p.γ₂ * s0n) * (ζ + a0n) +
         p.γ₂ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a1n))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    have h3_nn : 0 ≤ ‖ζ‖ ^ 3 := pow_nonneg (norm_nonneg ζ) 3
    have hCR_eq : C_R * ‖ζ‖ ^ 3 =
        I_hi * (b_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi) * A_hi ^ 2) * ‖ζ‖ ^ 3 +
        I_hi * (p.β₁ * ((p.β₁ * S1_hi * A_hi + p.q * p.γ₁ * S0_hi) * A_hi +
          p.γ₁ * Z_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi)) * A_hi) * ‖ζ‖ ^ 3 +
        I_hi * (p.β₂ * ((p.β₂ * S2_hi * A_hi + p.q * p.γ₂ * S0_hi) * A_hi +
          p.γ₂ * Z_hi * (b_hi * S0_hi * A_hi + p.q * p.γ * S0_hi)) * A_hi) * ‖ζ‖ ^ 3 +
        ‖ζ‖ ^ 3 := by dsimp [C_R]; ring
    linarith
  have heq_norm : ‖ζ * (ζ + a0n) * (ζ + a1n) * (ζ + a2n) * (ζ + p.η)‖ =
      ‖(bn : ℂ) * in_ * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n) *
        (ζ + a1n) * (ζ + a2n) +
      (p.β₁ : ℂ) * in_ * (((p.β₁ : ℂ) * s1n * (ζ + p.η) - p.q * p.γ₁ * s0n) * (ζ + a0n) +
        p.γ₁ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a2n) +
      (p.β₂ : ℂ) * in_ * (((p.β₂ : ℂ) * s2n * (ζ + p.η) - p.q * p.γ₂ * s0n) * (ζ + a0n) +
        p.γ₂ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a1n)‖ := by
    have : ζ * (ζ + a0n) * (ζ + a1n) * (ζ + a2n) * (ζ + p.η) =
        -((bn : ℂ) * in_ * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n) *
          (ζ + a1n) * (ζ + a2n) +
        (p.β₁ : ℂ) * in_ * (((p.β₁ : ℂ) * s1n * (ζ + p.η) - p.q * p.γ₁ * s0n) * (ζ + a0n) +
          p.γ₁ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a2n) +
        (p.β₂ : ℂ) * in_ * (((p.β₂ : ℂ) * s2n * (ζ + p.η) - p.q * p.γ₂ * s0n) * (ζ + a0n) +
          p.γ₂ * zn * ((bn : ℂ) * s0n * (ζ + p.η) + p.q * p.γ * s0n)) * (ζ + a1n)) := by
      dsimp [s0n, s1n, s2n, zn, a0n, a1n, a2n, pb, Params.γ] at hpoly ⊢
      linear_combination -hpoly
    rw [this, norm_neg]
  have hζ_le_CR : ‖ζ‖ ≤ C_R := by
    have h53 : ‖ζ‖ ^ 5 ≤ C_R * ‖ζ‖ ^ 3 := by linarith
    have hsq_pos : 0 < ‖ζ‖ ^ 3 := pow_pos (by linarith) 3
    have h2 : ‖ζ‖ ^ 2 ≤ C_R := by
      have : ‖ζ‖ ^ 2 * ‖ζ‖ ^ 3 ≤ C_R * ‖ζ‖ ^ 3 := by
        linarith [show ‖ζ‖ ^ 5 = ‖ζ‖ ^ 2 * ‖ζ‖ ^ 3 by ring]
      exact le_of_mul_le_mul_right this hsq_pos
    exact hζ_sq.trans h2
  exact hζ_le_CR.trans (le_max_right _ _)

/-- **Linear stability of the endemic equilibrium without delay.** Let the parameters `p` be
admissible (`Params.Admissible`) with no delay, `u = 0`, and suppose
`(q / η) (β₁ γ₁ + β₂ γ₂) ≤ 𝒟₀ (𝒟₀ + (q / η) γ)` with `𝒟₀` the critical death rate
(`Params.D₀`) and `γ = γ₀ + γ₁ + γ₂` (`Params.γ`). Write `p_b` for the parameters `p` with `β₀`
replaced by `b`. Then there is `β₀,max ∈ (𝒟₀, ∞]` such that:

1. for every `b` with `𝒟₀ < b < β₀,max`, every endemic equilibrium of `p_b` (an equilibrium
   `(s₀, s₁, s₂, z, i)` with `i > 0`, `Params.IsEquilibrium`) is linearly stable
   (`Params.IsLinearlyStable`); for such `b` there is exactly one
   (`Params.existsUnique_endemicEquilibrium`);
2. if `β₀,max = b` is finite, then `p_b` has an endemic equilibrium that is not linearly stable.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.5 with condition (1.18),
proved in Section 4. -/
public theorem endemic_isLinearlyStable_of_u_eq_zero (p : Params) (hp : p.Admissible)
    (hu : p.u = 0)
    (hcond : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ p.D₀ * (p.D₀ + p.q / p.η * p.γ)) :
    ∃ βmax : WithTop ℝ, (p.D₀ : WithTop ℝ) < βmax ∧
      (∀ b : ℝ, p.D₀ < b → (b : WithTop ℝ) < βmax →
        ∀ s₀ s₁ s₂ z i, ({ p with β₀ := b } : Params).IsEquilibrium s₀ s₁ s₂ z i → 0 < i →
          ({ p with β₀ := b } : Params).IsLinearlyStable s₀ s₁ s₂ z i) ∧
      (∀ b : ℝ, (b : WithTop ℝ) = βmax →
        ∃ s₀ s₁ s₂ z i, ({ p with β₀ := b } : Params).IsEquilibrium s₀ s₁ s₂ z i ∧ 0 < i ∧
          ¬ ({ p with β₀ := b } : Params).IsLinearlyStable s₀ s₁ s₂ z i) := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hq := hp.q_pos; have hη := hp.η_pos
  have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos
  have hγ_pos : 0 < p.γ := by unfold Params.γ; linarith [hp.γ₀_pos]
  have hD₀_pos : 0 < p.D₀ := by unfold Params.D₀; positivity
  let pb (b : ℝ) : Params := { p with β₀ := b }
  have hpb_adm : ∀ b : ℝ, 0 < b → (pb b).Admissible := fun b hb =>
    ⟨hp.B_pos, hp.μ_pos, hp.d_pos, hp.q_pos, hp.η_pos, hp.γ₀_pos, hp.γ₁_pos, hp.γ₂_pos,
      hb, hp.β₁_pos, hp.β₂_pos, hp.u_nonneg⟩
  have hi_bdd := endemic_i_le_of_le p hp
  have hex_stable_nbhd := endemic_stable_nbhd_of_D₀ p hp hu hcond
  -- Step 2: Define βmax from S = {b > D₀ | pb b has an unstable endemic equilibrium}.
  let S : Set ℝ := {b : ℝ | p.D₀ < b ∧
    ∃ s₀ s₁ s₂ z i, (pb b).IsEquilibrium s₀ s₁ s₂ z i ∧ 0 < i ∧
      ¬ (pb b).IsLinearlyStable s₀ s₁ s₂ z i}
  obtain ⟨δ, hδ_pos, hδ_stab⟩ := hex_stable_nbhd
  have hS_bddBelow : ∀ b ∈ S, p.D₀ + δ ≤ b := by
    intro b ⟨hDb, s₀, s₁, s₂, z, i, heq, hi, hnot⟩
    by_contra hlt; push Not at hlt
    exact hnot (hδ_stab b hDb hlt s₀ s₁ s₂ z i heq hi)
  by_cases hS_ne : S.Nonempty
  · -- Finite βmax = sInf S > D₀.
    let βm : ℝ := sInf S
    have hβm_ge : p.D₀ + δ ≤ βm := le_csInf hS_ne hS_bddBelow
    have hβm_gt : p.D₀ < βm := by linarith
    refine ⟨(βm : WithTop ℝ), WithTop.coe_lt_coe.mpr hβm_gt, ?_, ?_⟩
    · intro b hDb hb_lt s₀ s₁ s₂ z i heq hi
      have hb_lt' : b < βm := WithTop.coe_lt_coe.mp hb_lt
      by_contra hnot
      have hbS : b ∈ S := ⟨hDb, s₀, s₁, s₂, z, i, heq, hi, hnot⟩
      have := csInf_le ⟨p.D₀ + δ, hS_bddBelow⟩ hbS
      linarith
    · intro b hb_eq
      have hb_eq' : b = βm := WithTop.coe_injective hb_eq
      subst hb_eq'
      -- Sequence b_n ∈ S with b_n → βm.
      have hseq : ∀ n : ℕ, ∃ b ∈ S, b < βm + 1 / ((n : ℝ) + 1) := fun n =>
        exists_lt_of_csInf_lt hS_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose b_seq hb_seq_S hb_seq_lt using hseq
      have hb_ge (n : ℕ) : βm ≤ b_seq n := csInf_le ⟨p.D₀ + δ, hS_bddBelow⟩ (hb_seq_S n)
      have hb_tendsto : Tendsto b_seq atTop (𝓝 βm) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hb_ge
          (fun n => (hb_seq_lt n).le)
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h1
      -- Extract endemic i_n and unstable root ζ_n (Re ζ_n ≥ 0) for each b_seq n.
      have hex_iz : ∀ n : ℕ, ∃ i : ℝ, ∃ ζ : ℂ,
          0 < i ∧ (pb (b_seq n)).G i = p.μ + p.d ∧
          (pb (b_seq n)).charFun ((pb (b_seq n)).eqS₀ i) ((pb (b_seq n)).eqS₁ i)
            ((pb (b_seq n)).eqS₂ i) ((pb (b_seq n)).eqZ i) i ζ = 0 ∧
          0 ≤ ζ.re := by
        intro n
        obtain ⟨hDb, s₀, s₁, s₂, z, i, heq, hi, hnot⟩ := hb_seq_S n
        have hb0 : 0 < b_seq n := hD₀_pos.trans hDb
        obtain ⟨i', hi', hGi', _, huniq⟩ :=
          Params.existsUnique_endemicEquilibrium (hpb_adm (b_seq n) hb0) hDb
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq s₀ s₁ s₂ z i heq hi
        unfold Params.IsLinearlyStable at hnot
        push Not at hnot
        obtain ⟨ζ, hζ0, hζre⟩ := hnot
        exact ⟨i, ζ, hi', hGi', hζ0, hζre⟩
      choose i_seq ζ_seq hi_pos hGi_eq hζ_zero hζ_re using hex_iz
      -- Bound i_seq n and ‖ζ_seq n‖ uniformly to apply Bolzano–Weierstrass!
      have hβm_pos : 0 < βm := hD₀_pos.trans hβm_gt
      let I_hi : ℝ := p.B * (βm + 1 + p.q / p.η * (p.γ₁ + p.γ₂)) /
          ((p.μ + p.d) * (p.D₀ + p.q / p.η * p.γ))
      have hIhi_pos : 0 < I_hi := by dsimp [I_hi]; positivity
      have hi_le (n : ℕ) : i_seq n ≤ I_hi :=
        hi_bdd (βm + 1) (b_seq n) (hb_seq_S n).1
          ((hb_seq_lt n).le.trans (by
            have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            linarith))
          (hi_pos n) (hGi_eq n)
      obtain ⟨R_ζ, hRζ⟩ := endemic_root_norm_bound p hp hu (βm + 1) I_hi (by positivity) hIhi_pos
      have hζ_le (n : ℕ) : ‖ζ_seq n‖ ≤ R_ζ :=
        hRζ (b_seq n) (i_seq n) (ζ_seq n) (hD₀_pos.trans (hb_seq_S n).1)
          ((hb_seq_lt n).le.trans (by
            have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            linarith))
          (hi_pos n) (hi_le n) (hGi_eq n) (hζ_zero n) (hζ_re n)
      -- Compactness in ℝ × ℂ: extract convergent subsequence (i_seq (φ k), ζ_seq (φ k)) → (i*, ζ*).
      have hcomp : IsCompact (Icc (0 : ℝ) I_hi ×ˢ Metric.closedBall (0 : ℂ) R_ζ) :=
        isCompact_Icc.prod (isCompact_closedBall 0 R_ζ)
      have hmem (n : ℕ) : (i_seq n, ζ_seq n) ∈ Icc (0 : ℝ) I_hi ×ˢ Metric.closedBall (0 : ℂ) R_ζ :=
        ⟨⟨(hi_pos n).le, hi_le n⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hζ_le n⟩
      obtain ⟨⟨i_lim, ζ_lim⟩, hlim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
        hcomp.tendsto_subseq hmem
      have hi_tendsto : Tendsto (fun k => i_seq (φ k)) atTop (𝓝 i_lim) :=
        (continuous_fst.tendsto _).comp hφ_tendsto
      have hζ_tendsto : Tendsto (fun k => ζ_seq (φ k)) atTop (𝓝 ζ_lim) :=
        (continuous_snd.tendsto _).comp hφ_tendsto
      have hb_sub : Tendsto (fun k => b_seq (φ k)) atTop (𝓝 βm) :=
        hb_tendsto.comp hφ_mono.tendsto_atTop
      have hi_lim_nn : 0 ≤ i_lim := hlim_mem.1.1
      have hζ_lim_re : 0 ≤ ζ_lim.re :=
        ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hζ_tendsto)
          (Eventually.of_forall fun k => hζ_re (φ k))
      -- Pass to the limit in G(i_seq) = μ + d to get G_βm(i_lim) = μ + d, hence i_lim > 0!
      have hG_lim : (pb βm).G i_lim = p.μ + p.d := by
        have hcont_G : Tendsto (fun k => (pb (b_seq (φ k))).G (i_seq (φ k))) atTop
            (𝓝 ((pb βm).G i_lim)) := by
          have hβm_pos : 0 < βm := hD₀_pos.trans hβm_gt
          have hd₀ : p.μ + (βm + p.q / p.η * p.γ) * i_lim ≠ 0 :=
            ((pb βm).denom_pos (hpb_adm βm hβm_pos) hi_lim_nn).ne'
          have hd₁ : p.μ + p.β₁ * i_lim ≠ 0 := by positivity
          have hd₂ : p.μ + p.β₂ * i_lim ≠ 0 := by positivity
          have hca : ContinuousAt (fun x : ℝ × ℝ => (pb x.1).G x.2) (βm, i_lim) := by
            unfold Params.G Params.b₀ pb; dsimp
            have hγ_eq : ∀ b' : ℝ, ({ p with β₀ := b' } : Params).γ = p.γ := fun _ => rfl
            simp only [hγ_eq]
            fun_prop (disch := positivity)
          exact hca.tendsto.comp (hb_sub.prodMk_nhds hi_tendsto)
        exact tendsto_nhds_unique hcont_G (by simp [hGi_eq])
      have hi_lim_pos : 0 < i_lim := by
        rcases eq_or_lt_of_le hi_lim_nn with h0 | hpos
        · exfalso
          rw [← h0] at hG_lim
          have hG0 : (pb βm).G 0 = βm * p.B / p.μ := by unfold Params.G pb; simp
          rw [hG0] at hG_lim
          have : p.D₀ = βm := by unfold Params.D₀; field_simp [hB.ne', hμ.ne'] at hG_lim ⊢; linarith
          linarith
        · exact hpos
      -- Pass to the limit in charFun = 0 to get charFun_βm(ζ_lim) = 0!
      have hchar_lim : (pb βm).charFun ((pb βm).eqS₀ i_lim) ((pb βm).eqS₁ i_lim)
          ((pb βm).eqS₂ i_lim) ((pb βm).eqZ i_lim) i_lim ζ_lim = 0 := by
        have hcont_c : Tendsto (fun k =>
            (pb (b_seq (φ k))).charFun ((pb (b_seq (φ k))).eqS₀ (i_seq (φ k)))
              ((pb (b_seq (φ k))).eqS₁ (i_seq (φ k)))
              ((pb (b_seq (φ k))).eqS₂ (i_seq (φ k)))
              ((pb (b_seq (φ k))).eqZ (i_seq (φ k))) (i_seq (φ k)) (ζ_seq (φ k))) atTop
            (𝓝 ((pb βm).charFun ((pb βm).eqS₀ i_lim) ((pb βm).eqS₁ i_lim)
              ((pb βm).eqS₂ i_lim) ((pb βm).eqZ i_lim) i_lim ζ_lim)) := by
          let F : (ℝ × ℝ) × ℂ → ℂ := fun x =>
            let b' := x.1.1
            let i' := x.1.2
            let ζ' := x.2
            let s₀' := (pb b').eqS₀ i'
            let s₁' := (pb b').eqS₁ i'
            let s₂' := (pb b').eqS₂ i'
            let z' := (pb b').eqZ i'
            let a₀' := p.μ + b' * i' + p.γ * z'
            let a₁' := p.μ + p.β₁ * i'
            let a₂' := p.μ + p.β₂ * i'
            ζ' * (ζ' + a₀') * (ζ' + a₁') * (ζ' + a₂') * (ζ' + p.η) +
              (b' * i' * (b' * s₀' * (ζ' + p.η) + p.q * p.γ * s₀') * (ζ' + a₁') * (ζ' + a₂') +
               p.β₁ * i' * ((p.β₁ * s₁' * (ζ' + p.η) - p.q * p.γ₁ * s₀') * (ζ' + a₀') +
                 p.γ₁ * z' * (b' * s₀' * (ζ' + p.η) + p.q * p.γ * s₀')) * (ζ' + a₂') +
               p.β₂ * i' * ((p.β₂ * s₂' * (ζ' + p.η) - p.q * p.γ₂ * s₀') * (ζ' + a₀') +
                 p.γ₂ * z' * (b' * s₀' * (ζ' + p.η) + p.q * p.γ * s₀')) * (ζ' + a₁'))
          have heq_k : ∀ k,
              (pb (b_seq (φ k))).charFun ((pb (b_seq (φ k))).eqS₀ (i_seq (φ k)))
                ((pb (b_seq (φ k))).eqS₁ (i_seq (φ k)))
                ((pb (b_seq (φ k))).eqS₂ (i_seq (φ k)))
                ((pb (b_seq (φ k))).eqZ (i_seq (φ k))) (i_seq (φ k)) (ζ_seq (φ k)) =
              F ((b_seq (φ k), i_seq (φ k)), ζ_seq (φ k)) := by
            intro k
            exact charFun_u_eq_zero_poly (pb (b_seq (φ k))) hu
              (z := (pb (b_seq (φ k))).eqZ (i_seq (φ k))) (i := i_seq (φ k))
              (by rw [← (pb (b_seq (φ k))).G_eq]; exact hGi_eq (φ k)) (ζ_seq (φ k))
          have heq_lim : (pb βm).charFun ((pb βm).eqS₀ i_lim) ((pb βm).eqS₁ i_lim)
              ((pb βm).eqS₂ i_lim) ((pb βm).eqZ i_lim) i_lim ζ_lim = F ((βm, i_lim), ζ_lim) :=
            charFun_u_eq_zero_poly (pb βm) hu (z := (pb βm).eqZ i_lim) (i := i_lim)
              (by rw [← (pb βm).G_eq]; exact hG_lim) ζ_lim
          rw [heq_lim]
          simp_rw [heq_k]
          have hβm_pos : 0 < βm := hD₀_pos.trans hβm_gt
          have hd₀ : p.μ + (βm + p.q / p.η * p.γ) * i_lim ≠ 0 :=
            ((pb βm).denom_pos (hpb_adm βm hβm_pos) hi_lim_nn).ne'
          have hd₁ : p.μ + p.β₁ * i_lim ≠ 0 := by positivity
          have hd₂ : p.μ + p.β₂ * i_lim ≠ 0 := by positivity
          have hca : ContinuousAt F ((βm, i_lim), ζ_lim) := by
            dsimp only [F]
            unfold Params.eqS₀ Params.eqS₁ Params.eqS₂ Params.eqZ Params.b₀ pb; dsimp
            have hγ_eq : ∀ b' : ℝ, ({ p with β₀ := b' } : Params).γ = p.γ := fun _ => rfl
            simp only [hγ_eq]
            fun_prop (disch := positivity)
          exact hca.tendsto.comp ((hb_sub.prodMk_nhds hi_tendsto).prodMk_nhds hζ_tendsto)
        exact tendsto_nhds_unique hcont_c (by simp [hζ_zero])
      have heq_lim : (pb βm).IsEquilibrium ((pb βm).eqS₀ i_lim) ((pb βm).eqS₁ i_lim)
          ((pb βm).eqS₂ i_lim) ((pb βm).eqZ i_lim) i_lim :=
        ((pb βm).isEquilibrium_iff (hpb_adm βm (hD₀_pos.trans hβm_gt)) hi_lim_nn).mpr
          ⟨rfl, rfl, rfl, rfl, Or.inr hG_lim⟩
      refine ⟨(pb βm).eqS₀ i_lim, (pb βm).eqS₁ i_lim, (pb βm).eqS₂ i_lim, (pb βm).eqZ i_lim,
        i_lim, heq_lim, hi_lim_pos, fun hst => ?_⟩
      linarith [hst ζ_lim hchar_lim]
  · -- S is empty: βmax = ⊤!
    refine ⟨⊤, WithTop.coe_lt_top p.D₀, ?_, fun b hb => by exact (WithTop.coe_ne_top hb).elim⟩
    intro b hDb _ s₀ s₁ s₂ z i heq hi
    by_contra hnot
    exact hS_ne ⟨b, hDb, s₀, s₁, s₂, z, i, heq, hi, hnot⟩

end WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted
