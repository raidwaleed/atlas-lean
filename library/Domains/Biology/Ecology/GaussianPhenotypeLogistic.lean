/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian solutions of a nonlocal logistic population equation -/

@[expose] public section

namespace WantedExt.Biology.GaussianPhenotypeLogisticWanted

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Rewrite `gaussianPDFReal m (Real.toNNReal (1 / v)) y` in terms of `v > 0`. -/
private lemma gaussianPDFReal_eq_inv_sqrt {m v y : ℝ} (hv : 0 < v) :
    gaussianPDFReal m (Real.toNNReal (1 / v)) y =
      Real.sqrt (v / (2 * Real.pi)) * Real.exp (-v * (y - m) ^ 2 / 2) := by
  have h1v : 0 < 1 / v := one_div_pos.mpr hv
  rw [gaussianPDFReal_def]
  have hcoe : ((Real.toNNReal (1 / v) : NNReal) : ℝ) = 1 / v := Real.coe_toNNReal _ h1v.le
  rw [hcoe]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp [hv.ne']
  · congr 1
    field_simp [hv.ne']

/-- Second spatial derivative of a Gaussian slice `y ↦ C * exp (-v * (y - m)^2 / 2)`. -/
private lemma iteratedDeriv_two_gaussian (C m v y : ℝ) :
    iteratedDeriv 2 (fun z ↦ C * Real.exp (-v * (z - m) ^ 2 / 2)) y =
      (v ^ 2 * (y - m) ^ 2 - v) * (C * Real.exp (-v * (y - m) ^ 2 / 2)) := by
  have hd1 : ∀ z : ℝ, HasDerivAt (fun w ↦ C * Real.exp (-v * (w - m) ^ 2 / 2))
      (-v * (z - m) * (C * Real.exp (-v * (z - m) ^ 2 / 2))) z := fun z ↦ by
    have hpoly : HasDerivAt (fun w ↦ -v * (w - m) ^ 2 / 2) (-v * (z - m)) z := by
      have h1 : HasDerivAt (fun w ↦ (w - m) ^ 2) (2 * (z - m)) z := by
        have hsub : HasDerivAt (fun w : ℝ ↦ w - m) 1 z := (hasDerivAt_id z).sub_const m
        exact (hsub.pow 2).congr_deriv (by ring)
      have h2 := (h1.const_mul (-v)).div_const 2
      convert h2 using 1
      ring
    have hexp := (hpoly.exp).const_mul C
    convert hexp using 1
    ring
  have hderiv1 : deriv (fun w ↦ C * Real.exp (-v * (w - m) ^ 2 / 2)) =
      fun z ↦ -v * (z - m) * (C * Real.exp (-v * (z - m) ^ 2 / 2)) :=
    funext fun z ↦ (hd1 z).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
  have hd2 : HasDerivAt (fun z ↦ -v * (z - m) * (C * Real.exp (-v * (z - m) ^ 2 / 2)))
      ((v ^ 2 * (y - m) ^ 2 - v) * (C * Real.exp (-v * (y - m) ^ 2 / 2))) y := by
    have hlin : HasDerivAt (fun z ↦ -v * (z - m)) (-v) y := by
      simpa using ((hasDerivAt_id y).sub_const m).const_mul (-v)
    have hprod := hlin.mul (hd1 y)
    convert hprod using 1
    ring
  exact hd2.deriv

/-- Continuity and right/two-sided derivative of `t ↦ ∫ u in 0..t, f u` on `Ici 0` when `f` is
continuous on `Ici 0`. -/
private lemma continuousOn_and_hasDerivWithinAt_primitive_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (f t) (Ici 0) t := by
  let g : ℝ → ℝ := fun x ↦ f (max x 0)
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hg_eq : ∀ s ∈ Ici (0 : ℝ), (∫ u in (0 : ℝ)..s, g u) = ∫ u in (0 : ℝ)..s, f u := by
    intro s hs
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (Set.mem_Ici.mp hs)] at hu
    simp [g, max_eq_left hu.1]
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hcont_g : Continuous (fun s ↦ ∫ u in (0 : ℝ)..s, g u) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
    exact hcont_g.continuousOn.congr fun s hs ↦ (hg_eq s hs).symm
  · have hgt : g t = f t := by simp [g, max_eq_left (Set.mem_Ici.mp ht)]
    rw [← hgt]
    exact (hg_deriv t).hasDerivWithinAt.congr (fun s hs ↦ (hg_eq s hs).symm) (hg_eq t ht).symm

/-- Derivative of `Real.sqrt` at a positive real number. -/
private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hcont : ContinuousAt (fun y : ℝ ↦ (Real.sqrt y + Real.sqrt x)⁻¹) x :=
    (Real.continuous_sqrt.continuousAt.add continuousAt_const).inv₀ (add_pos hsx hsx).ne'
  have hval : (Real.sqrt x + Real.sqrt x)⁻¹ = 1 / (2 * Real.sqrt x) := by
    rw [one_div]; congr 1; ring
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with y hy_ne hy_pos
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hy_ne
  have hadd : Real.sqrt y + Real.sqrt x ≠ 0 := by positivity
  simp only [slope_def_field]
  field_simp [hne, hadd]
  nlinarith [Real.mul_self_sqrt (Set.mem_Ioi.mp hy_pos).le, Real.mul_self_sqrt hx.le]

/-- Algebraic identity equating the time derivative of the Gaussian ansatz to the PDE RHS. -/
private lemma gaussian_pde_algebra {D γ κ φ y ρt vt mt q e : ℝ}
    (hvt : vt ≠ 0) (hq : q ≠ 0) (hq_2pi : 2 * Real.pi * (q * q) = vt) :
    (((γ - 1 / vt - (mt - φ) ^ 2 - κ * ρt) * ρt * q +
      ρt * (2 * (1 - D * vt ^ 2) / (2 * Real.pi) / (2 * q))) * e +
      ρt * q * (e * ((-(2 * (1 - D * vt ^ 2)) * (y - mt) ^ 2 +
        -vt * (2 * (y - mt) * -(2 / vt * (φ - mt)))) / 2))) =
    D * ((vt ^ 2 * (y - mt) ^ 2 - vt) * (ρt * q * e)) +
      ρt * q * e * (γ - (y - φ) ^ 2 - κ * ρt) := by
  field_simp [hvt, hq]
  linear_combination (ρt * e * (D * vt ^ 2 - 1)) * hq_2pi

/-- Asymptotic limit `P t / Q t → L / κ` for the Bernoulli integral solution
`P t = exp (∫₀ᵗ a)`, `Q t = 1 / ρ₀ + κ ∫₀ᵗ P`, when `a t → L > 0`. -/
private lemma tendsto_bernoulli_ratio {a : ℝ → ℝ} {L κ ρ₀ : ℝ}
    (ha_cont : ContinuousOn a (Ici 0)) (ha_lim : Tendsto a atTop (𝓝 L))
    (hL : 0 < L) (hκ : 0 < κ) (hρ₀ : 0 < ρ₀) :
    let P : ℝ → ℝ := fun t ↦ Real.exp (∫ u in (0 : ℝ)..t, a u)
    let Q : ℝ → ℝ := fun t ↦ 1 / ρ₀ + κ * ∫ u in (0 : ℝ)..t, P u
    Tendsto (fun t ↦ P t / Q t) atTop (𝓝 (L / κ)) := by
  intro P Q
  have hP_pos : ∀ t, 0 < P t := fun t ↦ Real.exp_pos _
  have ha_int : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable a volume 0 t := fun t ht ↦
    (ha_cont.mono (by rw [Set.uIcc_of_le ht]; exact fun _ hx ↦ hx.1)).intervalIntegrable
  obtain ⟨hI_cont, hI_deriv⟩ := continuousOn_and_hasDerivWithinAt_primitive_Ici ha_cont
  have hP_cont : ContinuousOn P (Ici 0) := Real.continuous_exp.comp_continuousOn hI_cont
  have hP_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt P (a t * P t) (Ici 0) t := fun t ht ↦
    ((hI_deriv t ht).exp).congr_deriv (by dsimp only [P]; ring)
  have hQ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < Q t := fun t ht ↦ by
    dsimp only [Q]
    have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..t, P u :=
      intervalIntegral.integral_nonneg ht fun u _ ↦ (hP_pos u).le
    positivity
  -- Show `Q t / P t → κ / L`, then invert
  suffices hinv : Tendsto (fun t ↦ Q t / P t) atTop (𝓝 (κ / L)) by
    have h := hinv.inv₀ (div_ne_zero hκ.ne' hL.ne')
    rw [inv_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hQt : Q t ≠ 0 := (hQ_pos t ht).ne'
    have hPt : P t ≠ 0 := (hP_pos t).ne'
    field_simp [hQt, hPt]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `δ > 0` small enough so that `|κ / (L ± δ) - κ / L| < ε / 2`
  set δ : ℝ := min (L / 2) (ε * L ^ 2 / (4 * κ + 2 * ε * L))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by linarith) (div_pos (by positivity) (by positivity))
  have hδ_half : δ ≤ L / 2 := min_le_left _ _
  have hL_sub : 0 < L - δ := by linarith
  have hL_add : 0 < L + δ := by linarith
  have hδ_bound : κ * δ / (L * (L - δ)) ≤ ε / 2 := by
    have h1 : δ ≤ ε * L ^ 2 / (4 * κ + 2 * ε * L) := min_le_right _ _
    have hden : 0 < 4 * κ + 2 * ε * L := by positivity
    rw [le_div_iff₀ hden] at h1
    rw [div_le_div_iff₀ (mul_pos hL hL_sub) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp ha_lim) δ hδ_pos
  set T₀ : ℝ := max T₁ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right _ _
  have ha_band : ∀ u ≥ T₀, L - δ ≤ a u ∧ a u ≤ L + δ := fun u hu ↦ by
    have h1 := hT₁ u (le_trans (le_max_left _ _) hu)
    rw [Real.dist_eq, abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  -- `P t ≥ P T₀ * exp ((L - δ) * (t - T₀)) → ∞`
  have hP_ge : ∀ t ≥ T₀, P T₀ * Real.exp ((L - δ) * (t - T₀)) ≤ P t := fun t ht ↦ by
    have hsub : (∫ u in (0 : ℝ)..t, a u) =
        (∫ u in (0 : ℝ)..T₀, a u) + ∫ u in T₀..t, a u :=
      (intervalIntegral.integral_add_adjacent_intervals (ha_int T₀ hT₀_nonneg)
        ((ha_cont.mono (by
          rw [Set.uIcc_of_le ht]
          exact fun _ hx ↦ hT₀_nonneg.trans hx.1)).intervalIntegrable)).symm
    dsimp only [P]
    rw [hsub, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hconst : (L - δ) * (t - T₀) = ∫ _u in T₀..t, (L - δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
      ((ha_cont.mono (by
        rw [Set.uIcc_of_le ht]
        exact fun _ hx ↦ hT₀_nonneg.trans hx.1)).intervalIntegrable)
      fun u hu ↦ (ha_band u hu.1).1
  have hP_top : Tendsto P atTop atTop := by
    have hlin : Tendsto (fun t ↦ (L - δ) * (t - T₀)) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -T₀))).const_mul_atTop hL_sub
    have hexp : Tendsto (fun t ↦ P T₀ * Real.exp ((L - δ) * (t - T₀))) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop (hP_pos T₀)
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop T₀ |>.mono fun t ht ↦ hP_ge t ht) hexp
  have hinvP : Tendsto (fun t ↦ (P t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hP_top
  have htail : Tendsto (fun t ↦ (|Q T₀| + κ * P T₀ / (L - δ)) * (P t)⁻¹) atTop (𝓝 0) := by
    simpa using hinvP.const_mul (|Q T₀| + κ * P T₀ / (L - δ))
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by linarith)
  refine ⟨max T₀ T₂, fun t ht ↦ ?_⟩
  have ht0 : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : T₂ ≤ t := le_trans (le_max_right _ _) ht
  -- FTC on `[T₀, t]`: `∫_{T₀}^t a u * P u = P t - P T₀`
  have hP_int_t : IntervalIntegrable P volume T₀ t :=
    (hP_cont.mono (by
      rw [Set.uIcc_of_le ht0]
      exact fun _ hx ↦ hT₀_nonneg.trans hx.1)).intervalIntegrable
  have haP_int_t : IntervalIntegrable (fun u ↦ a u * P u) volume T₀ t :=
    ((ha_cont.mul hP_cont).mono (by
      rw [Set.uIcc_of_le ht0]
      exact fun _ hx ↦ hT₀_nonneg.trans hx.1)).intervalIntegrable
  have hftc : ∫ u in T₀..t, a u * P u = P t - P T₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0
      (hP_cont.mono fun _ hx ↦ hT₀_nonneg.trans hx.1)
      (fun u hu ↦ ?_) haP_int_t
    have hu0 : 0 < u := lt_of_le_of_lt hT₀_nonneg hu.1
    exact (hP_deriv u hu0.le).hasDerivAt (Ici_mem_nhds hu0)
  have hlo_int : (L - δ) * ∫ u in T₀..t, P u ≤ P t - P T₀ := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht0 (hP_int_t.const_mul _) haP_int_t fun u hu ↦
      mul_le_mul_of_nonneg_right (ha_band u hu.1).1 (hP_pos u).le
  have hhi_int : P t - P T₀ ≤ (L + δ) * ∫ u in T₀..t, P u := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht0 haP_int_t (hP_int_t.const_mul _) fun u hu ↦
      mul_le_mul_of_nonneg_right (ha_band u hu.1).2 (hP_pos u).le
  have hQ_split : Q t = Q T₀ + κ * ∫ u in T₀..t, P u := by
    dsimp only [Q]
    have hP0 : IntervalIntegrable P volume 0 T₀ :=
      (hP_cont.mono (by
        rw [Set.uIcc_of_le hT₀_nonneg]
        exact fun _ hx ↦ hx.1)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hP0 hP_int_t]
    ring
  have hPt_pos : 0 < P t := hP_pos t
  have htail_lt : (|Q T₀| + κ * P T₀ / (L - δ)) * (P t)⁻¹ < ε / 2 := by
    have h1 := hT₂ t ht2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hQ_hi : Q t / P t ≤ κ / (L - δ) + |Q T₀| * (P t)⁻¹ := by
    rw [hQ_split, add_div]
    have h1 : Q T₀ / P t ≤ |Q T₀| * (P t)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hPt_pos.le)
    have h2 : κ * (∫ u in T₀..t, P u) / P t ≤ κ / (L - δ) := by
      have hint_le : ∫ u in T₀..t, P u ≤ (P t - P T₀) / (L - δ) :=
        (le_div_iff₀ hL_sub).mpr (by linarith)
      have h3 : κ * (∫ u in T₀..t, P u) ≤ κ * (P t / (L - δ)) := by
        have hPT0 : 0 ≤ P T₀ := (hP_pos T₀).le
        have h4 : (P t - P T₀) / (L - δ) ≤ P t / (L - δ) :=
          div_le_div_of_nonneg_right (by linarith) hL_sub.le
        exact mul_le_mul_of_nonneg_left (hint_le.trans h4) hκ.le
      rw [div_le_iff₀ hPt_pos]
      calc κ * ∫ u in T₀..t, P u ≤ κ * (P t / (L - δ)) := h3
        _ = κ / (L - δ) * P t := by ring
    linarith
  have hQ_lo : κ / (L + δ) - (|Q T₀| + κ * P T₀ / (L - δ)) * (P t)⁻¹ ≤ Q t / P t := by
    rw [hQ_split, add_div]
    have h1 : -(|Q T₀| * (P t)⁻¹) ≤ Q T₀ / P t := by
      rw [div_eq_mul_inv, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) (inv_nonneg.mpr hPt_pos.le)
    have h2 : κ / (L + δ) - κ * P T₀ / (L - δ) * (P t)⁻¹ ≤ κ * (∫ u in T₀..t, P u) / P t := by
      have hint_ge : (P t - P T₀) / (L + δ) ≤ ∫ u in T₀..t, P u :=
        (div_le_iff₀ hL_add).mpr (by linarith)
      have h3 : κ * ((P t - P T₀) / (L + δ)) / P t ≤ κ * (∫ u in T₀..t, P u) / P t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_ge hκ.le) hPt_pos.le
      have h4 : κ / (L + δ) - κ * P T₀ / (L + δ) * (P t)⁻¹ =
          κ * ((P t - P T₀) / (L + δ)) / P t := by
        field_simp [hL_add.ne', hPt_pos.ne']
      have h5 : κ * P T₀ / (L + δ) ≤ κ * P T₀ / (L - δ) :=
        div_le_div_of_nonneg_left (by positivity) hL_sub (by linarith)
      have h6 : κ * P T₀ / (L + δ) * (P t)⁻¹ ≤ κ * P T₀ / (L - δ) * (P t)⁻¹ :=
        mul_le_mul_of_nonneg_right h5 (inv_nonneg.mpr hPt_pos.le)
      linarith
    linarith
  have hdiff_hi : κ / (L - δ) - κ / L ≤ ε / 2 := by
    have : κ / (L - δ) - κ / L = κ * δ / (L * (L - δ)) := by
      field_simp [hL_sub.ne', hL.ne']; ring
    rw [this]; exact hδ_bound
  have hdiff_lo : κ / L - κ / (L + δ) ≤ ε / 2 := by
    have : κ / L - κ / (L + δ) = κ * δ / (L * (L + δ)) := by
      field_simp [hL_add.ne', hL.ne']; ring
    rw [this]
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hL hL_sub)
      (mul_le_mul_of_nonneg_left (by linarith) hL.le)).trans hδ_bound
  have hQ_tail : |Q T₀| * (P t)⁻¹ < ε / 2 := by
    have hnonneg : 0 ≤ κ * P T₀ / (L - δ) * (P t)⁻¹ := by positivity
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Let $D, \gamma, \kappa, \rho_0, \sigma_0 > 0$ and $\varphi, m_0 \in \mathbb R$. On
$t \ge 0$, $y \in \mathbb R$, the phenotype equation

$$
\partial_t n = D\,\partial_y^2 n + n\bigl(\gamma-(y-\varphi)^2-\kappa\rho(t)\bigr),
\qquad \rho(t)=\int_{\mathbb R} n(t,y)\,dy,
$$

has a nonnegative solution with integrable, twice continuously differentiable trait slices and
initial density $n(0,y)=\rho_0\,g_{m_0,\sigma_0^2}(y)$, where $g_{m,s}$ is the normal density
with mean $m$ and variance $s$. At all $t \ge 0$ this solution has
$n(t,y)=\rho(t)\,g_{m(t),1/v(t)}(y)$ and $v(t)>0$. The inverse variance $v$, mean $m$, and mass
$\rho$ have initial values $1/\sigma_0^2$, $m_0$, and $\rho_0$, and obey

$$
v'=2(1-Dv^2),\qquad m'=\frac{2}{v}(\varphi-m),\qquad
\rho'=\bigl(\gamma-1/v-(m-\varphi)^2-\kappa\rho\bigr)\rho.
$$

Time derivatives at zero are right derivatives. As $t\to\infty$, $v\to 1/\sqrt{D}$ and
$m\to\varphi$; if $\gamma>\sqrt{D}$, then $\rho\to(\gamma-\sqrt{D})/\kappa$. The finite-time
equations do not require the sign assumption on $\gamma$, and the mass limit has its own stronger
hypothesis, so positivity of $\gamma$ is retained only to match the stated model.

Source: A. Ardaševa et al., *Evolutionary dynamics of competing phenotype-structured populations
in periodically fluctuating environments*, J. Math. Biol. 80 (2020), 775–807,
<https://doi.org/10.1007/s00285-019-01441-5>, Proposition 1 (Gaussian reduction for competing
populations), as reported for the single-population model by T. Lorenzi, K. J. Painter and C. Villa,
*Phenotype structuring in collective cell migration: a tutorial of mathematical models and methods*,
J. Math. Biol. 90 (2025), article 61, <https://doi.org/10.1007/s00285-025-02223-y>, Eqs. (10)–(12)
and §4.2.2, Eqs. (31)–(33).
The source does not prove the three fixed-$D$ time limits as stated here. -/
theorem exists_gaussian_solution (D γ κ φ ρ₀ σ₀ m₀ : ℝ)
    (hD : 0 < D) (_hγ : 0 < γ) (hκ : 0 < κ) (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    ∃ (n : ℝ → ℝ → ℝ) (v m ρ : ℝ → ℝ),
      (∀ y, n 0 y = ρ₀ * gaussianPDFReal m₀ (Real.toNNReal (σ₀ ^ 2)) y) ∧
      v 0 = 1 / σ₀ ^ 2 ∧ m 0 = m₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        0 < v t ∧ Integrable (n t) ∧ ContDiff ℝ 2 (n t) ∧ ρ t = ∫ y, n t y) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ y : ℝ,
        0 ≤ n t y ∧ n t y = ρ t * gaussianPDFReal (m t) (Real.toNNReal (1 / v t)) y ∧
        HasDerivWithinAt (fun s ↦ n s y)
          (D * iteratedDeriv 2 (n t) y + n t y * (γ - (y - φ) ^ 2 - κ * ρ t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt v (2 * (1 - D * (v t) ^ 2)) (Ici 0) t ∧
        HasDerivWithinAt m (2 / v t * (φ - m t)) (Ici 0) t ∧
        HasDerivWithinAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) (Ici 0) t) ∧
      Tendsto v atTop (𝓝 (1 / Real.sqrt D)) ∧ Tendsto m atTop (𝓝 φ) ∧
      (Real.sqrt D < γ → Tendsto ρ atTop (𝓝 ((γ - Real.sqrt D) / κ))) := by
  set s : ℝ := Real.sqrt D
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  have hs2 : s ^ 2 = D := Real.sq_sqrt hD.le
  set v₀ : ℝ := 1 / σ₀ ^ 2
  have hv₀ : 0 < v₀ := by positivity
  set A : ℝ := 1 + s * v₀
  set B : ℝ := 1 - s * v₀
  have hA : 0 < A := by dsimp only [A]; positivity
  let E : ℝ → ℝ := fun t ↦ A * Real.exp (2 * s * t) + B * Real.exp (-(2 * s * t))
  let F : ℝ → ℝ := fun t ↦ A * Real.exp (2 * s * t) - B * Real.exp (-(2 * s * t))
  have hE_pos : ∀ t ∈ Ici (0 : ℝ), 0 < E t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    have hle : Real.exp (-(2 * s * t)) ≤ Real.exp (2 * s * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos1 : 0 < Real.exp (2 * s * t) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (-(2 * s * t)) := Real.exp_pos _
    dsimp only [E, A, B]
    nlinarith
  have hF_pos : ∀ t ∈ Ici (0 : ℝ), 0 < F t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    have hle : Real.exp (-(2 * s * t)) ≤ Real.exp (2 * s * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos1 : 0 < Real.exp (2 * s * t) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (-(2 * s * t)) := Real.exp_pos _
    have hsv : 0 < s * v₀ := mul_pos hs hv₀
    dsimp only [F, A, B]
    nlinarith
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (2 * s * F t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ A * Real.exp (2 * s * x))
        (A * (Real.exp (2 * s * t) * (2 * s))) t := by
      have hd : HasDerivAt (fun x ↦ 2 * s * x) (2 * s) t :=
        ((hasDerivAt_id t).const_mul (2 * s)).congr_deriv (by ring)
      exact (hd.exp).const_mul A
    have h2 : HasDerivAt (fun x ↦ B * Real.exp (-(2 * s * x)))
        (B * (Real.exp (-(2 * s * t)) * (-(2 * s)))) t := by
      have hd : HasDerivAt (fun x ↦ -(2 * s * x)) (-(2 * s)) t :=
        (((hasDerivAt_id t).const_mul (2 * s)).neg).congr_deriv (by ring)
      exact (hd.exp).const_mul B
    exact (h1.add h2).congr_deriv (by dsimp only [F]; ring)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (2 * s * E t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ A * Real.exp (2 * s * x))
        (A * (Real.exp (2 * s * t) * (2 * s))) t := by
      have hd : HasDerivAt (fun x ↦ 2 * s * x) (2 * s) t :=
        ((hasDerivAt_id t).const_mul (2 * s)).congr_deriv (by ring)
      exact (hd.exp).const_mul A
    have h2 : HasDerivAt (fun x ↦ B * Real.exp (-(2 * s * x)))
        (B * (Real.exp (-(2 * s * t)) * (-(2 * s)))) t := by
      have hd : HasDerivAt (fun x ↦ -(2 * s * x)) (-(2 * s)) t :=
        (((hasDerivAt_id t).const_mul (2 * s)).neg).congr_deriv (by ring)
      exact (hd.exp).const_mul B
    exact (h1.sub h2).congr_deriv (by dsimp only [E]; ring)
  let v : ℝ → ℝ := fun t ↦ (1 / s) * (F t / E t)
  let m : ℝ → ℝ := fun t ↦ φ + (m₀ - φ) * (2 * s * v₀ / F t)
  have hv0 : v 0 = 1 / σ₀ ^ 2 := by
    dsimp only [v, F, E, A, B, v₀]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hs.ne']
    ring
  have hm0 : m 0 = m₀ := by
    dsimp only [m, F, A, B]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hne : (1 + s * v₀) - (1 - s * v₀) ≠ 0 := by linarith [mul_pos hs hv₀]
    field_simp [hne]
    ring
  have hv_pos : ∀ t ∈ Ici (0 : ℝ), 0 < v t := fun t ht ↦ by
    dsimp only [v]
    exact mul_pos (one_div_pos.mpr hs) (div_pos (hF_pos t ht) (hE_pos t ht))
  have hv_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (2 * (1 - D * (v t) ^ 2)) (Ici 0) t := by
    intro t ht
    have hEt : E t ≠ 0 := (hE_pos t ht).ne'
    have hdiv := ((hF_deriv t).div (hE_deriv t) hEt).const_mul (1 / s)
    refine hdiv.hasDerivWithinAt.congr_deriv ?_
    dsimp only [v]
    rw [← hs2]
    field_simp [hs.ne', hEt]
  have hm_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt m (2 / v t * (φ - m t)) (Ici 0) t := by
    intro t ht
    have hFt : F t ≠ 0 := (hF_pos t ht).ne'
    have hEt : E t ≠ 0 := (hE_pos t ht).ne'
    have hvt : v t ≠ 0 := (hv_pos t ht).ne'
    have h1 := (((hasDerivAt_const t (2 * s * v₀)).div (hF_deriv t) hFt).const_mul
      (m₀ - φ)).const_add φ
    refine h1.hasDerivWithinAt.congr_deriv ?_
    dsimp only [m, v]
    field_simp [hs.ne', hFt, hEt, hvt]
    ring
  -- Limits of `v` and `m`
  have hexp_neg4 : Tendsto (fun t ↦ Real.exp (-(4 * s * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 4 * s)))
  have hv_lim : Tendsto v atTop (𝓝 (1 / s)) := by
    have hnum : Tendsto (fun t ↦ A - B * Real.exp (-(4 * s * t))) atTop (𝓝 A) := by
      simpa using tendsto_const_nhds.sub (hexp_neg4.const_mul B)
    have hden : Tendsto (fun t ↦ A + B * Real.exp (-(4 * s * t))) atTop (𝓝 A) := by
      simpa using tendsto_const_nhds.add (hexp_neg4.const_mul B)
    have hrat : Tendsto (fun t ↦ (1 / s) * ((A - B * Real.exp (-(4 * s * t))) /
        (A + B * Real.exp (-(4 * s * t))))) atTop (𝓝 (1 / s)) := by
      simpa [div_self hA.ne'] using (hnum.div hden hA.ne').const_mul (1 / s)
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hEt : E t ≠ 0 := (hE_pos t ht).ne'
    have hepos : (0 : ℝ) < Real.exp (2 * s * t) := Real.exp_pos _
    have hmul : Real.exp (2 * s * t) * Real.exp (-(4 * s * t)) = Real.exp (-(2 * s * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hEfac : E t = Real.exp (2 * s * t) * (A + B * Real.exp (-(4 * s * t))) := by
      dsimp only [E]
      calc A * Real.exp (2 * s * t) + B * Real.exp (-(2 * s * t))
          = A * Real.exp (2 * s * t) + B * (Real.exp (2 * s * t) * Real.exp (-(4 * s * t))) := by
            rw [hmul]
        _ = Real.exp (2 * s * t) * (A + B * Real.exp (-(4 * s * t))) := by ring
    have hFfac : F t = Real.exp (2 * s * t) * (A - B * Real.exp (-(4 * s * t))) := by
      dsimp only [F]
      calc A * Real.exp (2 * s * t) - B * Real.exp (-(2 * s * t))
          = A * Real.exp (2 * s * t) - B * (Real.exp (2 * s * t) * Real.exp (-(4 * s * t))) := by
            rw [hmul]
        _ = Real.exp (2 * s * t) * (A - B * Real.exp (-(4 * s * t))) := by ring
    dsimp only [v]
    rw [hFfac, hEfac, mul_div_mul_left _ _ hepos.ne']
  have hm_lim : Tendsto m atTop (𝓝 φ) := by
    have hF_top : Tendsto F atTop atTop := by
      have h1 : Tendsto (fun t ↦ A * Real.exp (2 * s * t)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp
          (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * s))).const_mul_atTop hA
      have h2 : Tendsto (fun t ↦ -(B * Real.exp (-(2 * s * t)))) atTop (𝓝 0) := by
        have hexp2 : Tendsto (fun t ↦ Real.exp (-(2 * s * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * s)))
        simpa using (hexp2.const_mul B).neg
      simpa [F, sub_eq_add_neg] using h1.atTop_add h2
    have hinvF : Tendsto (fun t ↦ (F t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hF_top
    have hm' : Tendsto (fun t ↦ φ + (m₀ - φ) * (2 * s * v₀ * (F t)⁻¹)) atTop (𝓝 φ) := by
      simpa using tendsto_const_nhds.add ((hinvF.const_mul (2 * s * v₀)).const_mul (m₀ - φ))
    simpa [m, div_eq_mul_inv] using hm'
  -- Define `a`, `P`, `Q`, and `ρ = P / Q`
  let a : ℝ → ℝ := fun t ↦ γ - 1 / v t - (m t - φ) ^ 2
  have hv_cont : ContinuousOn v (Ici 0) := fun t ht ↦ (hv_deriv t ht).continuousWithinAt
  have hm_cont : ContinuousOn m (Ici 0) := fun t ht ↦ (hm_deriv t ht).continuousWithinAt
  have ha_cont : ContinuousOn a (Ici 0) :=
    (continuousOn_const.sub (continuousOn_const.div hv_cont fun t ht ↦ (hv_pos t ht).ne')).sub
      ((hm_cont.sub continuousOn_const).pow 2)
  have ha_lim : Tendsto a atTop (𝓝 (γ - s)) := by
    have h1v : Tendsto (fun t ↦ 1 / v t) atTop (𝓝 s) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div hv_lim (one_div_pos.mpr hs).ne'
      convert h using 1
      rw [one_div_one_div]
    have hm2 : Tendsto (fun t ↦ (m t - φ) ^ 2) atTop (𝓝 0) := by
      have h := (hm_lim.sub (tendsto_const_nhds (x := φ))).pow 2
      convert h using 2
      ring
    have h := ((tendsto_const_nhds (x := γ)).sub h1v).sub hm2
    convert h using 2
    ring
  let P : ℝ → ℝ := fun t ↦ Real.exp (∫ u in (0 : ℝ)..t, a u)
  let Q : ℝ → ℝ := fun t ↦ 1 / ρ₀ + κ * ∫ u in (0 : ℝ)..t, P u
  let ρ : ℝ → ℝ := fun t ↦ P t / Q t
  have hP_pos : ∀ t, 0 < P t := fun t ↦ Real.exp_pos _
  obtain ⟨hI_cont, hI_deriv⟩ := continuousOn_and_hasDerivWithinAt_primitive_Ici ha_cont
  have hP_cont : ContinuousOn P (Ici 0) := Real.continuous_exp.comp_continuousOn hI_cont
  have hP_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt P (a t * P t) (Ici 0) t := fun t ht ↦
    ((hI_deriv t ht).exp).congr_deriv (by dsimp only [P]; ring)
  obtain ⟨_, hIP_deriv⟩ := continuousOn_and_hasDerivWithinAt_primitive_Ici hP_cont
  have hQ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < Q t := fun t ht ↦ by
    dsimp only [Q]
    have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..t, P u :=
      intervalIntegral.integral_nonneg ht fun u _ ↦ (hP_pos u).le
    positivity
  have hQ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Q (κ * P t) (Ici 0) t := fun t ht ↦
    (((hIP_deriv t ht).const_mul κ).const_add (1 / ρ₀)).congr_deriv (by ring)
  have hρ0 : ρ 0 = ρ₀ := by
    simp [ρ, P, Q]
  have hρ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < ρ t := fun t ht ↦
    div_pos (hP_pos t) (hQ_pos t ht)
  have hρ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) (Ici 0) t := by
    intro t ht
    have hQt : Q t ≠ 0 := (hQ_pos t ht).ne'
    have hdiv := (hP_deriv t ht).div (hQ_deriv t ht) hQt
    refine hdiv.congr_deriv ?_
    dsimp only [ρ, a]
    field_simp [hQt]
  have hρ_lim : Real.sqrt D < γ → Tendsto ρ atTop (𝓝 ((γ - Real.sqrt D) / κ)) := fun hlt ↦
    tendsto_bernoulli_ratio ha_cont ha_lim (by linarith) hκ hρ₀
  -- Define `n t y`
  let n : ℝ → ℝ → ℝ := fun t y ↦ ρ t * gaussianPDFReal (m t) (Real.toNNReal (1 / v t)) y
  have hn0 : ∀ y, n 0 y = ρ₀ * gaussianPDFReal m₀ (Real.toNNReal (σ₀ ^ 2)) y := fun y ↦ by
    dsimp only [n]
    rw [hρ0, hm0, hv0, one_div_one_div]
  have hn_eq : ∀ t ∈ Ici (0 : ℝ), ∀ y : ℝ,
      n t y = ρ t * Real.sqrt (v t / (2 * Real.pi)) * Real.exp (-v t * (y - m t) ^ 2 / 2) :=
    fun t ht y ↦ by
      dsimp only [n]
      rw [gaussianPDFReal_eq_inv_sqrt (hv_pos t ht), mul_assoc]
  have hslice : ∀ t ∈ Ici (0 : ℝ),
      0 < v t ∧ Integrable (n t) ∧ ContDiff ℝ 2 (n t) ∧ ρ t = ∫ y, n t y := by
    intro t ht
    have hvt := hv_pos t ht
    have h1v_ne : Real.toNNReal (1 / v t) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]
      exact one_div_pos.mpr hvt
    refine ⟨hvt, ?_, ?_, ?_⟩
    · exact (integrable_gaussianPDFReal (m t) (Real.toNNReal (1 / v t))).const_mul (ρ t)
    · have hfun : n t = fun y ↦
          (ρ t * Real.sqrt (v t / (2 * Real.pi))) * Real.exp (-v t * (y - m t) ^ 2 / 2) :=
        funext fun y ↦ hn_eq t ht y
      rw [hfun]
      exact contDiff_const.mul (Real.contDiff_exp.comp
        (((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const 2)))
    · dsimp only [n]
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one (m t) h1v_ne, mul_one]
  have hpt : ∀ t ∈ Ici (0 : ℝ), ∀ y : ℝ,
      0 ≤ n t y ∧ n t y = ρ t * gaussianPDFReal (m t) (Real.toNNReal (1 / v t)) y ∧
      HasDerivWithinAt (fun r ↦ n r y)
        (D * iteratedDeriv 2 (n t) y + n t y * (γ - (y - φ) ^ 2 - κ * ρ t)) (Ici 0) t := by
    intro t ht y
    refine ⟨mul_nonneg (hρ_pos t ht).le (gaussianPDFReal_nonneg _ _ _), rfl, ?_⟩
    have hvt := hv_pos t ht
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsqrt_deriv : HasDerivWithinAt (fun r ↦ Real.sqrt (v r / (2 * Real.pi)))
        ((2 * (1 - D * (v t) ^ 2) / (2 * Real.pi)) /
          (2 * Real.sqrt (v t / (2 * Real.pi)))) (Ici 0) t := by
      have h := (hasDerivAt_sqrt_pos (div_pos hvt h2pi)).comp_hasDerivWithinAt t
        ((hv_deriv t ht).div_const (2 * Real.pi))
      exact h.congr_deriv (by ring)
    have hexp_arg_deriv : HasDerivWithinAt (fun r ↦ -v r * (y - m r) ^ 2 / 2)
        ((-(2 * (1 - D * (v t) ^ 2)) * (y - m t) ^ 2 +
          (-v t) * (2 * (y - m t) * -(2 / v t * (φ - m t)))) / 2) (Ici 0) t := by
      have h1 : HasDerivWithinAt (fun r ↦ -v r) (-(2 * (1 - D * (v t) ^ 2))) (Ici 0) t :=
        (hv_deriv t ht).neg
      have h2 : HasDerivWithinAt (fun r ↦ (y - m r) ^ 2)
          (2 * (y - m t) * -(2 / v t * (φ - m t))) (Ici 0) t := by
        have hsub : HasDerivWithinAt (fun r ↦ y - m r) (-(2 / v t * (φ - m t))) (Ici 0) t :=
          ((hasDerivWithinAt_const t (Ici 0) y).sub (hm_deriv t ht)).congr_deriv (by ring)
        exact (hsub.pow 2).congr_deriv (by ring)
      exact (h1.mul h2).div_const 2
    have hexp_deriv : HasDerivWithinAt (fun r ↦ Real.exp (-v r * (y - m r) ^ 2 / 2))
        (Real.exp (-v t * (y - m t) ^ 2 / 2) *
          ((-(2 * (1 - D * (v t) ^ 2)) * (y - m t) ^ 2 +
            (-v t) * (2 * (y - m t) * -(2 / v t * (φ - m t)))) / 2)) (Ici 0) t :=
      hexp_arg_deriv.exp
    have hprod_deriv := ((hρ_deriv t ht).mul hsqrt_deriv).mul hexp_deriv
    have hcongr : HasDerivWithinAt (fun r ↦ n r y) _ (Ici 0) t :=
      hprod_deriv.congr (fun r hr ↦ hn_eq r hr y) (hn_eq t ht y)
    refine hcongr.congr_deriv ?_
    have hfun : n t = fun z ↦
        (ρ t * Real.sqrt (v t / (2 * Real.pi))) * Real.exp (-v t * (z - m t) ^ 2 / 2) :=
      funext fun z ↦ hn_eq t ht z
    rw [hfun, iteratedDeriv_two_gaussian]
    have hq_pos : 0 < Real.sqrt (v t / (2 * Real.pi)) := Real.sqrt_pos.mpr (div_pos hvt h2pi)
    have hq_sq : Real.sqrt (v t / (2 * Real.pi)) * Real.sqrt (v t / (2 * Real.pi)) =
        v t / (2 * Real.pi) := Real.mul_self_sqrt (div_pos hvt h2pi).le
    have hq_2pi : 2 * Real.pi *
        (Real.sqrt (v t / (2 * Real.pi)) * Real.sqrt (v t / (2 * Real.pi))) = v t := by
      rw [hq_sq]
      field_simp [h2pi.ne']
    dsimp only [Pi.mul_apply]
    exact gaussian_pde_algebra hvt.ne' hq_pos.ne' hq_2pi
  exact ⟨n, v, m, ρ, hn0, hv0, hm0, hρ0, hslice, hpt,
    fun t ht ↦ ⟨hv_deriv t ht, hm_deriv t ht, hρ_deriv t ht⟩, hv_lim, hm_lim, hρ_lim⟩

end WantedExt.Biology.GaussianPhenotypeLogisticWanted
