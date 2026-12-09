/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extinction threshold of the leukaemic stem cell model

Proof of Proposition 5.5 of Doumic-Jauffret, Kim and Perthame (arXiv:0909.0637):
1. `zeroGloballyAttractive_of_reproductionNumber_le_one`: for `ℛ ≤ 1`, the adjoint Lyapunov
   functional `V(t) = A(t) + ∫₀¹ φ(x) Ω(x, t) dx` (with `φ(1) = 0`, `φ(0) = ℛ ≤ 1`, `φ < 1`
   on `(0, 1]`, and `ρd φ' + (b - α(x, 0)) φ = -α(x, 0)`) satisfies `V'(t) ≤ 0` and forces
   `A(t) → 0` and `∫₀¹ Ω(x, t) dx → 0` as `t → ∞`.
2. `not_zeroStable_of_one_lt_reproductionNumber`: for `ℛ > 1`, Tonelli's delayed
   characteristic approximation + Cantor diagonalization constructs global nonnegative
   solutions from arbitrarily small matched initial data, and the positive adjoint
   eigenfunctional for the principal eigenvalue `λ > 0` grows exponentially while the total
   population stays below a small threshold `ε > 0`, refuting `ZeroStable`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

/-! ### Part 1: Characteristic formula and adjoint derivative identity -/

private lemma hasDerivAt_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => ∫ s in a..y, g s) (g x) x := by
  have hint : ∀ y ∈ Icc a b, IntervalIntegrable g volume a y := fun y hy =>
    (hg.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
  have hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hcont : ContinuousAt g x := hg.continuousAt (Icc_mem_nhds hx.1 hx.2)
  exact integral_hasDerivAt_right (hint x ⟨le_of_lt hx.1, le_of_lt hx.2⟩) hmeas hcont

private lemma char_formula (M : Model) {A : ℝ → ℝ} {Ω : ℝ → ℝ → ℝ} (hsol : M.IsSolution A Ω)
    {x₀ t₀ s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (ht : ∀ s ∈ Icc s₁ s₂, 0 < t₀ + s)
    (hx : ∀ s ∈ Icc s₁ s₂, x₀ + M.ρd * s ∈ Icc (0 : ℝ) 1) :
    Ω (x₀ + M.ρd * s₂) (t₀ + s₂) =
      Ω (x₀ + M.ρd * s₁) (t₀ + s₁) *
        Real.exp (∫ u in s₁..s₂, (M.b - M.α (x₀ + M.ρd * u) (A (t₀ + u)))) := by
  let g : ℝ → ℝ := fun u => M.b - M.α (x₀ + M.ρd * u) (A (t₀ + u))
  have hg_cont : ContinuousOn g (Icc s₁ s₂) := by
    refine continuousOn_const.sub ?_
    have hmap : ContinuousOn (fun u => (x₀ + M.ρd * u, A (t₀ + u))) (Icc s₁ s₂) :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
        (hsol.continuousOn_quiescent.comp (continuousOn_const.add continuousOn_id)
          fun u hu => le_of_lt (ht u hu))
    exact M.α_continuousOn.comp hmap fun u hu =>
      ⟨hx u hu, hsol.quiescent_nonneg _ (le_of_lt (ht u hu))⟩
  let V : ℝ → ℝ := fun s => ∫ u in s₁..s, g u
  have hV_cont : ContinuousOn V (Icc s₁ s₂) := by
    exact (intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hs]; exact hg_cont.integrableOn_Icc)).mono (by rw [uIcc_of_le hs])
  let φ : ℝ → ℝ := fun s => Ω (x₀ + M.ρd * s) (t₀ + s) * Real.exp (-V s)
  have hΩ_cont : ContinuousOn (fun s => Ω (x₀ + M.ρd * s) (t₀ + s)) (Icc s₁ s₂) := by
    have hmap : ContinuousOn (fun s => (x₀ + M.ρd * s, t₀ + s)) (Icc s₁ s₂) :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
        (continuousOn_const.add continuousOn_id)
    exact hsol.continuousOn_proliferating.comp hmap fun s hs_mem =>
      ⟨hx s hs_mem, le_of_lt (ht s hs_mem)⟩
  have hφ_cont : ContinuousOn φ (Icc s₁ s₂) :=
    hΩ_cont.mul (Real.continuous_exp.comp_continuousOn hV_cont.neg)
  have hφ_deriv : ∀ s ∈ Ioo s₁ s₂, HasDerivAt φ 0 s := by
    intro s hs_oo
    have hs_cc : s ∈ Icc s₁ s₂ := Ioo_subset_Icc_self hs_oo
    have hxs_oo : x₀ + M.ρd * s ∈ Ioo (0 : ℝ) 1 := by
      have hρ := M.ρd_pos
      have hlo := (hx s₁ ⟨le_rfl, hs⟩).1
      have hhi := (hx s₂ ⟨hs, le_rfl⟩).2
      exact ⟨by nlinarith [hs_oo.1], by nlinarith [hs_oo.2]⟩
    have hΩ_d : HasDerivAt (fun u => Ω (x₀ + M.ρd * u) (t₀ + u))
        (g s * Ω (x₀ + M.ρd * s) (t₀ + s)) s := by
      have htr := hsol.transport (t₀ + s) (ht s hs_cc) (x₀ + M.ρd * s) hxs_oo
      have hcomp := (show HasDerivAt (fun r => Ω (x₀ + M.ρd * s + M.ρd * r) (t₀ + s + r))
          (g s * Ω (x₀ + M.ρd * s) (t₀ + s)) (s - s) by rwa [sub_self]).comp_sub_const s
      have hfun : (fun u => Ω (x₀ + M.ρd * s + M.ρd * (u - s)) (t₀ + s + (u - s))) =
          fun u => Ω (x₀ + M.ρd * u) (t₀ + u) := by
        funext u; congr 1 <;> ring
      rwa [hfun] at hcomp
    have hV_d : HasDerivAt V (g s) s := hasDerivAt_primitive_Icc hs hg_cont hs_oo
    have hexp_d : HasDerivAt (fun u => Real.exp (-V u)) (-(g s) * Real.exp (-V s)) s := by
      simpa [mul_comm] using (hV_d.neg).exp
    have hmul := hΩ_d.mul hexp_d
    convert hmul using 1
    ring
  have hconst : φ s₂ = φ s₁ := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · have := exists_hasDerivAt_eq_slope φ (fun _ => 0) hlt hφ_cont hφ_deriv
      obtain ⟨c, _, hc⟩ := this
      have hne : s₂ - s₁ ≠ 0 := by linarith
      rw [eq_div_iff hne] at hc
      linarith
  have hV1 : V s₁ = 0 := by simp [V]
  dsimp only [φ] at hconst
  rw [hV1, neg_zero, Real.exp_zero, mul_one] at hconst
  have hmul := congr_arg (fun z => z * Real.exp (V s₂)) hconst
  simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Boundary-to-interior characteristic formula for `x < M.ρd * t`. -/
private lemma char_from_boundary (M : Model) {A : ℝ → ℝ} {Ω : ℝ → ℝ → ℝ} (hsol : M.IsSolution A Ω)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (_ht : 0 < t) (hxt : x < M.ρd * t) :
    Ω x t = Ω 0 (t - x / M.ρd) *
      Real.exp (∫ u in (0 : ℝ)..(x / M.ρd),
        (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) := by
  have hρ : 0 < M.ρd := M.ρd_pos
  have hτ : 0 < t - x / M.ρd := by
    have : x / M.ρd < t := (div_lt_iff₀ hρ).mpr (by linarith [hxt])
    linarith
  have hcf := char_formula M hsol (x₀ := 0) (t₀ := t - x / M.ρd) (s₁ := 0) (s₂ := x / M.ρd)
    (div_nonneg hx.1 (le_of_lt hρ))
    (fun s hs => by linarith [hs.1])
    (fun s hs => ⟨by nlinarith [hs.1], by
      have : M.ρd * s ≤ x := by
        have := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hρ)
        rwa [mul_div_cancel₀ _ (ne_of_gt hρ)] at this
      linarith [hx.2]⟩)
  have hx_eq : 0 + M.ρd * (x / M.ρd) = x := by
    rw [zero_add, mul_div_cancel₀ _ (ne_of_gt hρ)]
  have ht_eq : t - x / M.ρd + x / M.ρd = t := by ring
  simpa [hx_eq, ht_eq] using hcf

private lemma abs_integral_le_const_mul {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ C) : |∫ x in a..b, f x| ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (f := f) (fun x hx => by
      rw [Real.norm_eq_abs]; rw [uIoc_of_le hab] at hx; exact hf x (Ioc_subset_Icc_self hx))
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

set_option maxHeartbeats 400000 in
-- Large epsilon-delta decomposition in the weighted integral derivative along characteristics.
/-- Derivative of `I(t) = ∫₀¹ φ(x) Ω(x, t) dx` for any `C¹` weight `φ` with `φ 1 = 0`. -/
private lemma hasDerivAt_weighted_integral (M : Model) {A : ℝ → ℝ} {Ω : ℝ → ℝ → ℝ}
    (hsol : M.IsSolution A Ω) {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ'_cont : ContinuousOn φ' (Icc 0 1))
    (hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x) (hφ1 : φ 1 = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, φ x * Ω x s)
      (M.ρd * φ 0 * Ω 0 t +
        ∫ x in (0 : ℝ)..1, (M.ρd * φ' x + (M.b - M.α x (A t)) * φ x) * Ω x t) t := by
  have hρ : 0 < M.ρd := M.ρd_pos
  let G : ℝ × ℝ → ℝ := fun p =>
    (M.ρd * φ' p.1 + (M.b - M.α p.1 (A p.2)) * φ p.1) * Ω p.1 p.2
  have hG_cont : ContinuousOn G (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) := by
    have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      continuousOn_fst
    have hsnd : ContinuousOn (fun p : ℝ × ℝ => p.2) (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      continuousOn_snd
    have hA_cont : ContinuousOn (fun p : ℝ × ℝ => A p.2) (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      hsol.continuousOn_quiescent.comp hsnd fun p hp => show (0 : ℝ) ≤ p.2 by linarith [hp.2.1]
    have hα_cont : ContinuousOn (fun p : ℝ × ℝ => M.α p.1 (A p.2))
        (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      M.α_continuousOn.comp (hfst.prodMk hA_cont) fun p hp =>
        ⟨hp.1, hsol.quiescent_nonneg _ (by linarith [hp.2.1])⟩
    have hΩ_cont : ContinuousOn (fun p : ℝ × ℝ => Ω p.1 p.2)
        (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      hsol.continuousOn_proliferating.comp continuousOn_id fun p hp =>
        ⟨hp.1, show (0 : ℝ) ≤ p.2 by linarith [hp.2.1]⟩
    have hφ1_c : ContinuousOn (fun p : ℝ × ℝ => φ p.1) (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      hφ_cont.comp hfst fun p hp => hp.1
    have hφ'1_c : ContinuousOn (fun p : ℝ × ℝ => φ' p.1) (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
      hφ'_cont.comp hfst fun p hp => hp.1
    exact ((continuousOn_const.mul hφ'1_c).add
      ((continuousOn_const.sub hα_cont).mul hφ1_c)).mul hΩ_cont
  let F : ℝ × ℝ → ℝ := fun p => φ p.1 * Ω p.1 p.2
  have hF_cont : ContinuousOn F (Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)) :=
    (hφ_cont.comp (continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Icc (t / 2) (3 * t / 2)))
        fun p hp => hp.1).mul
      (hsol.continuousOn_proliferating.comp continuousOn_id fun p hp =>
        ⟨hp.1, show (0 : ℝ) ≤ p.2 by linarith [hp.2.1]⟩)
  -- Along characteristics, d/du [φ(y + ρd u) Ω(y + ρd u, s + u)] = G(y + ρd u, s + u).
  have hchar_mvt : ∀ s y h : ℝ, s ∈ Icc (t / 2) (3 * t / 2) → s + h ∈ Icc (t / 2) (3 * t / 2) →
      0 < h → 0 ≤ y → y + M.ρd * h ≤ 1 →
      ∃ u ∈ Ioo (0 : ℝ) h,
        F (y + M.ρd * h, s + h) - F (y, s) = h * G (y + M.ρd * u, s + u) := by
    intro s y h hs hs' hh hy0 hy1
    have hf_cont : ContinuousOn (fun u => F (y + M.ρd * u, s + u)) (Icc 0 h) :=
      hF_cont.comp ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
        (continuousOn_const.add continuousOn_id)) fun u hu =>
        ⟨⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩,
          ⟨by linarith [hs.1, hu.1], by linarith [hs'.2, hu.2]⟩⟩
    have hf_deriv : ∀ u ∈ Ioo (0 : ℝ) h,
        HasDerivAt (fun r => F (y + M.ρd * r, s + r)) (G (y + M.ρd * u, s + u)) u := by
      intro u hu
      have hxu : y + M.ρd * u ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have hsu : 0 < s + u := by linarith [hs.1, hu.1]
      have hφu : HasDerivAt (fun r => φ (y + M.ρd * r)) (φ' (y + M.ρd * u) * M.ρd) u := by
        have hlin : HasDerivAt (fun r : ℝ => y + M.ρd * r) M.ρd u := by
          simpa using ((hasDerivAt_id u).const_mul M.ρd).const_add y
        exact (hφ_deriv _ hxu).comp u hlin
      have hΩu : HasDerivAt (fun r => Ω (y + M.ρd * r) (s + r))
          ((M.b - M.α (y + M.ρd * u) (A (s + u))) * Ω (y + M.ρd * u) (s + u)) u := by
        have htr := hsol.transport (s + u) hsu (y + M.ρd * u) hxu
        have hcomp := (show HasDerivAt (fun r => Ω (y + M.ρd * u + M.ρd * r) (s + u + r))
            ((M.b - M.α (y + M.ρd * u) (A (s + u))) * Ω (y + M.ρd * u) (s + u)) (u - u) by
          rwa [sub_self]).comp_sub_const u
        have hfun : (fun r => Ω (y + M.ρd * u + M.ρd * (r - u)) (s + u + (r - u))) =
            fun r => Ω (y + M.ρd * r) (s + r) := by
          funext r; congr 1 <;> ring
        rwa [hfun] at hcomp
      have hmul := hφu.mul hΩu
      convert hmul using 1
      dsimp only [G]
      ring
    obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => F (y + M.ρd * r, s + r))
      (fun u => G (y + M.ρd * u, s + u)) hh hf_cont hf_deriv
    refine ⟨u, hu, ?_⟩
    simp only [mul_zero, add_zero, sub_zero] at hslope
    rw [eq_div_iff (ne_of_gt hh)] at hslope
    linarith
  -- Uniform continuity of F and G on the compact rectangle K = [0, 1] × [t/2, 3t/2].
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (t / 2) (3 * t / 2)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_uc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont
  have hG_uc : UniformContinuousOn G K := hK_comp.uniformContinuousOn_of_continuous hG_cont
  obtain ⟨M_G, hM_G⟩ := hK_comp.exists_bound_of_continuousOn hG_cont
  -- Prove HasDerivAt via Metric.tendsto_nhds on slope.
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose δ_uc > 0 so |p - q| < δ_uc on K gives |F p - F q| < ε/(6ρd) and |G p - G q| < ε/6.
  have hεF : 0 < ε / (6 * M.ρd) := by positivity
  have hεG : 0 < ε / 6 := by positivity
  obtain ⟨δF, hδF_pos, hδF⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (ε / (6 * M.ρd)) hεF
  obtain ⟨δG, hδG_pos, hδG⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (ε / 6) hεG
  set δ : ℝ := min (min (t / 2) (1 / (2 * M.ρd)))
    (min (min (δF / (M.ρd + 2)) (δG / (M.ρd + 2))) (ε / (6 * M.ρd * (max M_G 0 + 1))))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
    self_mem_nhdsWithin] with h hball hne
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hball
  have hh_ne : h ≠ 0 := hne
  -- Helper: estimate |(I(s + d) - I(s)) / d - L| for 0 < d < δ with s, s + d ∈ [t/2, 3t/2].
  have hest : ∀ s d : ℝ, 0 < d → d < δ →
      s ∈ Icc (t / 2) (3 * t / 2) → s + d ∈ Icc (t / 2) (3 * t / 2) → |s - t| ≤ d →
      |((∫ x in (0 : ℝ)..1, F (x, s + d)) - ∫ x in (0 : ℝ)..1, F (x, s)) / d -
        (M.ρd * F (0, t) + ∫ x in (0 : ℝ)..1, G (x, t))| < ε := by
    intro s d hd hd_lt hs hs' hst
    have hd_half : M.ρd * d < 1 / 2 := by
      have : d < 1 / (2 * M.ρd) :=
        lt_of_lt_of_le hd_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M.ρd)).mp this
      linarith
    have hρd_pos : 0 < M.ρd * d := mul_pos hρ hd
    have h1sub : 0 ≤ 1 - M.ρd * d := by linarith
    have hF_int_sd : IntervalIntegrable (fun x => F (x, s + d)) volume 0 1 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, hs'⟩).intervalIntegrable_of_Icc zero_le_one
    have hF_int_s : IntervalIntegrable (fun x => F (x, s)) volume 0 1 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, hs⟩).intervalIntegrable_of_Icc zero_le_one
    have hG_int_t : IntervalIntegrable (fun x => G (x, t)) volume 0 1 :=
      (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, ⟨by linarith, by linarith⟩⟩).intervalIntegrable_of_Icc zero_le_one
    -- Split ∫₀¹ F(x, s + d) = ∫₀^{ρd d} + ∫_{ρd d}¹ and shift the second integral by ρd d.
    have hρd_mem : M.ρd * d ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le (le_of_lt hρd_pos) (by linarith)
    have h1sub_mem : 1 - M.ρd * d ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le h1sub (by linarith)
    have hsplit1 : (∫ x in (0 : ℝ)..1, F (x, s + d)) =
        (∫ x in (0 : ℝ)..(M.ρd * d), F (x, s + d)) +
        (∫ y in (0 : ℝ)..(1 - M.ρd * d), F (y + M.ρd * d, s + d)) := by
      have h1 := (integral_add_adjacent_intervals
        (hF_int_sd.mono_set (uIcc_subset_uIcc_left hρd_mem))
        (hF_int_sd.mono_set (uIcc_subset_uIcc_right hρd_mem))).symm
      rw [h1]
      congr 1
      have hshift := integral_comp_add_right (fun x => F (x, s + d)) (M.ρd * d)
        (a := 0) (b := 1 - M.ρd * d)
      simp only [zero_add, sub_add_cancel] at hshift
      exact hshift.symm
    have hsplit2 : (∫ x in (0 : ℝ)..1, F (x, s)) =
        (∫ y in (0 : ℝ)..(1 - M.ρd * d), F (y, s)) +
        (∫ y in (1 - M.ρd * d)..1, F (y, s)) :=
      (integral_add_adjacent_intervals
        (hF_int_s.mono_set (uIcc_subset_uIcc_left h1sub_mem))
        (hF_int_s.mono_set (uIcc_subset_uIcc_right h1sub_mem))).symm
    have hsplitG : (∫ x in (0 : ℝ)..1, G (x, t)) =
        (∫ y in (0 : ℝ)..(1 - M.ρd * d), G (y, t)) +
        (∫ y in (1 - M.ρd * d)..1, G (y, t)) :=
      (integral_add_adjacent_intervals
        (hG_int_t.mono_set (uIcc_subset_uIcc_left h1sub_mem))
        (hG_int_t.mono_set (uIcc_subset_uIcc_right h1sub_mem))).symm
    -- Bound 1: |(∫₀^{ρd d} F(x, s + d) dx) / d - ρd F(0, t)| ≤ ε / 6.
    have hB1 : |(∫ x in (0 : ℝ)..(M.ρd * d), F (x, s + d)) / d - M.ρd * F (0, t)| ≤ ε / 6 := by
      have hconst : M.ρd * F (0, t) = (∫ _ in (0 : ℝ)..(M.ρd * d), F (0, t)) / d := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp [ne_of_gt hd]
      rw [hconst, ← sub_div, ← integral_sub
        (hF_int_sd.mono_set (uIcc_subset_uIcc_left hρd_mem))
        intervalIntegrable_const, abs_div, abs_of_pos hd]
      have hpt : ∀ x ∈ Icc (0 : ℝ) (M.ρd * d), |F (x, s + d) - F (0, t)| ≤ ε / (6 * M.ρd) := by
        intro x hx
        have hdist : dist (x, s + d) (0, t) < δF := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          have hdF : d < δF / (M.ρd + 2) :=
            lt_of_lt_of_le hd_lt (le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (min_le_left _ _)))
          have h1 : x ≤ M.ρd * d := hx.2
          have h2 : |s + d - t| ≤ 2 * d := by
            have : s + d - t = (s - t) + d := by ring
            rw [this]
            linarith [abs_add_le (s - t) d, abs_of_pos hd]
          have h3 : d * (M.ρd + 2) < δF := (lt_div_iff₀ (by positivity)).mp hdF
          exact max_lt (by nlinarith) (by nlinarith)
        exact le_of_lt (by
          simpa [Real.dist_eq] using hδF (x, s + d) ⟨⟨hx.1, by linarith [hx.2]⟩, hs'⟩
            (0, t) ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩ hdist)
      have hint_le : |∫ x in (0 : ℝ)..(M.ρd * d), (F (x, s + d) - F (0, t))| ≤
          (ε / (6 * M.ρd)) * (M.ρd * d) := by
        simpa [sub_zero] using abs_integral_le_const_mul (le_of_lt hρd_pos) hpt
      rw [div_le_iff₀ hd]
      have : (ε / (6 * M.ρd)) * (M.ρd * d) = (ε / 6) * d := by field_simp [ne_of_gt hρ]
      linarith
    -- Bound 2: |(∫_{1 - ρd d}¹ F(y, s) dy) / d| ≤ ε / 6 (since F(1, t) = 0).
    have hB2 : |(∫ y in (1 - M.ρd * d)..1, F (y, s)) / d| ≤ ε / 6 := by
      have hF1 : F (1, t) = 0 := by simp [F, hφ1]
      rw [abs_div, abs_of_pos hd]
      have hpt : ∀ y ∈ Icc (1 - M.ρd * d) 1, |F (y, s)| ≤ ε / (6 * M.ρd) := by
        intro y hy
        have hdist : dist (y, s) (1, t) < δF := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hdF : d < δF / (M.ρd + 2) :=
            lt_of_lt_of_le hd_lt (le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (min_le_left _ _)))
          have h1 : |y - 1| ≤ M.ρd * d := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
          have h3 : d * (M.ρd + 2) < δF := (lt_div_iff₀ (by positivity)).mp hdF
          exact max_lt (by nlinarith) (by nlinarith)
        have := hδF (y, s) ⟨⟨by linarith [hy.1], hy.2⟩, hs⟩
          (1, t) ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith⟩⟩ hdist
        simpa [Real.dist_eq, hF1] using le_of_lt this
      have hint_le : |∫ y in (1 - M.ρd * d)..1, F (y, s)| ≤ (ε / (6 * M.ρd)) * (M.ρd * d) := by
        have hsub : 1 - (1 - M.ρd * d) = M.ρd * d := by ring
        simpa [hsub] using abs_integral_le_const_mul (by linarith : 1 - M.ρd * d ≤ 1) hpt
      rw [div_le_iff₀ hd]
      have : (ε / (6 * M.ρd)) * (M.ρd * d) = (ε / 6) * d := by field_simp [ne_of_gt hρ]
      linarith
    -- Bound 3: |(∫₀^{1 - ρd d} (F(y + ρd d, s + d) - F(y, s)) dy) / d - ∫ G(y, t) dy| ≤ ε / 6.
    have hF_shift_int : IntervalIntegrable (fun y => F (y + M.ρd * d, s + d)) volume 0
        (1 - M.ρd * d) :=
      (hF_cont.comp ((continuousOn_id.add continuousOn_const).prodMk continuousOn_const)
        fun y hy => ⟨⟨show 0 ≤ y + M.ρd * d by linarith [hy.1],
          show y + M.ρd * d ≤ 1 by linarith [hy.2]⟩, hs'⟩).intervalIntegrable_of_Icc h1sub
    have hB3 : |(∫ y in (0 : ℝ)..(1 - M.ρd * d), F (y + M.ρd * d, s + d) - F (y, s)) / d -
        ∫ y in (0 : ℝ)..(1 - M.ρd * d), G (y, t)| ≤ ε / 6 := by
      have hF_s_int : IntervalIntegrable (fun y => F (y, s)) volume 0 (1 - M.ρd * d) :=
        hF_int_s.mono_set (uIcc_subset_uIcc_left h1sub_mem)
      have hG_t_int : IntervalIntegrable (fun y => G (y, t)) volume 0 (1 - M.ρd * d) :=
        hG_int_t.mono_set (uIcc_subset_uIcc_left h1sub_mem)
      rw [← intervalIntegral.integral_div,
        ← integral_sub ((hF_shift_int.sub hF_s_int).div_const d) hG_t_int]
      have hpt : ∀ y ∈ Icc (0 : ℝ) (1 - M.ρd * d),
          |(F (y + M.ρd * d, s + d) - F (y, s)) / d - G (y, t)| ≤ ε / 6 := by
        intro y hy
        obtain ⟨u, hu, hmvt⟩ := hchar_mvt s y d hs hs' hd hy.1 (by linarith [hy.2])
        rw [hmvt, mul_div_cancel_left₀ _ (ne_of_gt hd)]
        have hdist : dist (y + M.ρd * u, s + u) (y, t) < δG := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hdG : d < δG / (M.ρd + 2) :=
            lt_of_lt_of_le hd_lt (le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (min_le_right _ _)))
          have h1 : |y + M.ρd * u - y| ≤ M.ρd * d := by
            rw [add_sub_cancel_left, abs_of_pos (mul_pos hρ hu.1)]
            exact mul_le_mul_of_nonneg_left (le_of_lt hu.2) (le_of_lt hρ)
          have h2 : |s + u - t| ≤ 2 * d := by
            have : s + u - t = (s - t) + u := by ring
            rw [this]
            linarith [abs_add_le (s - t) u, abs_of_pos hu.1, hu.2]
          have h3 : d * (M.ρd + 2) < δG := (lt_div_iff₀ (by positivity)).mp hdG
          exact max_lt (by nlinarith) (by nlinarith)
        have := hδG (y + M.ρd * u, s + u)
          ⟨⟨by nlinarith [hy.1, hu.1], by nlinarith [hy.2, hu.2]⟩,
            ⟨by linarith [hs.1, hu.1], by linarith [hs'.2, hu.2]⟩⟩
          (y, t) ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨by linarith, by linarith⟩⟩ hdist
        simpa [Real.dist_eq] using le_of_lt this
      have hint_le := abs_integral_le_const_mul h1sub hpt
      have h1le : 1 - M.ρd * d - 0 ≤ 1 := by linarith
      calc |∫ y in (0 : ℝ)..(1 - M.ρd * d),
            (F (y + M.ρd * d, s + d) - F (y, s)) / d - G (y, t)|
          ≤ (ε / 6) * (1 - M.ρd * d - 0) := hint_le
        _ ≤ (ε / 6) * 1 := mul_le_mul_of_nonneg_left h1le (by positivity)
        _ = ε / 6 := mul_one _
    -- Bound 4: |∫_{1 - ρd d}¹ G(y, t) dy| ≤ ε / 6.
    have hB4 : |∫ y in (1 - M.ρd * d)..1, G (y, t)| ≤ ε / 6 := by
      have hpt : ∀ y ∈ Icc (1 - M.ρd * d) 1, |G (y, t)| ≤ max M_G 0 := fun y hy =>
        le_trans (hM_G (y, t) ⟨⟨by linarith [hy.1], hy.2⟩, ⟨by linarith, by linarith⟩⟩)
          (le_max_left _ _)
      have hint_le := abs_integral_le_const_mul (by linarith : 1 - M.ρd * d ≤ 1) hpt
      have hdM : d < ε / (6 * M.ρd * (max M_G 0 + 1)) :=
        lt_of_lt_of_le hd_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1 : d * (6 * M.ρd * (max M_G 0 + 1)) < ε :=
        (lt_div_iff₀ (by positivity)).mp hdM
      have hsub : 1 - (1 - M.ρd * d) = M.ρd * d := by ring
      rw [hsub] at hint_le
      have hMG : max M_G 0 ≤ max M_G 0 + 1 := by linarith
      have h2 : max M_G 0 * (M.ρd * d) ≤ (max M_G 0 + 1) * (M.ρd * d) :=
        mul_le_mul_of_nonneg_right hMG (le_of_lt hρd_pos)
      have h3 : (max M_G 0 + 1) * (M.ρd * d) * 6 = d * (6 * M.ρd * (max M_G 0 + 1)) := by ring
      linarith
    -- Combine the 4 bounds!
    have hcomb : ((∫ x in (0 : ℝ)..1, F (x, s + d)) - ∫ x in (0 : ℝ)..1, F (x, s)) / d -
        (M.ρd * F (0, t) + ∫ x in (0 : ℝ)..1, G (x, t)) =
        ((∫ x in (0 : ℝ)..(M.ρd * d), F (x, s + d)) / d - M.ρd * F (0, t)) -
        (∫ y in (1 - M.ρd * d)..1, F (y, s)) / d +
        ((∫ y in (0 : ℝ)..(1 - M.ρd * d), F (y + M.ρd * d, s + d) - F (y, s)) / d -
          ∫ y in (0 : ℝ)..(1 - M.ρd * d), G (y, t)) -
        ∫ y in (1 - M.ρd * d)..1, G (y, t) := by
      have hF_s_int : IntervalIntegrable (fun y => F (y, s)) volume 0 (1 - M.ρd * d) :=
        hF_int_s.mono_set (uIcc_subset_uIcc_left h1sub_mem)
      rw [hsplit1, hsplit2, hsplitG, integral_sub hF_shift_int hF_s_int]
      ring
    rw [hcomb]
    have ht1 := abs_sub ((∫ x in (0 : ℝ)..(M.ρd * d), F (x, s + d)) / d - M.ρd * F (0, t) -
      (∫ y in (1 - M.ρd * d)..1, F (y, s)) / d +
      ((∫ y in (0 : ℝ)..(1 - M.ρd * d), F (y + M.ρd * d, s + d) - F (y, s)) / d -
        ∫ y in (0 : ℝ)..(1 - M.ρd * d), G (y, t))) (∫ y in (1 - M.ρd * d)..1, G (y, t))
    have ht2 := abs_add_le ((∫ x in (0 : ℝ)..(M.ρd * d), F (x, s + d)) / d - M.ρd * F (0, t) -
      (∫ y in (1 - M.ρd * d)..1, F (y, s)) / d)
      ((∫ y in (0 : ℝ)..(1 - M.ρd * d), F (y + M.ρd * d, s + d) - F (y, s)) / d -
        ∫ y in (0 : ℝ)..(1 - M.ρd * d), G (y, t))
    have ht3 := abs_sub ((∫ x in (0 : ℝ)..(M.ρd * d), F (x, s + d)) / d - M.ρd * F (0, t))
      ((∫ y in (1 - M.ρd * d)..1, F (y, s)) / d)
    linarith
  -- Apply hest to h > 0 (s = t, d = h) and h < 0 (s = t + h, d = -h).
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div]
  have hd_t : |h| < t / 2 := lt_of_lt_of_le hh_abs (le_trans (min_le_left _ _) (min_le_left _ _))
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · have hd : 0 < -h := by linarith
    have hd_lt : -h < δ := by rwa [abs_of_neg hneg] at hh_abs
    have h1 := hest (t + h) (-h) hd hd_lt ⟨by linarith [(abs_lt.mp hd_t).1], by linarith⟩
      ⟨by linarith, by linarith⟩ (by rw [add_sub_cancel_left, abs_of_neg hneg])
    have heq : ((∫ x in (0 : ℝ)..1, F (x, t + h + -h)) - ∫ x in (0 : ℝ)..1, F (x, t + h)) / -h =
        ((∫ x in (0 : ℝ)..1, φ x * Ω x (t + h)) - ∫ x in (0 : ℝ)..1, φ x * Ω x t) / h := by
      have : t + h + -h = t := by ring
      rw [this]; dsimp only [F]; field_simp [hh_ne]; ring
    rw [heq] at h1
    simpa [F, G, mul_assoc] using h1
  · have hd_lt : h < δ := by rwa [abs_of_pos hpos] at hh_abs
    simpa [F, G, mul_assoc] using hest t h hpos hd_lt ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith [(abs_lt.mp hd_t).2]⟩ (by simp [le_of_lt hpos])

/-! ### Part 2: Global attractivity for `ℛ ≤ 1` -/

private lemma continuousOn_α0 (M : Model) : ContinuousOn (fun x => M.α x 0) (Icc 0 1) :=
  M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, le_rfl⟩

private lemma exists_min_pos_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < f x) :
    ∃ c > 0, ∀ x ∈ Icc a b, c ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf
  exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

private lemma exists_max_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, f x ≤ C := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  exact ⟨f x₀, fun x hx => hmax hx⟩

private lemma antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hf_cont : ContinuousOn f (Ici a))
    (hf_deriv : ∀ t, a < t → HasDerivAt f (f' t) t)
    (hf'_le : ∀ t, a < t → f' t ≤ 0) :
    AntitoneOn f (Ici a) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have ht₁' : a ≤ t₁ := ht₁
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hf_cont.mono fun x hx => show a ≤ x by linarith [ht₁', hx.1])
      (fun x hx => hf_deriv x (by linarith [ht₁', hx.1]))
    have hpos : 0 < t₂ - t₁ := by linarith
    have hc_le : f' c ≤ 0 := hf'_le c (by linarith [ht₁', hc.1])
    have : (f t₂ - f t₁) / (t₂ - t₁) ≤ 0 := hslope ▸ hc_le
    rw [div_le_iff₀ hpos, zero_mul] at this
    linarith

private lemma strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'_neg : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (hf_cont.mono (Icc_subset_Icc hx₁.1 hx₂.2))
    (fun x hx => hf_deriv x ⟨by linarith [hx₁.1, hx.1], by linarith [hx₂.2, hx.2]⟩)
  have hpos : 0 < x₂ - x₁ := by linarith
  have hc_neg : f' c < 0 := hf'_neg c ⟨by linarith [hx₁.1, hc.1], by linarith [hx₂.2, hc.2]⟩
  have : (f x₂ - f x₁) / (x₂ - x₁) < 0 := hslope ▸ hc_neg
  rw [div_lt_iff₀ hpos, zero_mul] at this
  linarith

set_option maxHeartbeats 600000 in
-- Full Lyapunov functional, characteristic bounds, and contradiction sequence for attractivity.
/-- **Extinction below the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5). In the
leukaemic stem cell model (`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return
rate `α(x, A)` continuous, positive, strictly decreasing in `A` and tending to `0`, and activation
rate `ω(y)` continuous, positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and
`A, y ≥ 0`), if `ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx ≤ 1`, then the zero
steady state is globally attractive: every nonnegative solution has `A(t) → 0` and
`∫₀¹ Ω(x, t) dx → 0` as `t → ∞`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5. -/
public theorem zeroGloballyAttractive_of_reproductionNumber_le_one (M : Model)
    (h : M.reproductionNumber ≤ 1) : M.ZeroGloballyAttractive := by
  intro A Ω hsol
  have hρ : 0 < M.ρd := M.ρd_pos
  have hb : 0 < M.b := M.b_pos
  have hα0_cont : ContinuousOn (fun x => M.α x 0) (Icc 0 1) := continuousOn_α0 M
  -- Adjoint Lyapunov weight φ(x) solving ρd φ' + (b - α(x, 0)) φ = -α(x, 0), φ(1) = 0, φ(0) = ℛ.
  let U : ℝ → ℝ := fun x => (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s 0)
  have hU_cont : ContinuousOn U (Icc 0 1) := by
    have hcont : ContinuousOn (fun s => M.b - M.α s 0) (Icc 0 1) := continuousOn_const.sub hα0_cont
    have hprim : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, (M.b - M.α s 0)) (Icc 0 1) :=
      (intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le zero_le_one]; exact hcont.integrableOn_Icc)).mono
        (by rw [uIcc_of_le zero_le_one])
    exact continuousOn_const.mul hprim
  have hU_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt U ((1 / M.ρd) * (M.b - M.α x 0)) x := by
    intro x hx
    exact (hasDerivAt_primitive_Icc zero_le_one (continuousOn_const.sub hα0_cont) hx).const_mul _
  let g0 : ℝ → ℝ := fun y => M.α y 0 * Real.exp (U y)
  have hg0_cont : ContinuousOn g0 (Icc 0 1) :=
    hα0_cont.mul (Real.continuous_exp.comp_continuousOn hU_cont)
  let I0 : ℝ → ℝ := fun x => ∫ y in x..1, g0 y
  have hI0_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      I0 x = (∫ y in (0 : ℝ)..1, g0 y) - ∫ y in (0 : ℝ)..x, g0 y := by
    intro x hx
    have hint : IntervalIntegrable g0 volume 0 1 := hg0_cont.intervalIntegrable_of_Icc zero_le_one
    have hx_mem : x ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le hx.1 hx.2
    have hadd := integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hx_mem))
      (hint.mono_set (uIcc_subset_uIcc_right hx_mem))
    dsimp only [I0]; linarith
  have hI0_cont : ContinuousOn I0 (Icc 0 1) := by
    have hprim : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, g0 y) (Icc 0 1) :=
      (intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact hg0_cont.integrableOn_Icc)).mono
        (by rw [uIcc_of_le zero_le_one])
    exact (continuousOn_const.sub hprim).congr fun x hx => hI0_eq x hx
  have hI0_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt I0 (-g0 x) x := by
    intro x hx
    have hd : HasDerivAt (fun z => (∫ y in (0 : ℝ)..1, g0 y) - ∫ y in (0 : ℝ)..z, g0 y)
        (-g0 x) x :=
      (hasDerivAt_primitive_Icc zero_le_one hg0_cont hx).const_sub (∫ y in (0 : ℝ)..1, g0 y)
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) fun z hz => hI0_eq z hz)
  let φ : ℝ → ℝ := fun x => (1 / M.ρd) * Real.exp (-U x) * I0 x
  let φ' : ℝ → ℝ := fun x => (-(M.b - M.α x 0) * φ x - M.α x 0) / M.ρd
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hU_cont.neg)).mul hI0_cont
  have hφ'_cont : ContinuousOn φ' (Icc 0 1) :=
    (((continuousOn_const.sub hα0_cont).neg.mul hφ_cont).sub hα0_cont).div_const M.ρd
  have hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun z => (1 / M.ρd) * Real.exp (-U z))
        ((1 / M.ρd) * (Real.exp (-U x) * -((1 / M.ρd) * (M.b - M.α x 0)))) x :=
      ((hU_deriv x hx).neg.exp).const_mul (1 / M.ρd)
    have hmul := h1.mul (hI0_deriv x hx)
    convert hmul using 1
    dsimp only [φ', φ, g0]
    have hcancel : Real.exp (-U x) * (M.α x 0 * Real.exp (U x)) = M.α x 0 := by
      rw [← mul_assoc, mul_comm (Real.exp (-U x)), mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    have h2 : (1 / M.ρd) * Real.exp (-U x) * -(M.α x 0 * Real.exp (U x)) =
        -(1 / M.ρd) * M.α x 0 := by
      calc (1 / M.ρd) * Real.exp (-U x) * -(M.α x 0 * Real.exp (U x))
          = -(1 / M.ρd) * (Real.exp (-U x) * (M.α x 0 * Real.exp (U x))) := by ring
        _ = -(1 / M.ρd) * M.α x 0 := by rw [hcancel]
    rw [h2]
    field_simp [ne_of_gt hρ]
    ring
  have hφ1 : φ 1 = 0 := by simp [φ, I0]
  have hφ0 : φ 0 = M.reproductionNumber := by
    simp only [φ, U, I0, g0, Model.reproductionNumber, Model.reproductionIntegral,
      integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hφ_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ φ x := by
    intro x hx
    have hI0_nn : 0 ≤ I0 x := intervalIntegral.integral_nonneg hx.2 fun y hy =>
      mul_nonneg (le_of_lt (M.α_pos y ⟨by linarith [hx.1, hy.1], hy.2⟩ 0 le_rfl))
        (le_of_lt (Real.exp_pos _))
    exact mul_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))) hI0_nn
  -- Strict bound φ(x) < 1 on (0, 1] via H(x) = (φ(x) - 1) exp(U(x)), H'(x) < 0.
  have hφ_lt_one : ∀ x ∈ Ioc (0 : ℝ) 1, φ x < 1 := by
    let H : ℝ → ℝ := fun x => (φ x - 1) * Real.exp (U x)
    have hH_cont : ContinuousOn H (Icc 0 1) :=
      (hφ_cont.sub continuousOn_const).mul (Real.continuous_exp.comp_continuousOn hU_cont)
    have hH_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt H (-(M.b / M.ρd) * Real.exp (U x)) x := by
      intro x hx
      have h1 := ((hφ_deriv x hx).sub_const 1).mul (hU_deriv x hx).exp
      convert h1 using 1
      dsimp only [φ']
      field_simp [ne_of_gt hρ]
      ring
    have hH_anti : StrictAntiOn H (Icc 0 1) :=
      strictAntiOn_of_hasDerivAt_neg hH_cont hH_deriv fun x _ =>
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hb hρ)) (Real.exp_pos _)
    intro x hx
    have hHx : H x < H 0 := hH_anti ⟨le_rfl, zero_le_one⟩ ⟨le_of_lt hx.1, hx.2⟩ hx.1
    have hH0 : H 0 ≤ 0 := by
      have : U 0 = 0 := by simp [U]
      dsimp only [H]
      rw [hφ0, this, Real.exp_zero, mul_one]
      linarith
    have hneg : (φ x - 1) * Real.exp (U x) < 0 := lt_of_lt_of_le hHx hH0
    have : φ x - 1 < 0 :=
      ((mul_neg_iff.mp hneg).resolve_left
        fun hc => not_lt_of_ge (le_of_lt (Real.exp_pos _)) hc.2).1
    linarith
  -- Lyapunov functional V(t) = A(t) + ∫₀¹ φ(x) Ω(x, t) dx.
  let V : ℝ → ℝ := fun t => A t + ∫ x in (0 : ℝ)..1, φ x * Ω x t
  let D : ℝ → ℝ := fun t =>
    (M.reproductionNumber - 1) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t -
      ∫ x in (0 : ℝ)..1, (M.α x 0 - M.α x (A t)) * (1 - φ x) * Ω x t
  have hV_deriv : ∀ t, 0 < t → HasDerivAt V (D t) t := by
    intro t ht
    have hA_d := hsol.hasDerivAt_quiescent t ht
    have hI_d := hasDerivAt_weighted_integral M hsol hφ_cont hφ'_cont hφ_deriv hφ1 ht
    have hsum := hA_d.add hI_d
    convert hsum using 1
    have hbd := hsol.boundary t ht
    have hΩ_cont_t : ContinuousOn (fun x => Ω x t) (Icc 0 1) :=
      hsol.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, le_of_lt ht⟩
    have hαt_cont : ContinuousOn (fun x => M.α x (A t)) (Icc 0 1) :=
      M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, hsol.quiescent_nonneg t (le_of_lt ht)⟩
    have hint1 : IntervalIntegrable (fun x => M.α x (A t) * Ω x t) volume 0 1 :=
      (hαt_cont.mul hΩ_cont_t).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable
        (fun x => (M.ρd * φ' x + (M.b - M.α x (A t)) * φ x) * Ω x t) volume 0 1 :=
      ((((continuousOn_const.mul hφ'_cont).add
        ((continuousOn_const.sub hαt_cont).mul hφ_cont)).mul hΩ_cont_t).intervalIntegrable_of_Icc
        zero_le_one)
    have hcomb_int : (∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t) +
        (∫ x in (0 : ℝ)..1, (M.ρd * φ' x + (M.b - M.α x (A t)) * φ x) * Ω x t) =
        -(∫ x in (0 : ℝ)..1, (M.α x 0 - M.α x (A t)) * (1 - φ x) * Ω x t) := by
      rw [← integral_add hint1 hint2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [φ']
      field_simp [ne_of_gt hρ]
      ring
    dsimp only [D]
    rw [hbd, hφ0]
    have hρne : M.ρd ≠ 0 := ne_of_gt hρ
    have hterm : -M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t +
        M.ρd * M.reproductionNumber * (M.ω (∫ x in (0 : ℝ)..1, Ω x t) / M.ρd * A t) =
        (M.reproductionNumber - 1) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t := by
      field_simp [hρne]; ring
    linarith
  have hV_cont : ContinuousOn V (Ici 0) := by
    refine hsol.continuousOn_quiescent.add ?_
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (t + 1)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ => φ p.1 * Ω p.1 p.2) K :=
      (hφ_cont.comp (continuousOn_fst (s := K)) fun p hp => hp.1).mul
        (hsol.continuousOn_proliferating.comp continuousOn_id fun p hp => ⟨hp.1, hp.2.1⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hF_cont) (ε / 2) (by positivity)
    refine ⟨min δ 1, by positivity, fun s hs hdist => ?_⟩
    have hs_mem : s ∈ Icc 0 (t + 1) := ⟨hs, by
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2]⟩
    have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have hint_s : IntervalIntegrable (fun x => φ x * Ω x s) volume 0 1 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, hs_mem⟩).intervalIntegrable_of_Icc zero_le_one
    have hint_t : IntervalIntegrable (fun x => φ x * Ω x t) volume 0 1 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, ht_mem⟩).intervalIntegrable_of_Icc zero_le_one
    rw [Real.dist_eq, ← integral_sub hint_s hint_t]
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |φ x * Ω x s - φ x * Ω x t| ≤ ε / 2 := fun x hx =>
      le_of_lt (by
        have hd : dist (x, s) (x, t) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hδ_pos (lt_of_lt_of_le hdist (min_le_left _ _))
        simpa [Real.dist_eq] using hδ (x, s) ⟨hx, hs_mem⟩ (x, t) ⟨hx, ht_mem⟩ hd)
    have hint_le := abs_integral_le_const_mul zero_le_one hpt
    linarith
  have hD_nonpos : ∀ t, 0 < t → D t ≤ 0 := by
    intro t ht
    have hA_nn : 0 ≤ A t := hsol.quiescent_nonneg t (le_of_lt ht)
    have hΩtot_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x t :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx =>
        hsol.proliferating_nonneg t (le_of_lt ht) x hx
    have hω_nn : 0 ≤ M.ω (∫ x in (0 : ℝ)..1, Ω x t) := le_of_lt (M.ω_pos _ hΩtot_nn)
    have h1 : (M.reproductionNumber - 1) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hω_nn) hA_nn
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, (M.α x 0 - M.α x (A t)) * (1 - φ x) * Ω x t := by
      refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
      have hα_ge : M.α x (A t) ≤ M.α x 0 := (M.α_strictAntiOn x hx).antitoneOn le_rfl hA_nn hA_nn
      have hφ_le : φ x ≤ 1 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hpos
        · rw [hφ0]; exact h
        · exact le_of_lt (hφ_lt_one x ⟨hpos, hx.2⟩)
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (hsol.proliferating_nonneg t (le_of_lt ht) x hx)
    dsimp only [D]; linarith
  have hV_anti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_hasDerivAt_nonpos hV_cont hV_deriv hD_nonpos
  have hA_le_V : ∀ t, 0 ≤ t → A t ≤ V t := fun t ht => by
    have : 0 ≤ ∫ x in (0 : ℝ)..1, φ x * Ω x t :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx =>
        mul_nonneg (hφ_nonneg x hx) (hsol.proliferating_nonneg t ht x hx)
    dsimp only [V]; linarith
  have hV_nonneg : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht =>
    le_trans (hsol.quiescent_nonneg t ht) (hA_le_V t ht)
  have hA_bdd : ∀ t, 0 ≤ t → A t ≤ V 0 := fun t ht =>
    le_trans (hA_le_V t ht) (hV_anti le_rfl ht ht)
  have hV0_nn : 0 ≤ V 0 := hV_nonneg 0 le_rfl
  -- Uniform bound on Ω(x, t) for t > 1 / ρd via char_from_boundary.
  have hΩ_bound : ∀ t, 1 / M.ρd < t → ∀ x ∈ Icc (0 : ℝ) 1,
      Ω x t ≤ (M.ω 0 / M.ρd) * A (t - x / M.ρd) * Real.exp (M.b / M.ρd) := by
    intro t ht x hx
    have hxt : x < M.ρd * t := by
      have : 1 < M.ρd * t := by rwa [div_lt_iff₀ hρ, mul_comm] at ht
      linarith [hx.2]
    have hτ : 0 < t - x / M.ρd := by
      have : x / M.ρd < t := (div_lt_iff₀ hρ).mpr (by linarith [hxt])
      linarith
    have ht0 : 0 < t := lt_trans (by positivity) ht
    rw [char_from_boundary M hsol hx ht0 hxt, hsol.boundary _ hτ]
    have hΩtot_nn : 0 ≤ ∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd) :=
      intervalIntegral.integral_nonneg zero_le_one fun y hy =>
        hsol.proliferating_nonneg _ (le_of_lt hτ) y hy
    have hω_le : M.ω (∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd)) ≤ M.ω 0 :=
      M.ω_strictAntiOn.antitoneOn le_rfl hΩtot_nn hΩtot_nn
    have hint_le : (∫ u in (0 : ℝ)..(x / M.ρd),
        (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) ≤ M.b / M.ρd := by
      have hpt : ∀ u ∈ Icc (0 : ℝ) (x / M.ρd),
          M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)) ≤ M.b := fun u hu => by
        have hxu : M.ρd * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by
          have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
          rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1
          exact h1.trans hx.2⟩
        have hα_pos := M.α_pos (M.ρd * u) hxu (A (t - x / M.ρd + u))
          (hsol.quiescent_nonneg (t - x / M.ρd + u) (by linarith [hu.1]))
        linarith
      have hcont : ContinuousOn (fun u => M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))
          (Icc 0 (x / M.ρd)) := by
        refine continuousOn_const.sub (M.α_continuousOn.comp
          ((continuousOn_const.mul continuousOn_id).prodMk
            (hsol.continuousOn_quiescent.comp (continuousOn_const.add continuousOn_id)
              fun u hu => show (0 : ℝ) ≤ t - x / M.ρd + u by linarith [hu.1]))
          fun u hu => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], by
            have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
            rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1
            exact h1.trans hx.2⟩,
            hsol.quiescent_nonneg (t - x / M.ρd + u) (by linarith [hu.1])⟩)
      have hle := intervalIntegral.integral_mono_on (div_nonneg hx.1 (le_of_lt hρ))
        (hcont.intervalIntegrable_of_Icc (μ := volume) (div_nonneg hx.1 (le_of_lt hρ)))
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      have hx_le : x / M.ρd * M.b ≤ M.b / M.ρd := by
        have : x / M.ρd ≤ 1 / M.ρd := div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)
        calc x / M.ρd * M.b ≤ (1 / M.ρd) * M.b := mul_le_mul_of_nonneg_right this (le_of_lt hb)
          _ = M.b / M.ρd := by ring
      linarith
    have hbd_le : M.ω (∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd)) / M.ρd * A (t - x / M.ρd) ≤
        M.ω 0 / M.ρd * A (t - x / M.ρd) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hω_le (le_of_lt hρ))
        (hsol.quiescent_nonneg _ (le_of_lt hτ))
    exact mul_le_mul hbd_le (Real.exp_le_exp.mpr hint_le) (le_of_lt (Real.exp_pos _))
      (mul_nonneg (div_nonneg (le_of_lt (M.ω_pos 0 le_rfl)) (le_of_lt hρ))
        (hsol.quiescent_nonneg _ (le_of_lt hτ)))
  set C_Ω : ℝ := (M.ω 0 / M.ρd) * V 0 * Real.exp (M.b / M.ρd)
  have hC_Ω_nn : 0 ≤ C_Ω := by
    have := M.ω_pos 0 le_rfl; positivity
  have hΩ_unif : ∀ t, 1 / M.ρd < t → ∀ x ∈ Icc (0 : ℝ) 1, Ω x t ≤ C_Ω := fun t ht x hx => by
    have hτ : 0 ≤ t - x / M.ρd := by
      have h1 : 1 < M.ρd * t := by rwa [div_lt_iff₀ hρ, mul_comm] at ht
      have h2 : x / M.ρd ≤ 1 / M.ρd := div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)
      linarith
    exact le_trans (hΩ_bound t ht x hx) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA_bdd _ hτ)
        (div_nonneg (le_of_lt (M.ω_pos 0 le_rfl)) (le_of_lt hρ))) (le_of_lt (Real.exp_pos _)))
  obtain ⟨C_α0, hC_α0⟩ := exists_max_of_continuousOn zero_le_one hα0_cont
  set C_α : ℝ := max C_α0 0
  have hα_le_Cα : ∀ x ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0, M.α x a ≤ C_α := fun x hx a ha =>
    le_trans (le_trans ((M.α_strictAntiOn x hx).antitoneOn le_rfl ha ha) (hC_α0 x hx))
      (le_max_left _ _)
  -- Uniform bound on |A'(t)| for t > 1 / ρd, hence Lipschitzness of A on (1 / ρd, ∞).
  set L_A : ℝ := M.ω 0 * V 0 + C_α * C_Ω
  have hL_A_nn : 0 ≤ L_A := by
    have := M.ω_pos 0 le_rfl; have := le_max_right C_α0 0; positivity
  have hA_lip : ∀ t₁ t₂, 1 / M.ρd < t₁ → 1 / M.ρd < t₂ → |A t₂ - A t₁| ≤ L_A * |t₂ - t₁| := by
    have hderiv_le : ∀ t, 1 / M.ρd < t →
        |-M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t + ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t| ≤ L_A := by
      intro t ht
      have ht0 : 0 < t := lt_trans (by positivity) ht
      have hΩtot_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x t :=
        intervalIntegral.integral_nonneg zero_le_one fun x hx =>
          hsol.proliferating_nonneg t (le_of_lt ht0) x hx
      have h1 : |-M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t| ≤ M.ω 0 * V 0 := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_pos (M.ω_pos _ hΩtot_nn),
          abs_of_nonneg (hsol.quiescent_nonneg t (le_of_lt ht0))]
        exact mul_le_mul (M.ω_strictAntiOn.antitoneOn le_rfl hΩtot_nn hΩtot_nn)
          (hA_bdd t (le_of_lt ht0)) (hsol.quiescent_nonneg t (le_of_lt ht0))
          (le_of_lt (M.ω_pos 0 le_rfl))
      have h2 : |∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t| ≤ C_α * C_Ω := by
        have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |M.α x (A t) * Ω x t| ≤ C_α * C_Ω := fun x hx => by
          rw [abs_of_nonneg (mul_nonneg
            (le_of_lt (M.α_pos x hx _ (hsol.quiescent_nonneg t (le_of_lt ht0))))
            (hsol.proliferating_nonneg t (le_of_lt ht0) x hx))]
          exact mul_le_mul (hα_le_Cα x hx _ (hsol.quiescent_nonneg t (le_of_lt ht0)))
            (hΩ_unif t ht x hx) (hsol.proliferating_nonneg t (le_of_lt ht0) x hx)
            (le_max_right C_α0 0)
        simpa [sub_zero, mul_one] using abs_integral_le_const_mul zero_le_one hpt
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hstep : ∀ a b, 1 / M.ρd < a → a ≤ b → |A b - A a| ≤ L_A * (b - a) := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope A
          (fun t => -M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t + ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t)
          hlt (hsol.continuousOn_quiescent.mono fun t ht =>
            show (0 : ℝ) ≤ t by linarith [ht.1, show (0 : ℝ) < 1 / M.ρd by positivity])
          (fun t ht => hsol.hasDerivAt_quiescent t
            (by linarith [ht.1, show (0 : ℝ) < 1 / M.ρd by positivity]))
        have hpos : 0 < b - a := by linarith
        have hle := hderiv_le c (by linarith [hc.1])
        rw [hslope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hle
        exact hle
    intro t₁ t₂ ht₁ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep t₁ t₂ ht₁ hle
    · rw [abs_sub_comm (A t₂), abs_sub_comm t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep t₂ t₁ ht₂ hle
  -- Step 1: Prove A(t) → 0 as t → ∞.
  have hA_tendsto : Tendsto A atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    by_contra hnot
    push Not at hnot
    obtain ⟨η2, hη2_pos, hfreq⟩ := hnot
    set η : ℝ := η2 / 2
    have hη_pos : 0 < η := by positivity
    set δ : ℝ := min (1 / (2 * M.ρd)) (η / (L_A + 1))
    have hδ_pos : 0 < δ := by positivity
    have hρδ_le : M.ρd * δ ≤ 1 / 2 := by
      have : δ ≤ 1 / (2 * M.ρd) := min_le_left _ _
      have := mul_le_mul_of_nonneg_left this (le_of_lt hρ)
      have heq : M.ρd * (1 / (2 * M.ρd)) = 1 / 2 := by field_simp [ne_of_gt hρ]
      linarith
    have hLAδ_le : L_A * δ ≤ η := by
      have : δ ≤ η / (L_A + 1) := min_le_right _ _
      have h1 : (L_A + 1) * δ ≤ η := by
        have := (le_div_iff₀ (by positivity : 0 < L_A + 1)).mp this
        linarith
      nlinarith
    -- Positive lower bounds on the box x ∈ [ρd δ / 2, ρd δ].
    have hbox_le : M.ρd * δ / 2 ≤ M.ρd * δ := by nlinarith [hρ, hδ_pos]
    have hbox_sub : Icc (M.ρd * δ / 2) (M.ρd * δ) ⊆ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨by nlinarith [hx.1, hρ, hδ_pos], by linarith [hx.2, hρδ_le]⟩
    have hα_gap_cont : ContinuousOn (fun x => M.α x 0 - M.α x η) (Icc (M.ρd * δ / 2) (M.ρd * δ)) :=
      (hα0_cont.mono hbox_sub).sub
        ((M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx => ⟨hbox_sub hx, le_of_lt hη_pos⟩))
    obtain ⟨c_α, hc_α_pos, hc_α⟩ :=
      exists_min_pos_of_continuousOn hbox_le hα_gap_cont fun x hx => by
      have := M.α_strictAntiOn x (hbox_sub hx) le_rfl (le_of_lt hη_pos) hη_pos
      linarith
    obtain ⟨c_φ, hc_φ_pos, hc_φ⟩ := exists_min_pos_of_continuousOn hbox_le
      ((continuousOn_const.sub hφ_cont).mono hbox_sub) fun x hx =>
        sub_pos.mpr (hφ_lt_one x ⟨by nlinarith [hx.1, hρ, hδ_pos], (hbox_sub hx).2⟩)
    set c_Ω : ℝ := (M.ω C_Ω / M.ρd) * η * Real.exp (-(C_α / M.ρd))
    have hc_Ω_pos : 0 < c_Ω := by
      have := M.ω_pos C_Ω hC_Ω_nn; positivity
    set c_drop : ℝ := (M.ρd * δ / 2) * (c_α * c_φ * c_Ω)
    have hc_drop_pos : 0 < c_drop := by positivity
    -- Whenever t₀ ≥ 2 / ρd and A(t₀) ≥ 2η, V drops by at least c_drop * δ on [t₀, t₀ + δ].
    have hV_drop : ∀ t₀, 2 / M.ρd ≤ t₀ → η2 ≤ A t₀ → V (t₀ + δ) ≤ V t₀ - c_drop * δ := by
      intro t₀ ht₀ hAt₀
      have hA_lo : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), η ≤ A s := by
        intro s hs
        have h2ρ : 2 / M.ρd = 2 * (1 / M.ρd) := by ring
        have h1ρ : 1 / M.ρd < t₀ := by
          have : (0 : ℝ) < 1 / M.ρd := by positivity
          linarith
        have hs1ρ : 1 / M.ρd < s := by
          have : δ ≤ 1 / (2 * M.ρd) := min_le_left _ _
          have : 1 / (2 * M.ρd) = (1 / M.ρd) / 2 := by ring
          have : (0 : ℝ) < 1 / M.ρd := by positivity
          linarith [hs.1]
        have hdiff := hA_lip t₀ s h1ρ hs1ρ
        have habs : |s - t₀| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hle : |A s - A t₀| ≤ η :=
          le_trans hdiff (le_trans (mul_le_mul_of_nonneg_left habs hL_A_nn) hLAδ_le)
        linarith [(abs_le.mp hle).1, show η = η2 / 2 from rfl]
      have hD_le : ∀ t ∈ Icc t₀ (t₀ + δ), D t ≤ -c_drop := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / M.ρd) (le_trans ht₀ ht.1)
        have hA_nn : 0 ≤ A t := hsol.quiescent_nonneg t (le_of_lt ht0)
        have hΩtot_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x t :=
          intervalIntegral.integral_nonneg zero_le_one fun x hx =>
            hsol.proliferating_nonneg t (le_of_lt ht0) x hx
        have hterm1 : (M.reproductionNumber - 1) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (M.ω_pos _ hΩtot_nn))) hA_nn
        have hint_ge : c_drop ≤ ∫ x in (0 : ℝ)..1, (M.α x 0 - M.α x (A t)) * (1 - φ x) * Ω x t := by
          let f : ℝ → ℝ := fun x => (M.α x 0 - M.α x (A t)) * (1 - φ x) * Ω x t
          have hf_cont : ContinuousOn f (Icc 0 1) :=
            ((hα0_cont.sub (M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx => ⟨hx, hA_nn⟩)).mul (continuousOn_const.sub hφ_cont)).mul
              (hsol.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
                fun x hx => ⟨hx, le_of_lt ht0⟩)
          have hf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx => by
            have hα_ge := (M.α_strictAntiOn x hx).antitoneOn le_rfl hA_nn hA_nn
            have hφ_le : φ x ≤ 1 := by
              rcases eq_or_lt_of_le hx.1 with rfl | hpos
              · rw [hφ0]; exact h
              · exact le_of_lt (hφ_lt_one x ⟨hpos, hx.2⟩)
            exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
              (hsol.proliferating_nonneg t (le_of_lt ht0) x hx)
          have hf_int : IntervalIntegrable f volume 0 1 :=
            hf_cont.intervalIntegrable_of_Icc zero_le_one
          have hm1 : M.ρd * δ / 2 ∈ uIcc (0 : ℝ) 1 :=
            Set.mem_uIcc_of_le (by nlinarith [hρ, hδ_pos]) (by linarith [hρδ_le])
          have hm2 : M.ρd * δ ∈ uIcc (0 : ℝ) 1 :=
            Set.mem_uIcc_of_le (by nlinarith [hρ, hδ_pos]) (by linarith [hρδ_le])
          have hsplit : ∫ x in (0 : ℝ)..1, f x =
              (∫ x in (0 : ℝ)..(M.ρd * δ / 2), f x) +
              (∫ x in (M.ρd * δ / 2)..(M.ρd * δ), f x) +
              (∫ x in (M.ρd * δ)..1, f x) := by
            have h1 := (integral_add_adjacent_intervals
              (hf_int.mono_set (uIcc_subset_uIcc_left hm2))
              (hf_int.mono_set (uIcc_subset_uIcc_right hm2))).symm
            have hm12 : M.ρd * δ / 2 ∈ uIcc (0 : ℝ) (M.ρd * δ) :=
              Set.mem_uIcc_of_le (by nlinarith [hρ, hδ_pos]) hbox_le
            have h2 := (integral_add_adjacent_intervals
              ((hf_int.mono_set (uIcc_subset_uIcc_left hm2)).mono_set (uIcc_subset_uIcc_left hm12))
              ((hf_int.mono_set (uIcc_subset_uIcc_left hm2)).mono_set
                (uIcc_subset_uIcc_right hm12))).symm
            linarith
          have hleft_nn : 0 ≤ ∫ x in (0 : ℝ)..(M.ρd * δ / 2), f x :=
            intervalIntegral.integral_nonneg (by nlinarith [hρ, hδ_pos]) fun x hx =>
              hf_nn x ⟨hx.1, by linarith [hx.2, hρδ_le]⟩
          have hright_nn : 0 ≤ ∫ x in (M.ρd * δ)..1, f x :=
            intervalIntegral.integral_nonneg (by linarith [hρδ_le]) fun x hx =>
              hf_nn x ⟨by nlinarith [hx.1, hρ, hδ_pos], hx.2⟩
          have hmid_ge : c_drop ≤ ∫ x in (M.ρd * δ / 2)..(M.ρd * δ), f x := by
            have hpt : ∀ x ∈ Icc (M.ρd * δ / 2) (M.ρd * δ), c_α * c_φ * c_Ω ≤ f x := by
              intro x hx
              have hx01 : x ∈ Icc (0 : ℝ) 1 := hbox_sub hx
              have hAt_ge : η ≤ A t := hA_lo t ⟨by linarith [ht.1], ht.2⟩
              have h1 : c_α ≤ M.α x 0 - M.α x (A t) := by
                have := (M.α_strictAntiOn x hx01).antitoneOn (le_of_lt hη_pos) hA_nn hAt_ge
                linarith [hc_α x hx]
              have h2 : c_φ ≤ 1 - φ x := hc_φ x hx
              have h3 : c_Ω ≤ Ω x t := by
                have hxt : x < M.ρd * t := by
                  have : 2 ≤ M.ρd * t := by
                    have := mul_le_mul_of_nonneg_left (le_trans ht₀ ht.1) (le_of_lt hρ)
                    rwa [mul_div_cancel₀ _ (ne_of_gt hρ)] at this
                  linarith [hx01.2]
                have hτ_ge : t₀ - δ ≤ t - x / M.ρd := by
                  have : x / M.ρd ≤ δ := (div_le_iff₀ hρ).mpr (by linarith [hx.2])
                  linarith [ht.1]
                have hτ_le : t - x / M.ρd ≤ t₀ + δ := by
                  have : 0 ≤ x / M.ρd := div_nonneg hx01.1 (le_of_lt hρ)
                  linarith [ht.2]
                have hτ1ρ : 1 / M.ρd < t - x / M.ρd := by
                  have : δ ≤ 1 / (2 * M.ρd) := min_le_left _ _
                  have h2ρ : 2 / M.ρd = 2 * (1 / M.ρd) := by ring
                  have : 1 / (2 * M.ρd) = (1 / M.ρd) / 2 := by ring
                  have : (0 : ℝ) < 1 / M.ρd := by positivity
                  linarith
                have hτ0 : 0 < t - x / M.ρd := lt_trans (by positivity) hτ1ρ
                rw [char_from_boundary M hsol hx01 ht0 hxt, hsol.boundary _ hτ0]
                have hAτ : η ≤ A (t - x / M.ρd) := hA_lo _ ⟨hτ_ge, hτ_le⟩
                have hΩtot_le : (∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd)) ≤ C_Ω := by
                  have hΩ_c : ContinuousOn (fun y => Ω y (t - x / M.ρd)) (Icc 0 1) :=
                    hsol.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
                      fun y hy => ⟨hy, le_of_lt hτ0⟩
                  have hle := intervalIntegral.integral_mono_on zero_le_one
                    (hΩ_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
                    intervalIntegrable_const (fun y hy => hΩ_unif _ hτ1ρ y hy)
                  simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hle
                have hΩtot_nn' : 0 ≤ ∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd) :=
                  intervalIntegral.integral_nonneg zero_le_one fun y hy =>
                    hsol.proliferating_nonneg _ (le_of_lt hτ0) y hy
                have hω_ge : M.ω C_Ω ≤ M.ω (∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd)) :=
                  M.ω_strictAntiOn.antitoneOn hΩtot_nn' hC_Ω_nn hΩtot_le
                have hint_ge' : -(C_α / M.ρd) ≤
                    ∫ u in (0 : ℝ)..(x / M.ρd),
                      (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u))) := by
                  have hcont : ContinuousOn (fun u => M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))
                      (Icc 0 (x / M.ρd)) := by
                    refine continuousOn_const.sub (M.α_continuousOn.comp
                      ((continuousOn_const.mul continuousOn_id).prodMk
                        (hsol.continuousOn_quiescent.comp (continuousOn_const.add continuousOn_id)
                          fun u hu => show (0 : ℝ) ≤ t - x / M.ρd + u by linarith [hu.1]))
                      fun u hu => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], by
                        have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
                        rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1
                        exact h1.trans hx01.2⟩,
                        hsol.quiescent_nonneg (t - x / M.ρd + u) (by linarith [hu.1])⟩)
                  have hpt' : ∀ u ∈ Icc (0 : ℝ) (x / M.ρd),
                      -C_α ≤ M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)) := fun u hu => by
                    have hxu : M.ρd * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by
                      have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
                      rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1
                      exact h1.trans hx01.2⟩
                    have hle := hα_le_Cα (M.ρd * u) hxu (A (t - x / M.ρd + u))
                      (hsol.quiescent_nonneg (t - x / M.ρd + u) (by linarith [hu.1]))
                    linarith
                  have hge := intervalIntegral.integral_mono_on (div_nonneg hx01.1 (le_of_lt hρ))
                    intervalIntegrable_const
                    (hcont.intervalIntegrable_of_Icc (μ := volume)
                      (div_nonneg hx01.1 (le_of_lt hρ))) hpt'
                  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hge
                  have hx_le : x / M.ρd ≤ 1 / M.ρd :=
                    div_le_div_of_nonneg_right hx01.2 (le_of_lt hρ)
                  have hC_α_nn : 0 ≤ C_α := le_max_right C_α0 0
                  have hmul : -(C_α / M.ρd) ≤ (x / M.ρd) * -C_α := by
                    have : (x / M.ρd) * C_α ≤ (1 / M.ρd) * C_α :=
                      mul_le_mul_of_nonneg_right hx_le hC_α_nn
                    linarith [show (1 / M.ρd) * C_α = C_α / M.ρd by ring]
                  linarith
                have hbd_ge : M.ω C_Ω / M.ρd * η ≤
                    M.ω (∫ y in (0 : ℝ)..1, Ω y (t - x / M.ρd)) / M.ρd * A (t - x / M.ρd) :=
                  mul_le_mul (div_le_div_of_nonneg_right hω_ge (le_of_lt hρ)) hAτ
                    (le_of_lt hη_pos) (div_nonneg (le_of_lt (M.ω_pos _ hΩtot_nn')) (le_of_lt hρ))
                exact mul_le_mul hbd_ge (Real.exp_le_exp.mpr hint_ge')
                  (le_of_lt (Real.exp_pos _))
                  (mul_nonneg (div_nonneg (le_of_lt (M.ω_pos _ hΩtot_nn')) (le_of_lt hρ))
                    (hsol.quiescent_nonneg _ (le_of_lt hτ0)))
              exact mul_le_mul (mul_le_mul h1 h2 (le_of_lt hc_φ_pos) (by linarith)) h3
                (le_of_lt hc_Ω_pos) (mul_nonneg (by linarith) (by linarith))
            have hge := intervalIntegral.integral_mono_on hbox_le intervalIntegrable_const
              ((hf_cont.mono hbox_sub).intervalIntegrable_of_Icc (μ := volume) hbox_le) hpt
            rw [intervalIntegral.integral_const, smul_eq_mul] at hge
            have hlen : M.ρd * δ - M.ρd * δ / 2 = M.ρd * δ / 2 := by ring
            rwa [hlen] at hge
          linarith
        dsimp only [D]; linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V D (by linarith : t₀ < t₀ + δ)
        (hV_cont.mono fun s hs =>
          show (0 : ℝ) ≤ s by linarith [hs.1, show (0 : ℝ) < 2 / M.ρd by positivity])
        (fun s hs => hV_deriv s (by linarith [hs.1, show (0 : ℝ) < 2 / M.ρd by positivity]))
      have hDc : D c ≤ -c_drop := hD_le c (Ioo_subset_Icc_self hc)
      rw [hslope, show t₀ + δ - t₀ = δ by ring, div_le_iff₀ hδ_pos] at hDc
      linarith
    -- Build sequence t_k with t_0 ≥ 2/ρd, t_{k+1} ≥ t_k + δ, A(t_k) ≥ η2.
    have hstep_ex' : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, η2 ≤ A t := fun T hT => by
      obtain ⟨t, ht, hdist⟩ := hfreq T
      refine ⟨t, ht, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsol.quiescent_nonneg t (le_trans hT ht))] at hdist
      exact hdist
    choose next hnext_ge hnext_A using hstep_ex'
    let seq : ℕ → ℝ := Nat.rec (next (2 / M.ρd) (by positivity))
      (fun _ prev => next (max (prev + δ) (2 / M.ρd)) (le_trans (by positivity) (le_max_right _ _)))
    have hseq_ge : ∀ k, 2 / M.ρd ≤ seq k := by
      intro k; cases k with
      | zero => exact hnext_ge (2 / M.ρd) (by positivity)
      | succ n => exact le_trans (le_max_right _ _) (hnext_ge _ _)
    have hseq_A : ∀ k, η2 ≤ A (seq k) := by
      intro k; cases k with
      | zero => exact hnext_A (2 / M.ρd) (by positivity)
      | succ n => exact hnext_A _ _
    have hseq_step : ∀ k, seq k + δ ≤ seq (k + 1) := fun k =>
      le_trans (le_max_left _ _) (hnext_ge _ _)
    have hV_seq : ∀ k : ℕ, V (seq k) ≤ V (seq 0) - (k : ℝ) * (c_drop * δ) := by
      intro k; induction k with
      | zero => simp
      | succ n ih =>
        have h1 : V (seq (n + 1)) ≤ V (seq n + δ) :=
          hV_anti (show (0 : ℝ) ≤ seq n + δ by
              linarith [hseq_ge n, show (0 : ℝ) < 2 / M.ρd by positivity])
            (show (0 : ℝ) ≤ seq (n + 1) by
              linarith [hseq_ge (n + 1), show (0 : ℝ) < 2 / M.ρd by positivity]) (hseq_step n)
        have h2 : V (seq n + δ) ≤ V (seq n) - c_drop * δ := hV_drop (seq n) (hseq_ge n) (hseq_A n)
        push_cast; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (V (seq 0) / (c_drop * δ))
    have hmul : V (seq 0) < (k : ℝ) * (c_drop * δ) := (div_lt_iff₀ (by positivity)).mp hk
    have hVk_neg : V (seq k) < 0 := by linarith [hV_seq k]
    exact not_lt_of_ge (hV_nonneg (seq k)
      (by linarith [hseq_ge k, show (0 : ℝ) < 2 / M.ρd by positivity])) hVk_neg
  -- Step 2: Deduce ∫₀¹ Ω(x, t) dx → 0 from A(t) → 0 via char_from_boundary.
  refine ⟨hA_tendsto, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := (M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd)
  have hK_pos : 0 < K := by
    have := M.ω_pos 0 le_rfl; positivity
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hA_tendsto) (ε / (2 * K)) (by positivity)
  refine ⟨max T₀ 0 + 2 / M.ρd, fun t ht => ?_⟩
  have h2ρ : 2 / M.ρd = 2 * (1 / M.ρd) := by ring
  have ht1ρ : 1 / M.ρd < t := by
    have : 0 ≤ max T₀ 0 := le_max_right _ _
    have : (0 : ℝ) < 1 / M.ρd := by positivity
    linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) (le_of_lt ht1ρ)
  have hΩtot_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x t :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx => hsol.proliferating_nonneg t ht0 x hx
  have hΩ_le : ∀ x ∈ Icc (0 : ℝ) 1, Ω x t ≤ ε / 2 := fun x hx => by
    have hτ_ge : T₀ ≤ t - x / M.ρd := by
      have : x / M.ρd ≤ 1 / M.ρd := div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)
      have : T₀ ≤ max T₀ 0 := le_max_left _ _
      have : (0 : ℝ) < 1 / M.ρd := by positivity
      linarith
    have hτ0 : 0 ≤ t - x / M.ρd := by
      have : x / M.ρd ≤ 1 / M.ρd := div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)
      have : 0 ≤ max T₀ 0 := le_max_right _ _
      have : (0 : ℝ) < 1 / M.ρd := by positivity
      linarith
    have hA_lt : A (t - x / M.ρd) < ε / (2 * K) := by
      have := hT₀ (t - x / M.ρd) hτ_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hsol.quiescent_nonneg _ hτ0)] at this
    have hbnd := hΩ_bound t ht1ρ x hx
    have : (M.ω 0 / M.ρd) * A (t - x / M.ρd) * Real.exp (M.b / M.ρd) = K * A (t - x / M.ρd) := by
      dsimp only [K]; ring
    rw [this] at hbnd
    have hlt : K * A (t - x / M.ρd) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hA_lt hK_pos
      have heq : K * (ε / (2 * K)) = ε / 2 := by field_simp [ne_of_gt hK_pos]
      linarith
    linarith
  have hΩ_c : ContinuousOn (fun x => Ω x t) (Icc 0 1) :=
    hsol.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hx, ht0⟩
  have hint_le := intervalIntegral.integral_mono_on zero_le_one
    (hΩ_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one) intervalIntegrable_const hΩ_le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hint_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hΩtot_nn]
  linarith

/-! ### Part 3: Instability for `ℛ > 1` — exponential escape below a threshold -/

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hf_cont : ContinuousOn f (Ici a))
    (hf_deriv : ∀ t, a < t → HasDerivAt f (f' t) t)
    (hf'_ge : ∀ t, a < t → 0 ≤ f' t) :
    MonotoneOn f (Ici a) := by
  have hanti := antitoneOn_of_hasDerivAt_nonpos hf_cont.neg
    (fun t ht => (hf_deriv t ht).neg) (fun t ht => neg_nonpos.mpr (hf'_ge t ht))
  intro t₁ ht₁ t₂ ht₂ hle
  exact neg_le_neg_iff.mp (hanti ht₁ ht₂ hle)

set_option maxHeartbeats 600000 in
-- Perturbed adjoint eigenfunctional W_ε(t) and continuity of charFun at e = 0.
private lemma exists_escape_threshold_of_one_lt_reproductionNumber (M : Model)
    (h : 1 < M.reproductionNumber) :
    ∃ ε > 0, ∀ A : ℝ → ℝ, ∀ Ω : ℝ → ℝ → ℝ, M.IsSolution A Ω → 0 < A 0 →
      ∃ t ≥ 0, ε ≤ A t + ∫ x in (0 : ℝ)..1, Ω x t := by
  have hρ : 0 < M.ρd := M.ρd_pos
  have hα0_cont : ContinuousOn (fun x => M.α x 0) (Icc 0 1) := continuousOn_α0 M
  have hα0_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < M.α x 0 := fun x hx => M.α_pos x hx 0 le_rfl
  obtain ⟨lam0, hroot0, _⟩ := existsUnique_charFun_eq_zero (b := M.b) hρ (M.ω_pos 0 le_rfl)
    hα0_cont hα0_pos
  have hlam0 : 0 < lam0 := (M.zero_eigenvalue_pos_iff hroot0).mpr h
  have hcf_neg : charFun M.ρd M.b (M.ω 0) (fun x => M.α x 0) (lam0 / 2) < 0 := by
    have hsm := strictMono_charFun (b := M.b) hρ (M.ω_pos 0 le_rfl) hα0_cont hα0_pos
    have hlt : lam0 / 2 < lam0 := by linarith
    simpa [hroot0] using hsm hlt
  -- Continuity of e ↦ charFun M.ρd M.b (M.ω e) (fun x => M.α x e) (lam0 / 2) at 0⁺.
  let cfAt : ℝ → ℝ := fun e => charFun M.ρd M.b (M.ω e) (fun x => M.α x e) (lam0 / 2)
  have hcf_cont : ContinuousWithinAt cfAt (Ici 0) 0 := by
    have h1 : ContinuousWithinAt (fun e => M.ρd * ((lam0 / 2) / M.ω e + 1)) (Ici 0) 0 :=
      continuousWithinAt_const.mul
        ((continuousWithinAt_const.div (M.ω_continuousOn 0 le_rfl)
          (ne_of_gt (M.ω_pos 0 le_rfl))).add continuousWithinAt_const)
    have h2 : ContinuousWithinAt
        (fun e => ∫ x in (0 : ℝ)..1, M.α x e *
          Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s e - lam0 / 2))) (Ici 0) 0 := by
      let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
      have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hα_K : ContinuousOn (Function.uncurry M.α) K :=
        M.α_continuousOn.mono fun p hp => ⟨hp.1, hp.2.1⟩
      obtain ⟨C_α0, hC_α0⟩ := exists_max_of_continuousOn zero_le_one hα0_cont
      set C_α : ℝ := max C_α0 0
      set E_max : ℝ := Real.exp ((M.b + C_α + lam0 / 2) / M.ρd)
      have hE_max_pos : 0 < E_max := Real.exp_pos _
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      have hα_uc : UniformContinuousOn (Function.uncurry M.α) K :=
        hK_comp.uniformContinuousOn_of_continuous hα_K
      set η₁ : ℝ := min 1
        (η / (2 * (E_max + (C_α + 1) * (1 / M.ρd) * E_max * Real.exp (1 / M.ρd) + 1)))
      have hη₁_pos : 0 < η₁ := by
        have : 0 ≤ C_α := le_max_right C_α0 0; positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hα_uc η₁ hη₁_pos
      refine ⟨min δ 1, by positivity, fun e he hdist => ?_⟩
      have he0 : 0 ≤ e := he
      have he1 : e ≤ 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg he0] at hdist
        exact le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))
      have heδ : e < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg he0] at hdist
        exact lt_of_lt_of_le hdist (min_le_left _ _)
      have hα_diff : ∀ x ∈ Icc (0 : ℝ) 1, |M.α x e - M.α x 0| < η₁ := fun x hx => by
        have hd : dist (x, e) (x, 0) < δ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg he0]
          exact max_lt hδ_pos heδ
        simpa [Real.dist_eq] using hδ (x, e) ⟨hx, ⟨he0, he1⟩⟩ (x, 0) ⟨hx, ⟨le_rfl, zero_le_one⟩⟩ hd
      have hαe_cont : ContinuousOn (fun x => M.α x e) (Icc 0 1) :=
        M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, he0⟩
      let Efun : ℝ → ℝ → ℝ := fun a x =>
        Real.exp ((1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s a - lam0 / 2))
      have hE_cont : ∀ a ≥ 0, ContinuousOn (Efun a) (Icc 0 1) := fun a ha => by
        have hcont : ContinuousOn (fun s => M.b - M.α s a - lam0 / 2) (Icc 0 1) :=
          (continuousOn_const.sub (M.α_continuousOn.comp
            (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ha⟩)).sub
            continuousOn_const
        exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((intervalIntegral.continuousOn_primitive_interval (μ := volume)
            (by rw [uIcc_of_le zero_le_one]; exact hcont.integrableOn_Icc)).mono
            (by rw [uIcc_of_le zero_le_one])))
      have hint_e : IntervalIntegrable (fun x => M.α x e * Efun e x) volume 0 1 :=
        (hαe_cont.mul (hE_cont e he0)).intervalIntegrable_of_Icc zero_le_one
      have hint_0 : IntervalIntegrable (fun x => M.α x 0 * Efun 0 x) volume 0 1 :=
        (hα0_cont.mul (hE_cont 0 le_rfl)).intervalIntegrable_of_Icc zero_le_one
      rw [Real.dist_eq, ← integral_sub hint_e hint_0]
      have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |M.α x e * Efun e x - M.α x 0 * Efun 0 x| ≤ η / 2 := by
        intro x hx
        have hα_le : ∀ a ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, M.α s a ≤ C_α := fun a ha s hs =>
          le_trans (le_trans ((M.α_strictAntiOn s hs).antitoneOn le_rfl ha ha) (hC_α0 s hs))
            (le_max_left _ _)
        have hE0_le : Efun 0 x ≤ E_max := by
          apply Real.exp_le_exp.mpr
          have hpt' : ∀ s ∈ Icc (0 : ℝ) x, |M.b - M.α s 0 - lam0 / 2| ≤ M.b + C_α + lam0 / 2 := by
            intro s hs
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hx.2⟩
            have h1 := M.α_pos s hs01 0 le_rfl
            have h2 := hα_le 0 le_rfl s hs01
            rw [abs_le]; constructor <;> linarith [M.b_pos]
          have habs := abs_integral_le_const_mul hx.1 hpt'
          have h1 : (∫ s in (0 : ℝ)..x, (M.b - M.α s 0 - lam0 / 2)) ≤
              (M.b + C_α + lam0 / 2) * 1 := by
            have := (abs_le.mp habs).2
            have hnn : 0 ≤ M.b + C_α + lam0 / 2 := by
              have := M.b_pos; have := le_max_right C_α0 0; positivity
            have : (M.b + C_α + lam0 / 2) * (x - 0) ≤ (M.b + C_α + lam0 / 2) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hx.2]) hnn
            linarith
          calc (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s 0 - lam0 / 2)
              ≤ (1 / M.ρd) * ((M.b + C_α + lam0 / 2) * 1) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (M.b + C_α + lam0 / 2) / M.ρd := by ring
        have hEe_le : Efun e x ≤ E_max := by
          apply Real.exp_le_exp.mpr
          have hpt' : ∀ s ∈ Icc (0 : ℝ) x, |M.b - M.α s e - lam0 / 2| ≤ M.b + C_α + lam0 / 2 := by
            intro s hs
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hx.2⟩
            have h1 := M.α_pos s hs01 e he0
            have h2 := hα_le e he0 s hs01
            rw [abs_le]; constructor <;> linarith [M.b_pos]
          have habs := abs_integral_le_const_mul hx.1 hpt'
          have h1 : (∫ s in (0 : ℝ)..x, (M.b - M.α s e - lam0 / 2)) ≤
              (M.b + C_α + lam0 / 2) * 1 := by
            have := (abs_le.mp habs).2
            have hnn : 0 ≤ M.b + C_α + lam0 / 2 := by
              have := M.b_pos; have := le_max_right C_α0 0; positivity
            have : (M.b + C_α + lam0 / 2) * (x - 0) ≤ (M.b + C_α + lam0 / 2) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hx.2]) hnn
            linarith
          calc (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s e - lam0 / 2)
              ≤ (1 / M.ρd) * ((M.b + C_α + lam0 / 2) * 1) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (M.b + C_α + lam0 / 2) / M.ρd := by ring
        -- Bound |Efun e x - Efun 0 x| ≤ E_max * exp(1 / ρd) * (1 / ρd) * η₁.
        set u1 := (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s e - lam0 / 2)
        set u0 := (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s 0 - lam0 / 2)
        have hu_diff : |u1 - u0| ≤ (1 / M.ρd) * η₁ := by
          have hi1 : IntervalIntegrable (fun s => M.b - M.α s e - lam0 / 2) volume 0 x :=
            (((continuousOn_const.sub hαe_cont).sub continuousOn_const).mono
              (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
          have hi0 : IntervalIntegrable (fun s => M.b - M.α s 0 - lam0 / 2) volume 0 x :=
            (((continuousOn_const.sub hα0_cont).sub continuousOn_const).mono
              (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
          have heq : u1 - u0 = (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.α s 0 - M.α s e) := by
            dsimp only [u1, u0]
            rw [← mul_sub, ← integral_sub hi1 hi0]
            congr 1; refine intervalIntegral.integral_congr fun s _ => by ring
          rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / M.ρd)]
          have hpt'' : ∀ s ∈ Icc (0 : ℝ) x, |M.α s 0 - M.α s e| ≤ η₁ := fun s hs => by
            rw [abs_sub_comm]
            exact le_of_lt (hα_diff s ⟨hs.1, le_trans hs.2 hx.2⟩)
          have hint_le := abs_integral_le_const_mul hx.1 hpt''
          have hx1 : x - 0 ≤ 1 := by linarith [hx.2]
          have h1 : η₁ * (x - 0) ≤ η₁ := by
            simpa using mul_le_mul_of_nonneg_left hx1 (le_of_lt hη₁_pos)
          exact mul_le_mul_of_nonneg_left (le_trans hint_le h1) (by positivity)
        have hE_diff : |Efun e x - Efun 0 x| ≤ E_max * Real.exp (1 / M.ρd) * ((1 / M.ρd) * η₁) := by
          have heq : Efun e x - Efun 0 x = Efun 0 x * (Real.exp (u1 - u0) - 1) := by
            change Real.exp u1 - Real.exp u0 = Real.exp u0 * (Real.exp (u1 - u0) - 1)
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
          rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
          -- |exp z - 1| ≤ |z| * exp |z| for all z ∈ ℝ.
          have hexp_lip : |Real.exp (u1 - u0) - 1| ≤ |u1 - u0| * Real.exp |u1 - u0| := by
            have h1 : ∀ z : ℝ, 0 ≤ z → Real.exp z - 1 ≤ z * Real.exp z := fun z hz => by
              have := Real.add_one_le_exp (-z)
              have hmul := mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos z))
              rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
              linarith
            rcases le_total 0 (u1 - u0) with hnn | hnp
            · rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hnn))]
              exact h1 (u1 - u0) hnn
            · rw [abs_of_nonpos hnp, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hnp))]
              have h2 := Real.add_one_le_exp (u1 - u0)
              have h3 : 1 ≤ Real.exp (-(u1 - u0)) := Real.one_le_exp (by linarith)
              nlinarith
          have hη₁_le1 : η₁ ≤ 1 := min_le_left _ _
          have hu_le1 : |u1 - u0| ≤ 1 / M.ρd := by
            have h1 := mul_le_mul_of_nonneg_left hη₁_le1 (by positivity : (0 : ℝ) ≤ 1 / M.ρd)
            linarith
          have hstep : |Real.exp (u1 - u0) - 1| ≤ Real.exp (1 / M.ρd) * ((1 / M.ρd) * η₁) :=
            le_trans hexp_lip (by
              calc |u1 - u0| * Real.exp |u1 - u0|
                  ≤ ((1 / M.ρd) * η₁) * Real.exp (1 / M.ρd) :=
                    mul_le_mul hu_diff (Real.exp_le_exp.mpr hu_le1) (le_of_lt (Real.exp_pos _))
                      (by positivity)
                _ = Real.exp (1 / M.ρd) * ((1 / M.ρd) * η₁) := mul_comm _ _)
          calc Efun 0 x * |Real.exp (u1 - u0) - 1|
              ≤ E_max * (Real.exp (1 / M.ρd) * ((1 / M.ρd) * η₁)) :=
                mul_le_mul hE0_le hstep (abs_nonneg _) (le_of_lt hE_max_pos)
            _ = E_max * Real.exp (1 / M.ρd) * ((1 / M.ρd) * η₁) := by ring
        have hdecomp : M.α x e * Efun e x - M.α x 0 * Efun 0 x =
            (M.α x e - M.α x 0) * Efun e x + M.α x 0 * (Efun e x - Efun 0 x) := by ring
        rw [hdecomp]
        have hterm1 : |(M.α x e - M.α x 0) * Efun e x| ≤ η₁ * E_max := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (le_of_lt (hα_diff x hx)) hEe_le
            (le_of_lt (Real.exp_pos _)) (le_of_lt hη₁_pos)
        have hterm2 : |M.α x 0 * (Efun e x - Efun 0 x)| ≤
            C_α * (E_max * Real.exp (1 / M.ρd) * ((1 / M.ρd) * η₁)) := by
          rw [abs_mul, abs_of_pos (M.α_pos x hx 0 le_rfl)]
          exact mul_le_mul (hα_le 0 le_rfl x hx) hE_diff (abs_nonneg _) (le_max_right C_α0 0)
        have hsum := le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
        have hη₁_le : η₁ * (E_max + (C_α + 1) * (1 / M.ρd) * E_max * Real.exp (1 / M.ρd) + 1) ≤
            η / 2 := by
          set D0 := E_max + (C_α + 1) * (1 / M.ρd) * E_max * Real.exp (1 / M.ρd) + 1
          have hD0_pos : 0 < D0 := by
            have : 0 ≤ C_α := le_max_right C_α0 0; positivity
          have hle : η₁ ≤ η / (2 * D0) := min_le_right _ _
          have hmul := (le_div_iff₀ (by positivity : 0 < 2 * D0)).mp hle
          linarith
        have hC_nn : 0 ≤ C_α := le_max_right C_α0 0
        have hpos_rest : 0 ≤ η₁ * (1 / M.ρd) * E_max * Real.exp (1 / M.ρd) := by positivity
        nlinarith
      have hint_le := abs_integral_le_const_mul zero_le_one hpt
      linarith
    exact h1.sub h2
  -- Pick ε ∈ (0, 1] with cfAt ε < 0 and M.α x 0 - M.α x ε ≤ lam0 / 4 on [0, 1].
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcf_cont (-cfAt 0)
    (by dsimp only [cfAt]; linarith [hcf_neg])
  have hα_K : ContinuousOn (Function.uncurry M.α) (Icc 0 1 ×ˢ Icc 0 1) :=
    M.α_continuousOn.mono fun p hp => ⟨hp.1, hp.2.1⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hα_K)
    (lam0 / 4) (by positivity)
  set ε : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hcfε_neg : cfAt ε < 0 := by
    have hlt := hδ₁ (le_of_lt hε_pos) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      have : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith)
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hαε_gap : ∀ x ∈ Icc (0 : ℝ) 1, M.α x 0 - M.α x ε ≤ lam0 / 4 := fun x hx => by
    have hd : dist (x, 0) (x, ε) < δ₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hε_pos]
      have : ε ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact max_lt hδ₂_pos (by linarith)
    have hlt := hδ₂ (x, 0) ⟨hx, ⟨le_rfl, zero_le_one⟩⟩ (x, ε) ⟨hx, ⟨le_of_lt hε_pos, hε_le1⟩⟩ hd
    rw [Real.dist_eq] at hlt
    exact le_trans (le_abs_self _) (le_of_lt hlt)
  -- Perturbed principal eigenvalue lam_ε > lam0 / 2.
  have hαε_cont : ContinuousOn (fun x => M.α x ε) (Icc 0 1) :=
    M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx => ⟨hx, le_of_lt hε_pos⟩
  have hαε_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < M.α x ε := fun x hx => M.α_pos x hx ε (le_of_lt hε_pos)
  have hωε_pos : 0 < M.ω ε := M.ω_pos ε (le_of_lt hε_pos)
  obtain ⟨lamε, hrootε, _⟩ := existsUnique_charFun_eq_zero (b := M.b) hρ hωε_pos hαε_cont hαε_pos
  have hlamε_gt : lam0 / 2 < lamε := by
    have hmono := strictMono_charFun (b := M.b) hρ hωε_pos hαε_cont hαε_pos
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    rw [hrootε] at this
    exact not_lt_of_ge this hcfε_neg
  -- Adjoint eigenfunction ψ_ε for (M.α · ε, M.ω ε, lamε).
  let Vε : ℝ → ℝ := fun x => (1 / M.ρd) * ∫ s in (0 : ℝ)..x, (M.b - M.α s ε - lamε)
  have hVε_cont : ContinuousOn Vε (Icc 0 1) := by
    have hcont : ContinuousOn (fun s => M.b - M.α s ε - lamε) (Icc 0 1) :=
      (continuousOn_const.sub hαε_cont).sub continuousOn_const
    exact continuousOn_const.mul
      ((intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact hcont.integrableOn_Icc)).mono
        (by rw [uIcc_of_le zero_le_one]))
  have hVε_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Vε ((1 / M.ρd) * (M.b - M.α x ε - lamε)) x :=
    fun x hx => (hasDerivAt_primitive_Icc zero_le_one
      ((continuousOn_const.sub hαε_cont).sub continuousOn_const) hx).const_mul _
  let gε : ℝ → ℝ := fun y => M.α y ε * Real.exp (Vε y)
  have hgε_cont : ContinuousOn gε (Icc 0 1) :=
    hαε_cont.mul (Real.continuous_exp.comp_continuousOn hVε_cont)
  let Iε : ℝ → ℝ := fun x => ∫ y in x..1, gε y
  have hIε_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      Iε x = (∫ y in (0 : ℝ)..1, gε y) - ∫ y in (0 : ℝ)..x, gε y := by
    intro x hx
    have hint : IntervalIntegrable gε volume 0 1 := hgε_cont.intervalIntegrable_of_Icc zero_le_one
    have hx_mem : x ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le hx.1 hx.2
    have hadd := integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hx_mem))
      (hint.mono_set (uIcc_subset_uIcc_right hx_mem))
    dsimp only [Iε]; linarith
  have hIε_cont : ContinuousOn Iε (Icc 0 1) := by
    have hprim : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, gε y) (Icc 0 1) :=
      (intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact hgε_cont.integrableOn_Icc)).mono
        (by rw [uIcc_of_le zero_le_one])
    exact (continuousOn_const.sub hprim).congr fun x hx => hIε_eq x hx
  have hIε_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Iε (-gε x) x := fun x hx =>
    ((hasDerivAt_primitive_Icc zero_le_one hgε_cont hx).const_sub
      (∫ y in (0 : ℝ)..1, gε y)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) fun z hz => hIε_eq z hz)
  let ψ : ℝ → ℝ := fun x => (1 / M.ρd) * Real.exp (-Vε x) * Iε x
  let ψ' : ℝ → ℝ := fun x => (-(M.b - M.α x ε - lamε) * ψ x - M.α x ε) / M.ρd
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hVε_cont.neg)).mul hIε_cont
  have hψ'_cont : ContinuousOn ψ' (Icc 0 1) :=
    ((((continuousOn_const.sub hαε_cont).sub continuousOn_const).neg.mul hψ_cont).sub
      hαε_cont).div_const M.ρd
  have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun z => (1 / M.ρd) * Real.exp (-Vε z))
        ((1 / M.ρd) * (Real.exp (-Vε x) * -((1 / M.ρd) * (M.b - M.α x ε - lamε)))) x :=
      ((hVε_deriv x hx).neg.exp).const_mul (1 / M.ρd)
    have hmul := h1.mul (hIε_deriv x hx)
    convert hmul using 1
    dsimp only [ψ', ψ, gε]
    have hcancel : Real.exp (-Vε x) * (M.α x ε * Real.exp (Vε x)) = M.α x ε := by
      rw [← mul_assoc, mul_comm (Real.exp (-Vε x)), mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    have h2 : (1 / M.ρd) * Real.exp (-Vε x) * -(M.α x ε * Real.exp (Vε x)) =
        -(1 / M.ρd) * M.α x ε := by
      calc (1 / M.ρd) * Real.exp (-Vε x) * -(M.α x ε * Real.exp (Vε x))
          = -(1 / M.ρd) * (Real.exp (-Vε x) * (M.α x ε * Real.exp (Vε x))) := by ring
        _ = -(1 / M.ρd) * M.α x ε := by rw [hcancel]
    rw [h2]
    field_simp [ne_of_gt hρ]
    ring
  have hψ1 : ψ 1 = 0 := by simp [ψ, Iε]
  have hψ0 : ψ 0 = lamε / M.ω ε + 1 := by
    have hroot' : ∫ x in (0 : ℝ)..1, gε x = M.ρd * (lamε / M.ω ε + 1) := by
      dsimp only [charFun] at hrootε
      dsimp only [gε, Vε]
      linarith
    have hV0 : Vε 0 = 0 := by simp [Vε]
    dsimp only [ψ, Iε]
    rw [hV0, neg_zero, Real.exp_zero, mul_one, hroot']
    field_simp [ne_of_gt hρ]
  have hψ_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ψ x := fun x hx => by
    have hI_nn : 0 ≤ Iε x := intervalIntegral.integral_nonneg hx.2 fun y hy =>
      mul_nonneg (le_of_lt (hαε_pos y ⟨by linarith [hx.1, hy.1], hy.2⟩))
        (le_of_lt (Real.exp_pos _))
    exact mul_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))) hI_nn
  obtain ⟨M_ψ0, hM_ψ0⟩ := exists_max_of_continuousOn zero_le_one hψ_cont
  set M_ψ : ℝ := max M_ψ0 0
  have hψ_le_M : ∀ x ∈ Icc (0 : ℝ) 1, ψ x ≤ M_ψ := fun x hx =>
    le_trans (hM_ψ0 x hx) (le_max_left _ _)
  -- Now prove escape for any solution with A 0 > 0.
  refine ⟨ε, hε_pos, fun A Ω hsol hA0 => ?_⟩
  by_contra hstay
  push Not at hstay
  let W : ℝ → ℝ := fun t => A t + ∫ x in (0 : ℝ)..1, ψ x * Ω x t
  have hW_cont : ContinuousOn W (Ici 0) := by
    refine hsol.continuousOn_quiescent.add ?_
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (t + 1)
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 * Ω p.1 p.2) K :=
      (hψ_cont.comp (continuousOn_fst (s := K)) fun p hp => hp.1).mul
        (hsol.continuousOn_proliferating.comp continuousOn_id fun p hp => ⟨hp.1, hp.2.1⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont)
      (η / 2) (by positivity)
    refine ⟨min δ 1, by positivity, fun s hs hdist => ?_⟩
    have hs_mem : s ∈ Icc 0 (t + 1) := ⟨hs, by
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2]⟩
    have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have hint_s : IntervalIntegrable (fun x => ψ x * Ω x s) volume 0 1 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, hs_mem⟩).intervalIntegrable_of_Icc zero_le_one
    have hint_t : IntervalIntegrable (fun x => ψ x * Ω x t) volume 0 1 :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, ht_mem⟩).intervalIntegrable_of_Icc zero_le_one
    rw [Real.dist_eq, ← integral_sub hint_s hint_t]
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x * Ω x s - ψ x * Ω x t| ≤ η / 2 := fun x hx =>
      le_of_lt (by
        have hd : dist (x, s) (x, t) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hδ_pos (lt_of_lt_of_le hdist (min_le_left _ _))
        simpa [Real.dist_eq] using hδ (x, s) ⟨hx, hs_mem⟩ (x, t) ⟨hx, ht_mem⟩ hd)
    have hint_le := abs_integral_le_const_mul zero_le_one hpt
    linarith
  -- W'(t) ≥ (lam0 / 4) * W(t) for all t > 0.
  let W' : ℝ → ℝ := fun t =>
    (-M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t + ∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t) +
      (M.ρd * ψ 0 * Ω 0 t +
        ∫ x in (0 : ℝ)..1, (M.ρd * ψ' x + (M.b - M.α x (A t)) * ψ x) * Ω x t)
  have hW_deriv : ∀ t, 0 < t → HasDerivAt W (W' t) t := fun t ht =>
    (hsol.hasDerivAt_quiescent t ht).add
      (hasDerivAt_weighted_integral M hsol hψ_cont hψ'_cont hψ_deriv hψ1 ht)
  have hW'_ge : ∀ t, 0 < t → (lam0 / 4) * W t ≤ W' t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hA_nn : 0 ≤ A t := hsol.quiescent_nonneg t ht0
    have hΩtot_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x t :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx => hsol.proliferating_nonneg t ht0 x hx
    have hstay_t := hstay t ht0
    have hA_lt : A t < ε := by linarith
    have hΩtot_lt : (∫ x in (0 : ℝ)..1, Ω x t) < ε := by linarith
    have hω_ge : M.ω ε ≤ M.ω (∫ x in (0 : ℝ)..1, Ω x t) :=
      M.ω_strictAntiOn.antitoneOn hΩtot_nn (le_of_lt hε_pos) (le_of_lt hΩtot_lt)
    have hbd := hsol.boundary t ht
    have htermA : (lam0 / 4) * A t ≤
        -M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t + M.ρd * ψ 0 * Ω 0 t := by
      rw [hbd, hψ0]
      have heq : -M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t +
          M.ρd * (lamε / M.ω ε + 1) * (M.ω (∫ x in (0 : ℝ)..1, Ω x t) / M.ρd * A t) =
          (lamε / M.ω ε) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) * A t := by
        field_simp [ne_of_gt hρ, ne_of_gt hωε_pos]; ring
      rw [heq]
      have hlamε_pos : 0 < lamε := by linarith
      have hcoef : lam0 / 4 ≤ (lamε / M.ω ε) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) := by
        have h1 : lamε ≤ (lamε / M.ω ε) * M.ω (∫ x in (0 : ℝ)..1, Ω x t) := by
          have := mul_le_mul_of_nonneg_left hω_ge (by positivity : 0 ≤ lamε / M.ω ε)
          rwa [div_mul_cancel₀ _ (ne_of_gt hωε_pos)] at this
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hA_nn
    have hΩ_cont_t : ContinuousOn (fun x => Ω x t) (Icc 0 1) :=
      hsol.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, ht0⟩
    have hαt_cont : ContinuousOn (fun x => M.α x (A t)) (Icc 0 1) :=
      M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hA_nn⟩
    have hint1 : IntervalIntegrable (fun x => M.α x (A t) * Ω x t) volume 0 1 :=
      (hαt_cont.mul hΩ_cont_t).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable
        (fun x => (M.ρd * ψ' x + (M.b - M.α x (A t)) * ψ x) * Ω x t) volume 0 1 :=
      ((((continuousOn_const.mul hψ'_cont).add
        ((continuousOn_const.sub hαt_cont).mul hψ_cont)).mul hΩ_cont_t).intervalIntegrable_of_Icc
        zero_le_one)
    have hint_ψ : IntervalIntegrable (fun x => (lam0 / 4) * (ψ x * Ω x t)) volume 0 1 :=
      ((continuousOn_const.mul (hψ_cont.mul hΩ_cont_t)).intervalIntegrable_of_Icc zero_le_one)
    have htermΩ : (lam0 / 4) * (∫ x in (0 : ℝ)..1, ψ x * Ω x t) ≤
        (∫ x in (0 : ℝ)..1, M.α x (A t) * Ω x t) +
          (∫ x in (0 : ℝ)..1, (M.ρd * ψ' x + (M.b - M.α x (A t)) * ψ x) * Ω x t) := by
      rw [← intervalIntegral.integral_const_mul, ← integral_add hint1 hint2]
      refine intervalIntegral.integral_mono_on zero_le_one hint_ψ (hint1.add hint2) fun x hx => ?_
      have halg : M.α x (A t) * Ω x t + (M.ρd * ψ' x + (M.b - M.α x (A t)) * ψ x) * Ω x t =
          (lamε * ψ x + (M.α x (A t) - M.α x ε) * (1 - ψ x)) * Ω x t := by
        dsimp only [ψ']
        field_simp [ne_of_gt hρ]
        ring
      rw [halg]
      have hα_ge : M.α x ε ≤ M.α x (A t) :=
        (M.α_strictAntiOn x hx).antitoneOn hA_nn (le_of_lt hε_pos) (le_of_lt hA_lt)
      have hα_le0 : M.α x (A t) ≤ M.α x 0 :=
        (M.α_strictAntiOn x hx).antitoneOn le_rfl hA_nn hA_nn
      have hcoef : (lam0 / 4) * ψ x ≤ lamε * ψ x + (M.α x (A t) - M.α x ε) * (1 - ψ x) := by
        rcases le_total (ψ x) 1 with hle1 | hge1
        · have hnn : 0 ≤ (M.α x (A t) - M.α x ε) * (1 - ψ x) :=
            mul_nonneg (by linarith) (by linarith)
          have h1 : (lam0 / 4) * ψ x ≤ lamε * ψ x :=
            mul_le_mul_of_nonneg_right (by linarith) (hψ_nonneg x hx)
          linarith
        · have hgap : M.α x (A t) - M.α x ε ≤ lam0 / 4 := by linarith [hαε_gap x hx]
          have h1 : -(M.α x (A t) - M.α x ε) * ψ x ≤ (M.α x (A t) - M.α x ε) * (1 - ψ x) := by
            have : (M.α x (A t) - M.α x ε) * (1 - ψ x) - (-(M.α x (A t) - M.α x ε) * ψ x) =
                M.α x (A t) - M.α x ε := by ring
            linarith
          have h2 : (lam0 / 4) * ψ x ≤ (lamε - (M.α x (A t) - M.α x ε)) * ψ x :=
            mul_le_mul_of_nonneg_right (by linarith) (hψ_nonneg x hx)
          linarith
      calc (lam0 / 4) * (ψ x * Ω x t) = ((lam0 / 4) * ψ x) * Ω x t := by ring
        _ ≤ (lamε * ψ x + (M.α x (A t) - M.α x ε) * (1 - ψ x)) * Ω x t :=
          mul_le_mul_of_nonneg_right hcoef (hsol.proliferating_nonneg t ht0 x hx)
    dsimp only [W, W']; linarith
  -- Hence t ↦ W(t) * exp(-(lam0 / 4) * t) is nondecreasing on [0, ∞).
  let Z : ℝ → ℝ := fun t => W t * Real.exp (-(lam0 / 4) * t)
  have hZ_cont : ContinuousOn Z (Ici 0) :=
    hW_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hZ_mono : MonotoneOn Z (Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg
      (f' := fun t => (W' t - (lam0 / 4) * W t) * Real.exp (-(lam0 / 4) * t)) hZ_cont
      (fun t ht => by
        have hd := (hW_deriv t ht).mul ((hasDerivAt_id t).const_mul (-(lam0 / 4))).exp
        have heq : W' t * Real.exp (-(lam0 / 4) * t) +
            W t * (Real.exp (-(lam0 / 4) * t) * (-(lam0 / 4) * 1)) =
            (W' t - (lam0 / 4) * W t) * Real.exp (-(lam0 / 4) * t) := by ring
        rw [← heq]
        exact hd)
      (fun t ht => mul_nonneg (by linarith [hW'_ge t ht]) (le_of_lt (Real.exp_pos _)))
  have hW0_ge : A 0 ≤ W 0 := by
    have : 0 ≤ ∫ x in (0 : ℝ)..1, ψ x * Ω x 0 :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx =>
        mul_nonneg (hψ_nonneg x hx) (hsol.proliferating_nonneg 0 le_rfl x hx)
    dsimp only [W]; linarith
  -- Choose t > 0 so A 0 * exp((lam0 / 4) * t) > (1 + M_ψ) * ε.
  have hM_ψ_nn : 0 ≤ M_ψ := le_max_right M_ψ0 0
  set T : ℝ := max 0 ((4 / lam0) * Real.log (((1 + M_ψ) * ε) / A 0 + 1)) + 1
  have hT_pos : 0 ≤ T := by
    linarith [le_max_left 0 ((4 / lam0) * Real.log (((1 + M_ψ) * ε) / A 0 + 1))]
  have hZ_ge : W 0 ≤ W T * Real.exp (-(lam0 / 4) * T) := by
    have := hZ_mono le_rfl hT_pos hT_pos
    simpa [Z] using this
  have hW_lo : A 0 * Real.exp ((lam0 / 4) * T) ≤ W T := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans hW0_ge hZ_ge)
      (le_of_lt (Real.exp_pos ((lam0 / 4) * T)))
    rw [mul_assoc, ← Real.exp_add] at hmul
    have : -(lam0 / 4) * T + (lam0 / 4) * T = 0 := by ring
    rwa [this, Real.exp_zero, mul_one] at hmul
  have hW_hi : W T ≤ (1 + M_ψ) * ε := by
    have hΩ_c : ContinuousOn (fun x => Ω x T) (Icc 0 1) :=
      hsol.continuousOn_proliferating.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, hT_pos⟩
    have hint_le : (∫ x in (0 : ℝ)..1, ψ x * Ω x T) ≤ M_ψ * ∫ x in (0 : ℝ)..1, Ω x T := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hψ_cont.mul hΩ_c).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul hΩ_c).intervalIntegrable_of_Icc zero_le_one) fun x hx =>
        mul_le_mul_of_nonneg_right (hψ_le_M x hx) (hsol.proliferating_nonneg T hT_pos x hx)
    have hstay_T := hstay T hT_pos
    have hA_nn := hsol.quiescent_nonneg T hT_pos
    have hΩ_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Ω x T :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx =>
        hsol.proliferating_nonneg T hT_pos x hx
    dsimp only [W]
    nlinarith
  have hexp_big : (1 + M_ψ) * ε < A 0 * Real.exp ((lam0 / 4) * T) := by
    have hT_ge : (4 / lam0) * Real.log (((1 + M_ψ) * ε) / A 0 + 1) < T := by
      linarith [le_max_right 0 ((4 / lam0) * Real.log (((1 + M_ψ) * ε) / A 0 + 1))]
    have harg_gt : Real.log (((1 + M_ψ) * ε) / A 0 + 1) < (lam0 / 4) * T := by
      have := mul_lt_mul_of_pos_left hT_ge (by positivity : 0 < lam0 / 4)
      have heq : (lam0 / 4) * ((4 / lam0) * Real.log (((1 + M_ψ) * ε) / A 0 + 1)) =
          Real.log (((1 + M_ψ) * ε) / A 0 + 1) := by field_simp [ne_of_gt hlam0]
      linarith
    have hpos_arg : 0 < ((1 + M_ψ) * ε) / A 0 + 1 := by positivity
    have hexp_gt : ((1 + M_ψ) * ε) / A 0 + 1 < Real.exp ((lam0 / 4) * T) := by
      rw [← Real.exp_log hpos_arg]
      exact Real.exp_lt_exp.mpr harg_gt
    have hmul := mul_lt_mul_of_pos_left hexp_gt hA0
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hA0), mul_one] at hmul
    linarith
  linarith

/-! ### Part 4: Characteristic operator and Tonelli solution existence -/

private lemma exists_matched_init (M : Model) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ c₀ > 0, c₀ < (M.ω 0 / M.ρd) * A₀ ∧ c₀ = (M.ω c₀ / M.ρd) * A₀ := by
  have hρ := M.ρd_pos
  have hω0 := M.ω_pos 0 le_rfl
  set c_hi : ℝ := (M.ω 0 / M.ρd) * A₀
  have hc_hi_pos : 0 < c_hi := by positivity
  let f : ℝ → ℝ := fun c => c - (M.ω c / M.ρd) * A₀
  have hf_cont : ContinuousOn f (Icc 0 c_hi) :=
    continuousOn_id.sub
      (((M.ω_continuousOn.mono fun c (hc : c ∈ Icc 0 c_hi) => hc.1).div_const M.ρd).mul
        continuousOn_const)
  have hf0 : f 0 < 0 := by dsimp only [f]; linarith
  have hfhi : 0 < f c_hi := by
    have hlt : M.ω c_hi < M.ω 0 := M.ω_strictAntiOn le_rfl (le_of_lt hc_hi_pos) hc_hi_pos
    have hdiv : M.ω c_hi / M.ρd < M.ω 0 / M.ρd := div_lt_div_of_pos_right hlt hρ
    have hmul : (M.ω c_hi / M.ρd) * A₀ < (M.ω 0 / M.ρd) * A₀ := mul_lt_mul_of_pos_right hdiv hA₀
    dsimp only [f, c_hi]; linarith
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f c_hi) := ⟨le_of_lt hf0, le_of_lt hfhi⟩
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Icc (le_of_lt hc_hi_pos) hf_cont hmem
  have hc₀_pos : 0 < c₀ := by
    rcases eq_or_lt_of_le hc₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hc₀_lt : c₀ < c_hi := by
    rcases eq_or_lt_of_le hc₀_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨c₀, hc₀_pos, hc₀_lt, by dsimp only [f] at hc₀_eq; linarith⟩

/-- Explicit proliferating density `Ω(x, t)` along characteristics from boundary `(A, Y)` and
constant initial profile `c₀`. -/
private noncomputable def charOmega (M : Model) (c₀ : ℝ) (A Y : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x ≤ M.ρd * t then
    (M.ω (Y (t - x / M.ρd)) / M.ρd) * A (t - x / M.ρd) *
      Real.exp (∫ u in (0 : ℝ)..(x / M.ρd),
        (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u))))
  else
    c₀ * Real.exp (∫ u in (0 : ℝ)..t,
      (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u)))

private lemma charOmega_nonneg (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ} (hc₀ : 0 ≤ c₀)
    (hA : ∀ s, 0 ≤ A s) (hY : ∀ s, 0 ≤ Y s) (x t : ℝ) :
    0 ≤ charOmega M c₀ A Y x t := by
  unfold charOmega
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt (M.ω_pos _ (hY _))) (le_of_lt M.ρd_pos))
      (hA _)) (le_of_lt (Real.exp_pos _))
  · exact mul_nonneg hc₀ (le_of_lt (Real.exp_pos _))

private lemma charOmega_zero_left (M : Model) (c₀ : ℝ) (A Y : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    charOmega M c₀ A Y 0 t = (M.ω (Y t) / M.ρd) * A t := by
  unfold charOmega
  split_ifs with h
  · simp
  · exact absurd (mul_nonneg (le_of_lt M.ρd_pos) ht) h

private lemma charOmega_zero_right (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ}
    (hmatch : c₀ = (M.ω (Y 0) / M.ρd) * A 0) {x : ℝ} (hx : 0 ≤ x) :
    charOmega M c₀ A Y x 0 = c₀ := by
  unfold charOmega
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm (by simpa using h) hx
    subst hx0; simp [hmatch]
  · simp

private lemma charOmega_seam (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ}
    (hmatch : c₀ = (M.ω (Y 0) / M.ρd) * A 0) {x t : ℝ} (heq : x = M.ρd * t) :
    (M.ω (Y (t - x / M.ρd)) / M.ρd) * A (t - x / M.ρd) *
        Real.exp (∫ u in (0 : ℝ)..(x / M.ρd),
          (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) =
      c₀ * Real.exp (∫ u in (0 : ℝ)..t,
        (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u))) := by
  have hdiv : x / M.ρd = t := by
    rw [heq, mul_div_cancel_left₀ _ (ne_of_gt M.ρd_pos)]
  rw [hdiv, sub_self, ← hmatch, heq, sub_self]
  simp

private lemma charOmega_shift (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ}
    (hA_cont : Continuous A) (hA_nn : ∀ s, 0 ≤ A s)
    {y t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (hy0 : 0 ≤ y)
    (hy1 : y + M.ρd * (t₂ - t₁) ≤ 1) :
    charOmega M c₀ A Y (y + M.ρd * (t₂ - t₁)) t₂ =
      charOmega M c₀ A Y y t₁ *
        Real.exp (∫ u in (0 : ℝ)..(t₂ - t₁), (M.b - M.α (y + M.ρd * u) (A (t₁ + u)))) := by
  have hρ := M.ρd_pos
  have hρne := ne_of_gt hρ
  have hcond : y + M.ρd * (t₂ - t₁) ≤ M.ρd * t₂ ↔ y ≤ M.ρd * t₁ := by
    constructor <;> intro h <;> linarith
  unfold charOmega
  by_cases hy : y ≤ M.ρd * t₁
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond.mpr hy) h),
      ite_eq_left_iff.mpr (fun h => absurd hy h)]
    have hdiv : (y + M.ρd * (t₂ - t₁)) / M.ρd = y / M.ρd + (t₂ - t₁) := by
      field_simp [hρne]
    have htau : t₂ - (y + M.ρd * (t₂ - t₁)) / M.ρd = t₁ - y / M.ρd := by
      rw [hdiv]; ring
    simp_rw [htau, hdiv]
    rw [mul_assoc (_ * A (t₁ - y / M.ρd)), ← Real.exp_add]
    congr 2
    let g : ℝ → ℝ := fun u => M.b - M.α (M.ρd * u) (A (t₁ - y / M.ρd + u))
    have hg_cont : ContinuousOn g (Icc 0 (y / M.ρd + (t₂ - t₁))) := by
      refine continuousOn_const.sub (M.α_continuousOn.comp
        ((continuousOn_const.mul continuousOn_id).prodMk
          (hA_cont.comp (continuous_const.add continuous_id)).continuousOn)
        fun u hu => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], show M.ρd * u ≤ 1 by
          have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
          have h2 : M.ρd * (y / M.ρd + (t₂ - t₁)) = y + M.ρd * (t₂ - t₁) := by
            field_simp [hρne]
          linarith⟩, hA_nn _⟩)
    have hint : IntervalIntegrable g volume 0 (y / M.ρd + (t₂ - t₁)) :=
      hg_cont.intervalIntegrable_of_Icc (by linarith [div_nonneg hy0 (le_of_lt hρ)])
    have hmid : y / M.ρd ∈ uIcc (0 : ℝ) (y / M.ρd + (t₂ - t₁)) :=
      Set.mem_uIcc_of_le (div_nonneg hy0 (le_of_lt hρ)) (by linarith)
    have hsplit := (integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hmid))
      (hint.mono_set (uIcc_subset_uIcc_right hmid))).symm
    rw [hsplit]
    congr 1
    have hsh := integral_comp_add_right g (y / M.ρd) (a := 0) (b := t₂ - t₁)
    simp only [zero_add, add_comm (t₂ - t₁)] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [g]
    have h1 : M.ρd * (u + y / M.ρd) = y + M.ρd * u := by field_simp [hρne]; ring
    have h2 : t₁ - y / M.ρd + (u + y / M.ρd) = t₁ + u := by ring
    rw [h1, h2]
  · have hy' : M.ρd * t₁ < y := not_le.mp hy
    rw [ite_eq_right_iff.mpr (fun h => absurd (hcond.mp h) hy),
      ite_eq_right_iff.mpr (fun h => absurd h hy),
      mul_assoc, ← Real.exp_add]
    congr 2
    have hdiff : y + M.ρd * (t₂ - t₁) - M.ρd * t₂ = y - M.ρd * t₁ := by ring
    rw [hdiff]
    let g : ℝ → ℝ := fun u => M.b - M.α (y - M.ρd * t₁ + M.ρd * u) (A u)
    have hg_cont : ContinuousOn g (Icc 0 t₂) := by
      refine continuousOn_const.sub (M.α_continuousOn.comp
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
          hA_cont.continuousOn)
        fun u hu => ⟨⟨show 0 ≤ y - M.ρd * t₁ + M.ρd * u by nlinarith [hu.1, hy'],
          show y - M.ρd * t₁ + M.ρd * u ≤ 1 by nlinarith [hu.2, hy1]⟩, hA_nn _⟩)
    have hint : IntervalIntegrable g volume 0 t₂ :=
      hg_cont.intervalIntegrable_of_Icc (le_trans ht₁ hle)
    have hmid : t₁ ∈ uIcc (0 : ℝ) t₂ := Set.mem_uIcc_of_le ht₁ hle
    have hsplit := (integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hmid))
      (hint.mono_set (uIcc_subset_uIcc_right hmid))).symm
    rw [hsplit]
    congr 1
    have hsh := integral_comp_add_right g t₁ (a := 0) (b := t₂ - t₁)
    simp only [zero_add, sub_add_cancel] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [g]
    have h1 : y - M.ρd * t₁ + M.ρd * (u + t₁) = y + M.ρd * u := by ring
    have h2 : u + t₁ = t₁ + u := add_comm _ _
    rw [h1, h2]

private lemma charOmega_transport (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ}
    (hA_cont : Continuous A) (hA_nn : ∀ s, 0 ≤ A s)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => charOmega M c₀ A Y (x + M.ρd * s) (t + s))
      ((M.b - M.α x (A t)) * charOmega M c₀ A Y x t) 0 := by
  have hρ := M.ρd_pos
  have hρne := ne_of_gt hρ
  have hcond : ∀ s : ℝ, x + M.ρd * s ≤ M.ρd * (t + s) ↔ x ≤ M.ρd * t := fun s => by
    constructor <;> intro h <;> linarith
  by_cases hxt : x ≤ M.ρd * t
  · have heq : (fun s => charOmega M c₀ A Y (x + M.ρd * s) (t + s)) =
        fun s => (M.ω (Y (t - x / M.ρd)) / M.ρd) * A (t - x / M.ρd) *
          Real.exp (∫ u in (0 : ℝ)..(x / M.ρd + s),
            (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) := by
      funext s
      unfold charOmega
      rw [ite_eq_left_iff.mpr (fun h => absurd ((hcond s).mpr hxt) h)]
      have hdiv : (x + M.ρd * s) / M.ρd = x / M.ρd + s := by field_simp [hρne]
      have htau : t + s - (x + M.ρd * s) / M.ρd = t - x / M.ρd := by rw [hdiv]; ring
      rw [htau, hdiv]
    rw [heq]
    have hval : charOmega M c₀ A Y x t =
        (M.ω (Y (t - x / M.ρd)) / M.ρd) * A (t - x / M.ρd) *
          Real.exp (∫ u in (0 : ℝ)..(x / M.ρd),
            (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) := by
      unfold charOmega; rw [ite_eq_left_iff.mpr (fun h => absurd hxt h)]
    rw [hval]
    let g : ℝ → ℝ := fun u => M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u))
    have hg_cont : ContinuousOn g (Icc 0 (1 / M.ρd)) := by
      refine continuousOn_const.sub (M.α_continuousOn.comp
        ((continuousOn_const.mul continuousOn_id).prodMk
          (hA_cont.comp (continuous_const.add continuous_id)).continuousOn)
        fun u hu => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], show M.ρd * u ≤ 1 by
          have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
          rwa [mul_div_cancel₀ _ hρne] at h1⟩, hA_nn _⟩)
    have hx_oo : x / M.ρd ∈ Ioo (0 : ℝ) (1 / M.ρd) :=
      ⟨div_pos hx.1 hρ, div_lt_div_of_pos_right hx.2 hρ⟩
    have hd_int : HasDerivAt (fun s => ∫ u in (0 : ℝ)..(x / M.ρd + s), g u) (g (x / M.ρd)) 0 := by
      have h1 := hasDerivAt_primitive_Icc (by positivity) hg_cont hx_oo
      have h2 := (by rwa [add_zero] : HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, g u)
        (g (x / M.ρd)) (x / M.ρd + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x / M.ρd))
      have h3 : ((fun y => ∫ u in (0 : ℝ)..y, g u) ∘ fun s => x / M.ρd + s) =
          fun s => ∫ u in (0 : ℝ)..(x / M.ρd + s), g u := rfl
      rw [h3, mul_one] at h2
      exact h2
    have hg_val : g (x / M.ρd) = M.b - M.α x (A t) := by
      dsimp only [g]
      rw [mul_div_cancel₀ _ hρne, sub_add_cancel]
    rw [hg_val] at hd_int
    have hd_all := (hd_int.exp).const_mul ((M.ω (Y (t - x / M.ρd)) / M.ρd) * A (t - x / M.ρd))
    convert hd_all using 1
    simp only [add_zero]
    ring
  · have hxt' : M.ρd * t < x := not_le.mp hxt
    have heq : (fun s => charOmega M c₀ A Y (x + M.ρd * s) (t + s)) =
        fun s => c₀ * Real.exp (∫ u in (0 : ℝ)..(t + s),
          (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u))) := by
      funext s
      unfold charOmega
      rw [ite_eq_right_iff.mpr (fun h => absurd ((hcond s).mp h) hxt)]
      have : x + M.ρd * s - M.ρd * (t + s) = x - M.ρd * t := by ring
      rw [this]
    rw [heq]
    have hval : charOmega M c₀ A Y x t =
        c₀ * Real.exp (∫ u in (0 : ℝ)..t,
          (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u))) := by
      unfold charOmega; rw [ite_eq_right_iff.mpr (fun h => absurd h hxt)]
    rw [hval]
    set t_hi : ℝ := (1 - (x - M.ρd * t)) / M.ρd
    have ht_lt : t < t_hi := by
      rw [lt_div_iff₀ hρ]; linarith [hx.2]
    let g : ℝ → ℝ := fun u => M.b - M.α (x - M.ρd * t + M.ρd * u) (A u)
    have hg_cont : ContinuousOn g (Icc 0 t_hi) := by
      refine continuousOn_const.sub (M.α_continuousOn.comp
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
          hA_cont.continuousOn)
        fun u hu => ⟨⟨show 0 ≤ x - M.ρd * t + M.ρd * u by nlinarith [hu.1, hxt'],
          show x - M.ρd * t + M.ρd * u ≤ 1 by
            have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
            have h2 : M.ρd * t_hi = 1 - (x - M.ρd * t) := by
              dsimp only [t_hi]; field_simp [hρne]
            linarith⟩, hA_nn _⟩)
    have hd_int : HasDerivAt (fun s => ∫ u in (0 : ℝ)..(t + s), g u) (g t) 0 := by
      have h1 := hasDerivAt_primitive_Icc (le_of_lt (lt_trans ht ht_lt)) hg_cont ⟨ht, ht_lt⟩
      have h2 := (by rwa [add_zero] : HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, g u)
        (g t) (t + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      have h3 : ((fun y => ∫ u in (0 : ℝ)..y, g u) ∘ fun s => t + s) =
          fun s => ∫ u in (0 : ℝ)..(t + s), g u := rfl
      rw [h3, mul_one] at h2
      exact h2
    have hg_val : g t = M.b - M.α x (A t) := by
      dsimp only [g]; congr 2; ring
    rw [hg_val] at hd_int
    have hd_all := (hd_int.exp).const_mul c₀
    convert hd_all using 1
    simp only [add_zero]
    ring

private lemma charOmega_continuousOn (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ}
    (hA_cont : Continuous A) (hY_cont : Continuous Y) (hA_nn : ∀ s, 0 ≤ A s)
    (hY_nn : ∀ s, 0 ≤ Y s) (hmatch : c₀ = (M.ω (Y 0) / M.ρd) * A 0) :
    ContinuousOn (Function.uncurry (charOmega M c₀ A Y)) (Icc 0 1 ×ˢ Ici 0) := by
  have hρ := M.ρd_pos
  have hρne := ne_of_gt hρ
  let F1 : ℝ × ℝ → ℝ := fun p =>
    (M.ω (Y (p.2 - p.1 / M.ρd)) / M.ρd) * A (p.2 - p.1 / M.ρd) *
      Real.exp (∫ u in (0 : ℝ)..(p.1 / M.ρd),
        (M.b - M.α (M.ρd * u) (A (p.2 - p.1 / M.ρd + u))))
  let F2 : ℝ × ℝ → ℝ := fun p =>
    c₀ * Real.exp (∫ u in (0 : ℝ)..p.2,
      (M.b - M.α (p.1 - M.ρd * p.2 + M.ρd * u) (A u)))
  let S1 : Set (ℝ × ℝ) := {p | p.1 ≤ M.ρd * p.2}
  let S2 : Set (ℝ × ℝ) := {p | M.ρd * p.2 ≤ p.1}
  have hS1_closed : IsClosed S1 := isClosed_le continuous_fst (continuous_const.mul continuous_snd)
  have hS2_closed : IsClosed S2 := isClosed_le (continuous_const.mul continuous_snd) continuous_fst
  have hF1_cont : ContinuousOn F1 (Icc 0 1 ×ˢ Ici 0 ∩ S1) := by
    have htau_cont : Continuous (fun p : ℝ × ℝ => p.2 - p.1 / M.ρd) :=
      continuous_snd.sub (continuous_fst.div_const M.ρd)
    have hfront : ContinuousOn
        (fun p : ℝ × ℝ => (M.ω (Y (p.2 - p.1 / M.ρd)) / M.ρd) * A (p.2 - p.1 / M.ρd))
        (Icc 0 1 ×ˢ Ici 0 ∩ S1) :=
      (((M.ω_continuousOn.comp (hY_cont.comp htau_cont).continuousOn
        fun p _ => hY_nn _).div_const M.ρd).mul (hA_cont.comp htau_cont).continuousOn)
    have hint_cont : ContinuousOn
        (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..(p.1 / M.ρd),
          (M.b - M.α (M.ρd * u) (A (p.2 - p.1 / M.ρd + u))))
        (Icc 0 1 ×ˢ Ici 0 ∩ S1) := by
      intro p hp
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set R : ℝ := p.2 + 2
      let K : Set (ℝ × ℝ) := Icc 0 (1 / M.ρd) ×ˢ Icc (-1) (R + 1 / M.ρd)
      let H : ℝ × ℝ → ℝ := fun q => M.b - M.α (M.ρd * q.1) (A (q.2 + q.1))
      have hH_cont : ContinuousOn H K :=
        continuousOn_const.sub (M.α_continuousOn.comp
          ((continuousOn_const.mul continuousOn_fst).prodMk
            (hA_cont.comp (continuous_snd.add continuous_fst)).continuousOn)
          fun q hq => ⟨⟨show 0 ≤ M.ρd * q.1 by nlinarith [hq.1.1], show M.ρd * q.1 ≤ 1 by
            have h1 := mul_le_mul_of_nonneg_left hq.1.2 (le_of_lt hρ)
            rwa [mul_div_cancel₀ _ hρne] at h1⟩, hA_nn _⟩)
      have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M_H0, hM_H0⟩ := hK_comp.exists_bound_of_continuousOn hH_cont
      set M_H : ℝ := max M_H0 0
      obtain ⟨δH, hδH_pos, hδH⟩ := Metric.uniformContinuousOn_iff.mp
        (hK_comp.uniformContinuousOn_of_continuous hH_cont)
        (ε / (2 * (1 / M.ρd + 1))) (by positivity)
      set δ : ℝ := min (min 1 (M.ρd * ε / (2 * (M_H + 1)))) (δH / (1 + 1 / M.ρd))
      have hδ_pos : 0 < δ := by
        have : 0 ≤ M_H := le_max_right M_H0 0; positivity
      refine ⟨δ, hδ_pos, fun q hq hdist => ?_⟩
      have hd_x : |q.1 - p.1| < δ := by
        have := lt_of_le_of_lt (le_max_left (dist q.1 p.1) (dist q.2 p.2)) hdist
        simpa [Real.dist_eq] using this
      have hd_t : |q.2 - p.2| < δ := by
        have := lt_of_le_of_lt (le_max_right (dist q.1 p.1) (dist q.2 p.2)) hdist
        simpa [Real.dist_eq] using this
      set τp := p.2 - p.1 / M.ρd
      set τq := q.2 - q.1 / M.ρd
      have hτ_diff : |τq - τp| < δH := by
        have h1 : τq - τp = (q.2 - p.2) - (q.1 - p.1) / M.ρd := by dsimp only [τq, τp]; ring
        rw [h1]
        have h2 : |(q.2 - p.2) - (q.1 - p.1) / M.ρd| ≤ |q.2 - p.2| + |q.1 - p.1| / M.ρd := by
          have := abs_sub (q.2 - p.2) ((q.1 - p.1) / M.ρd)
          rwa [abs_div, abs_of_pos hρ] at this
        have h3 : δ * (1 + 1 / M.ρd) ≤ δH := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have h4 : |q.1 - p.1| / M.ρd < δ / M.ρd := div_lt_div_of_pos_right hd_x hρ
        have h5 : δ + δ / M.ρd = δ * (1 + 1 / M.ρd) := by ring
        linarith
      have hpS : p.1 ≤ M.ρd * p.2 := hp.2
      have hqS : q.1 ≤ M.ρd * q.2 := hq.2
      have hτp_mem : τp ∈ Icc (-1) (R + 1 / M.ρd) := by
        have : 0 ≤ τp := by
          have h1 : p.1 / M.ρd ≤ p.2 := (div_le_iff₀ hρ).mpr (by linarith [hpS])
          dsimp only [τp]; linarith
        have : τp ≤ p.2 := by
          have : 0 ≤ p.1 / M.ρd := div_nonneg hp.1.1.1 (le_of_lt hρ)
          dsimp only [τp]; linarith
        exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / M.ρd by positivity]⟩
      have hτq_mem : τq ∈ Icc (-1) (R + 1 / M.ρd) := by
        have : 0 ≤ τq := by
          have h1 : q.1 / M.ρd ≤ q.2 := (div_le_iff₀ hρ).mpr (by linarith [hqS])
          dsimp only [τq]; linarith
        have : q.2 ≤ p.2 + 1 := by
          have : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith [(abs_lt.mp hd_t).2]
        have : τq ≤ q.2 := by
          have : 0 ≤ q.1 / M.ρd := div_nonneg hq.1.1.1 (le_of_lt hρ)
          dsimp only [τq]; linarith
        exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / M.ρd by positivity]⟩
      have hI_q : IntervalIntegrable (fun u => H (u, τq)) volume 0 (q.1 / M.ρd) :=
        (hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun u (hu : u ∈ Icc 0 (q.1 / M.ρd)) =>
          ⟨⟨hu.1, le_trans hu.2 (div_le_div_of_nonneg_right hq.1.1.2 (le_of_lt hρ))⟩,
            hτq_mem⟩).intervalIntegrable_of_Icc (div_nonneg hq.1.1.1 (le_of_lt hρ))
      have hI_p : IntervalIntegrable (fun u => H (u, τp)) volume 0 (p.1 / M.ρd) :=
        (hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun u (hu : u ∈ Icc 0 (p.1 / M.ρd)) =>
          ⟨⟨hu.1, le_trans hu.2 (div_le_div_of_nonneg_right hp.1.1.2 (le_of_lt hρ))⟩,
            hτp_mem⟩).intervalIntegrable_of_Icc (div_nonneg hp.1.1.1 (le_of_lt hρ))
      have hI_qp : IntervalIntegrable (fun u => H (u, τq)) volume 0 (p.1 / M.ρd) :=
        (hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun u (hu : u ∈ Icc 0 (p.1 / M.ρd)) =>
          ⟨⟨hu.1, le_trans hu.2 (div_le_div_of_nonneg_right hp.1.1.2 (le_of_lt hρ))⟩,
            hτq_mem⟩).intervalIntegrable_of_Icc (div_nonneg hp.1.1.1 (le_of_lt hρ))
      have hI_tail : IntervalIntegrable (fun u => H (u, τq)) volume (p.1 / M.ρd) (q.1 / M.ρd) :=
        (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => by
          rw [mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨le_trans (div_nonneg hp.1.1.1 (le_of_lt hρ)) h1,
              le_trans h2 (div_le_div_of_nonneg_right hq.1.1.2 (le_of_lt hρ))⟩, hτq_mem⟩
          · exact ⟨⟨le_trans (div_nonneg hq.1.1.1 (le_of_lt hρ)) h1,
              le_trans h2 (div_le_div_of_nonneg_right hp.1.1.2 (le_of_lt hρ))⟩,
              hτq_mem⟩).intervalIntegrable
      have hsplit : (∫ u in (0 : ℝ)..(q.1 / M.ρd), H (u, τq)) -
          (∫ u in (0 : ℝ)..(p.1 / M.ρd), H (u, τp)) =
          (∫ u in (0 : ℝ)..(p.1 / M.ρd), (H (u, τq) - H (u, τp))) +
          (∫ u in (p.1 / M.ρd)..(q.1 / M.ρd), H (u, τq)) := by
        rw [integral_sub hI_qp hI_p, ← integral_add_adjacent_intervals hI_qp hI_tail]
        ring
      rw [Real.dist_eq]
      change |(∫ u in (0 : ℝ)..(q.1 / M.ρd), H (u, τq)) -
          (∫ u in (0 : ℝ)..(p.1 / M.ρd), H (u, τp))| < ε
      rw [hsplit]
      have hpart1 : |∫ u in (0 : ℝ)..(p.1 / M.ρd), (H (u, τq) - H (u, τp))| ≤ ε / 2 := by
        have hpt : ∀ u ∈ Icc (0 : ℝ) (p.1 / M.ρd),
            |H (u, τq) - H (u, τp)| ≤ ε / (2 * (1 / M.ρd + 1)) := fun u hu => by
          have hu_mem : u ∈ Icc (0 : ℝ) (1 / M.ρd) :=
            ⟨hu.1, le_trans hu.2 (div_le_div_of_nonneg_right hp.1.1.2 (le_of_lt hρ))⟩
          have hd : dist (u, τq) (u, τp) < δH := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδH_pos hτ_diff
          simpa [Real.dist_eq] using
            le_of_lt (hδH (u, τq) ⟨hu_mem, hτq_mem⟩ (u, τp) ⟨hu_mem, hτp_mem⟩ hd)
        have hle := abs_integral_le_const_mul (div_nonneg hp.1.1.1 (le_of_lt hρ)) hpt
        have hp_le : p.1 / M.ρd - 0 ≤ 1 / M.ρd + 1 := by
          have := div_le_div_of_nonneg_right hp.1.1.2 (le_of_lt hρ); linarith
        have h1 : (ε / (2 * (1 / M.ρd + 1))) * (p.1 / M.ρd - 0) ≤
            (ε / (2 * (1 / M.ρd + 1))) * (1 / M.ρd + 1) :=
          mul_le_mul_of_nonneg_left hp_le (by positivity)
        have h2 : (ε / (2 * (1 / M.ρd + 1))) * (1 / M.ρd + 1) = ε / 2 := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < 1 / M.ρd + 1)]
        linarith
      have hpart2 : |∫ u in (p.1 / M.ρd)..(q.1 / M.ρd), H (u, τq)| < ε / 2 := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1 / M.ρd)
          (b := q.1 / M.ρd) (C := M_H) (f := fun u => H (u, τq)) (fun u hu => by
            have hu_mem : u ∈ uIcc (p.1 / M.ρd) (q.1 / M.ρd) := uIoc_subset_uIcc hu
            rw [mem_uIcc] at hu_mem
            have hu_in : u ∈ Icc (0 : ℝ) (1 / M.ρd) := by
              rcases hu_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨le_trans (div_nonneg hp.1.1.1 (le_of_lt hρ)) h1,
                  le_trans h2 (div_le_div_of_nonneg_right hq.1.1.2 (le_of_lt hρ))⟩
              · exact ⟨le_trans (div_nonneg hq.1.1.1 (le_of_lt hρ)) h1,
                  le_trans h2 (div_le_div_of_nonneg_right hp.1.1.2 (le_of_lt hρ))⟩
            exact le_trans (hM_H0 (u, τq) ⟨hu_in, hτq_mem⟩) (le_max_left _ _))
        rw [Real.norm_eq_abs] at hnorm
        have hsub : |q.1 / M.ρd - p.1 / M.ρd| = |q.1 - p.1| / M.ρd := by
          rw [← sub_div, abs_div, abs_of_pos hρ]
        rw [hsub] at hnorm
        have hδ_le : δ ≤ M.ρd * ε / (2 * (M_H + 1)) :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        have hM_nn : 0 ≤ M_H := le_max_right M_H0 0
        have h1 : M_H * (|q.1 - p.1| / M.ρd) < (M_H + 1) * (δ / M.ρd) := by
          have ha : |q.1 - p.1| / M.ρd < δ / M.ρd := div_lt_div_of_pos_right hd_x hρ
          have hb : M_H * (|q.1 - p.1| / M.ρd) ≤ M_H * (δ / M.ρd) :=
            mul_le_mul_of_nonneg_left (le_of_lt ha) hM_nn
          have hc : 0 < δ / M.ρd := div_pos hδ_pos hρ
          linarith
        have h2 : (M_H + 1) * (δ / M.ρd) ≤ ε / 2 := by
          have hm : (2 * (M_H + 1)) * δ ≤ M.ρd * ε :=
            by linarith [(le_div_iff₀ (by positivity : 0 < 2 * (M_H + 1))).mp hδ_le]
          have h3 : (M_H + 1) * (δ / M.ρd) * (2 * M.ρd) = (2 * (M_H + 1)) * δ := by
            field_simp [hρne]
          have h4 : (ε / 2) * (2 * M.ρd) = M.ρd * ε := by ring
          nlinarith
        linarith
      linarith [abs_add_le (∫ u in (0 : ℝ)..(p.1 / M.ρd), (H (u, τq) - H (u, τp)))
        (∫ u in (p.1 / M.ρd)..(q.1 / M.ρd), H (u, τq))]
    exact hfront.mul (Real.continuous_exp.comp_continuousOn hint_cont)
  have hF2_cont : ContinuousOn F2 (Icc 0 1 ×ˢ Ici 0 ∩ S2) := by
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K : Set (ℝ × ℝ) := Icc 0 (1 / M.ρd) ×ˢ Icc 0 1
    let H : ℝ × ℝ → ℝ := fun q => M.b - M.α (min 1 (max 0 (q.2 + M.ρd * q.1))) (A q.1)
    have hH_cont : ContinuousOn H K := by
      refine continuousOn_const.sub (M.α_continuousOn.comp
        (((continuous_const.min (continuous_const.max
          (continuous_snd.add (continuous_const.mul continuous_fst)))).continuousOn).prodMk
          (hA_cont.comp continuous_fst).continuousOn)
        fun q _ => ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, hA_nn _⟩)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M_H0, hM_H0⟩ := hK_comp.exists_bound_of_continuousOn hH_cont
    set M_H : ℝ := max M_H0 0
    obtain ⟨δH, hδH_pos, hδH⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hH_cont)
      (ε / (2 * (1 / M.ρd + 1))) (by positivity)
    set δ : ℝ := min (ε / (2 * (M_H + 1))) (δH / (1 + M.ρd))
    have hδ_pos : 0 < δ := by
      have : 0 ≤ M_H := le_max_right M_H0 0; positivity
    refine ⟨δ, hδ_pos, fun q hq hdist => ?_⟩
    have hd_x : |q.1 - p.1| < δ := by
      have := lt_of_le_of_lt (le_max_left (dist q.1 p.1) (dist q.2 p.2)) hdist
      simpa [Real.dist_eq] using this
    have hd_t : |q.2 - p.2| < δ := by
      have := lt_of_le_of_lt (le_max_right (dist q.1 p.1) (dist q.2 p.2)) hdist
      simpa [Real.dist_eq] using this
    set σp := p.1 - M.ρd * p.2
    set σq := q.1 - M.ρd * q.2
    have hpS : M.ρd * p.2 ≤ p.1 := hp.2
    have hqS : M.ρd * q.2 ≤ q.1 := hq.2
    have hp2_nn : 0 ≤ p.2 := hp.1.2
    have hq2_nn : 0 ≤ q.2 := hq.1.2
    have hσp_mem : σp ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hpS], by nlinarith [hp.1.1.2, hp2_nn]⟩
    have hσq_mem : σq ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hqS], by nlinarith [hq.1.1.2, hq2_nn]⟩
    have hp2_le : p.2 ≤ 1 / M.ρd := (le_div_iff₀ hρ).mpr (by linarith [hpS, hp.1.1.2])
    have hq2_le : q.2 ≤ 1 / M.ρd := (le_div_iff₀ hρ).mpr (by linarith [hqS, hq.1.1.2])
    have hσ_diff : |σq - σp| < δH := by
      have h1 : σq - σp = (q.1 - p.1) - M.ρd * (q.2 - p.2) := by dsimp only [σq, σp]; ring
      rw [h1]
      have h2 := abs_sub (q.1 - p.1) (M.ρd * (q.2 - p.2))
      rw [abs_mul, abs_of_pos hρ] at h2
      have h3 : δ * (1 + M.ρd) ≤ δH := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith
    have heq_p : (∫ u in (0 : ℝ)..p.2, (M.b - M.α (p.1 - M.ρd * p.2 + M.ρd * u) (A u))) =
        ∫ u in (0 : ℝ)..p.2, H (u, σp) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hp.1.2] at hu
      have h1 : 0 ≤ σp + M.ρd * u := by nlinarith [hσp_mem.1, hu.1]
      have h2 : σp + M.ρd * u ≤ 1 := by dsimp only [σp]; nlinarith [hp.1.1.2, hu.2]
      dsimp only [H]; rw [max_eq_right h1, min_eq_right h2]
    have heq_q : (∫ u in (0 : ℝ)..q.2, (M.b - M.α (q.1 - M.ρd * q.2 + M.ρd * u) (A u))) =
        ∫ u in (0 : ℝ)..q.2, H (u, σq) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hq.1.2] at hu
      have h1 : 0 ≤ σq + M.ρd * u := by nlinarith [hσq_mem.1, hu.1]
      have h2 : σq + M.ρd * u ≤ 1 := by dsimp only [σq]; nlinarith [hq.1.1.2, hu.2]
      dsimp only [H]; rw [max_eq_right h1, min_eq_right h2]
    rw [Real.dist_eq, heq_p, heq_q]
    have hI_p : IntervalIntegrable (fun u => H (u, σp)) volume 0 p.2 :=
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u (hu : u ∈ Icc 0 p.2) =>
        ⟨⟨hu.1, le_trans hu.2 hp2_le⟩, hσp_mem⟩).intervalIntegrable_of_Icc hp2_nn
    have hI_qp : IntervalIntegrable (fun u => H (u, σq)) volume 0 p.2 :=
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u (hu : u ∈ Icc 0 p.2) =>
        ⟨⟨hu.1, le_trans hu.2 hp2_le⟩, hσq_mem⟩).intervalIntegrable_of_Icc hp2_nn
    have hI_tail : IntervalIntegrable (fun u => H (u, σq)) volume p.2 q.2 :=
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => by
        rw [mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨le_trans hp.1.2 h1, le_trans h2 hq2_le⟩, hσq_mem⟩
        · exact ⟨⟨le_trans hq.1.2 h1, le_trans h2 hp2_le⟩, hσq_mem⟩).intervalIntegrable
    have hsplit : (∫ u in (0 : ℝ)..q.2, H (u, σq)) - (∫ u in (0 : ℝ)..p.2, H (u, σp)) =
        (∫ u in (0 : ℝ)..p.2, (H (u, σq) - H (u, σp))) + (∫ u in p.2..q.2, H (u, σq)) := by
      rw [integral_sub hI_qp hI_p, ← integral_add_adjacent_intervals hI_qp hI_tail]; ring
    rw [hsplit]
    have hpart1 : |∫ u in (0 : ℝ)..p.2, (H (u, σq) - H (u, σp))| ≤ ε / 2 := by
      have hpt : ∀ u ∈ Icc (0 : ℝ) p.2, |H (u, σq) - H (u, σp)| ≤ ε / (2 * (1 / M.ρd + 1)) :=
        fun u hu => by
          have hu_mem : u ∈ Icc (0 : ℝ) (1 / M.ρd) := ⟨hu.1, le_trans hu.2 hp2_le⟩
          have hd : dist (u, σq) (u, σp) < δH := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδH_pos hσ_diff
          simpa [Real.dist_eq] using
            le_of_lt (hδH (u, σq) ⟨hu_mem, hσq_mem⟩ (u, σp) ⟨hu_mem, hσp_mem⟩ hd)
      have hle := abs_integral_le_const_mul hp.1.2 hpt
      have hp_le : p.2 - 0 ≤ 1 / M.ρd + 1 := by linarith
      have h1 : (ε / (2 * (1 / M.ρd + 1))) * (p.2 - 0) ≤
          (ε / (2 * (1 / M.ρd + 1))) * (1 / M.ρd + 1) :=
        mul_le_mul_of_nonneg_left hp_le (by positivity)
      have h2 : (ε / (2 * (1 / M.ρd + 1))) * (1 / M.ρd + 1) = ε / 2 := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < 1 / M.ρd + 1)]
      linarith
    have hpart2 : |∫ u in p.2..q.2, H (u, σq)| < ε / 2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.2) (b := q.2)
        (C := M_H) (f := fun u => H (u, σq)) (fun u hu => by
          have hu_mem : u ∈ uIcc p.2 q.2 := uIoc_subset_uIcc hu
          rw [mem_uIcc] at hu_mem
          have hu_in : u ∈ Icc (0 : ℝ) (1 / M.ρd) := by
            rcases hu_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨le_trans hp.1.2 h1, le_trans h2 hq2_le⟩
            · exact ⟨le_trans hq.1.2 h1, le_trans h2 hp2_le⟩
          exact le_trans (hM_H0 (u, σq) ⟨hu_in, hσq_mem⟩) (le_max_left _ _))
      rw [Real.norm_eq_abs] at hnorm
      have hM_nn : 0 ≤ M_H := le_max_right M_H0 0
      have hδ_le : δ ≤ ε / (2 * (M_H + 1)) := min_le_left _ _
      have h1 : M_H * |q.2 - p.2| < (M_H + 1) * δ := by
        have hb : M_H * |q.2 - p.2| ≤ M_H * δ := mul_le_mul_of_nonneg_left (le_of_lt hd_t) hM_nn
        linarith
      have h2 : (M_H + 1) * δ ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * (M_H + 1))).mp hδ_le
        linarith
      linarith
    linarith [abs_add_le (∫ u in (0 : ℝ)..p.2, (H (u, σq) - H (u, σp)))
      (∫ u in p.2..q.2, H (u, σq))]
  -- Glue F1 on S1 and F2 on S2 across the seam x = ρd t.
  have hdom : Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) =
      (Icc 0 1 ×ˢ Ici 0 ∩ S1) ∪ (Icc 0 1 ×ˢ Ici 0 ∩ S2) := by
    ext p; simp only [mem_union, mem_inter_iff, S1, S2, mem_ofPred_eq]
    exact ⟨fun hp => (le_total p.1 (M.ρd * p.2)).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩),
      fun h => h.elim And.left And.left⟩
  have hF1_eq : EqOn (Function.uncurry (charOmega M c₀ A Y)) F1 (Icc 0 1 ×ˢ Ici 0 ∩ S1) :=
    fun p hp => by
      simp only [Function.uncurry, charOmega, F1]
      exact ite_eq_left_iff.mpr (fun h => absurd hp.2 h)
  have hF2_eq : EqOn (Function.uncurry (charOmega M c₀ A Y)) F2 (Icc 0 1 ×ˢ Ici 0 ∩ S2) :=
    fun p hp => by
      simp only [Function.uncurry, charOmega, F2]
      split_ifs with h
      · exact charOmega_seam M hmatch (le_antisymm h hp.2)
      · rfl
  rw [hdom]
  refine ContinuousOn.union_of_isClosed (hF1_cont.congr hF1_eq) (hF2_cont.congr hF2_eq) ?_ ?_
  · exact (isClosed_Icc.prod isClosed_Ici).inter hS1_closed
  · exact (isClosed_Icc.prod isClosed_Ici).inter hS2_closed

private lemma charOmega_congr (M : Model) {c₀ : ℝ} {A₁ Y₁ A₂ Y₂ : ℝ → ℝ} {T : ℝ}
    (hA : ∀ s ≤ T, A₁ s = A₂ s) (hY : ∀ s ≤ T, Y₁ s = Y₂ s)
    {x t : ℝ} (hx : 0 ≤ x) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    charOmega M c₀ A₁ Y₁ x t = charOmega M c₀ A₂ Y₂ x t := by
  have hρ := M.ρd_pos
  have hxρ : 0 ≤ x / M.ρd := div_nonneg hx (le_of_lt hρ)
  unfold charOmega
  split_ifs
  · have htau : t - x / M.ρd ≤ T := by linarith
    rw [hY _ htau, hA _ htau]
    congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hxρ] at hu
    rw [hA _ (by linarith [hu.2])]
  · congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht0] at hu
    rw [hA _ (by linarith [hu.2])]

private lemma charOmega_bound (M : Model) {c₀ : ℝ} {A Y : ℝ → ℝ}
    (_hc₀ : 0 ≤ c₀) (hA_cont : Continuous A) (hA_nn : ∀ s, 0 ≤ A s) (hY_nn : ∀ s, 0 ≤ Y s)
    {B : ℝ} (hB_nn : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) (hA_le : ∀ s ≤ t, A s ≤ B)
    (hc₀_le : c₀ ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    charOmega M c₀ A Y x t ≤ (1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd) * B := by
  have hρ := M.ρd_pos
  have hb := M.b_pos
  have hω0 := M.ω_pos 0 le_rfl
  unfold charOmega
  split_ifs with hxt
  · have hxρ : 0 ≤ x / M.ρd := div_nonneg hx.1 (le_of_lt hρ)
    have hω_le : M.ω (Y (t - x / M.ρd)) ≤ M.ω 0 :=
      M.ω_strictAntiOn.antitoneOn le_rfl (hY_nn _) (hY_nn _)
    have hA_b : A (t - x / M.ρd) ≤ B := hA_le _ (by linarith)
    have hint_le : (∫ u in (0 : ℝ)..(x / M.ρd),
        (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) ≤ M.b / M.ρd := by
      have hcont : ContinuousOn (fun u => M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))
          (Icc 0 (x / M.ρd)) :=
        continuousOn_const.sub (M.α_continuousOn.comp
          ((continuousOn_const.mul continuousOn_id).prodMk
            (hA_cont.comp (continuous_const.add continuous_id)).continuousOn)
          fun u (hu : u ∈ Icc 0 (x / M.ρd)) => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], by
            have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
            rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1
            exact h1.trans hx.2⟩, hA_nn _⟩)
      have hle := intervalIntegral.integral_mono_on hxρ
        (hcont.intervalIntegrable_of_Icc (μ := volume) hxρ)
        (intervalIntegrable_const (c := M.b))
        fun u hu => by
          have hxu : M.ρd * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by
            have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
            rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1
            exact h1.trans hx.2⟩
          linarith [M.α_pos (M.ρd * u) hxu (A (t - x / M.ρd + u)) (hA_nn _)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      have hx_le : x / M.ρd ≤ 1 / M.ρd := div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)
      have h1 : x / M.ρd * M.b ≤ (1 / M.ρd) * M.b := mul_le_mul_of_nonneg_right hx_le (le_of_lt hb)
      exact le_trans hle (le_trans h1 (le_of_eq (by ring)))
    have h1 : M.ω (Y (t - x / M.ρd)) / M.ρd * A (t - x / M.ρd) ≤ (M.ω 0 / M.ρd) * B :=
      mul_le_mul (div_le_div_of_nonneg_right hω_le (le_of_lt hρ)) hA_b (hA_nn _) (by positivity)
    have h2 : M.ω (Y (t - x / M.ρd)) / M.ρd * A (t - x / M.ρd) *
        Real.exp (∫ u in (0 : ℝ)..(x / M.ρd),
          (M.b - M.α (M.ρd * u) (A (t - x / M.ρd + u)))) ≤
        (M.ω 0 / M.ρd) * B * Real.exp (M.b / M.ρd) :=
      mul_le_mul h1 (Real.exp_le_exp.mpr hint_le) (le_of_lt (Real.exp_pos _)) (by positivity)
    have h3 : (M.ω 0 / M.ρd) * B * Real.exp (M.b / M.ρd) ≤
        (1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd) * B := by
      have : 0 ≤ Real.exp (M.b / M.ρd) * B := mul_nonneg (le_of_lt (Real.exp_pos _)) hB_nn
      linarith [show (1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd) * B -
        (M.ω 0 / M.ρd) * B * Real.exp (M.b / M.ρd) = Real.exp (M.b / M.ρd) * B by ring]
    linarith
  · have hxt' : M.ρd * t < x := not_le.mp hxt
    have ht_le : t ≤ 1 / M.ρd := (le_div_iff₀ hρ).mpr (by linarith [hx.2])
    have hint_le : (∫ u in (0 : ℝ)..t,
        (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u))) ≤ M.b / M.ρd := by
      have hcont : ContinuousOn (fun u => M.b - M.α (x - M.ρd * t + M.ρd * u) (A u)) (Icc 0 t) :=
        continuousOn_const.sub (M.α_continuousOn.comp
          ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
            hA_cont.continuousOn)
          fun u (hu : u ∈ Icc 0 t) => ⟨⟨show 0 ≤ x - M.ρd * t + M.ρd * u by nlinarith [hu.1, hxt'],
            show x - M.ρd * t + M.ρd * u ≤ 1 by nlinarith [hu.2, hx.2]⟩, hA_nn _⟩)
      have hle := intervalIntegral.integral_mono_on ht
        (hcont.intervalIntegrable_of_Icc (μ := volume) ht)
        (intervalIntegrable_const (c := M.b))
        fun u hu => by
          have hxu : x - M.ρd * t + M.ρd * u ∈ Icc (0 : ℝ) 1 :=
            ⟨by nlinarith [hu.1, hxt'], by nlinarith [hu.2, hx.2]⟩
          linarith [M.α_pos _ hxu (A u) (hA_nn _)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      have h1 : t * M.b ≤ (1 / M.ρd) * M.b := mul_le_mul_of_nonneg_right ht_le (le_of_lt hb)
      exact le_trans hle (le_trans h1 (le_of_eq (by ring)))
    have h2 : c₀ * Real.exp (∫ u in (0 : ℝ)..t, (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u))) ≤
        B * Real.exp (M.b / M.ρd) :=
      mul_le_mul hc₀_le (Real.exp_le_exp.mpr hint_le) (le_of_lt (Real.exp_pos _)) hB_nn
    have h3 : 0 ≤ (M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd) * B := by positivity
    linarith [show (1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd) * B -
      B * Real.exp (M.b / M.ρd) = (M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd) * B by ring]

private lemma continuousOn_integral_01 {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Ici 0)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..1, F (x, t)) (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (t + 1)
  have hFK : ContinuousOn F K := hF.mono fun p hp => ⟨hp.1, hp.2.1⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFK)
    (ε / 2) (by positivity)
  refine ⟨min δ 1, by positivity, fun s hs hdist => ?_⟩
  have hs_mem : s ∈ Icc 0 (t + 1) := ⟨hs, by
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2]⟩
  have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have hint_s : IntervalIntegrable (fun x => F (x, s)) volume 0 1 :=
    (hFK.comp (continuousOn_id.prodMk continuousOn_const)
      fun x (hx : x ∈ Icc 0 1) => ⟨hx, hs_mem⟩).intervalIntegrable_of_Icc zero_le_one
  have hint_t : IntervalIntegrable (fun x => F (x, t)) volume 0 1 :=
    (hFK.comp (continuousOn_id.prodMk continuousOn_const)
      fun x (hx : x ∈ Icc 0 1) => ⟨hx, ht_mem⟩).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← integral_sub hint_s hint_t]
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |F (x, s) - F (x, t)| ≤ ε / 2 := fun x hx =>
    le_of_lt (by
      have hd : dist (x, s) (x, t) < δ := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ_pos (lt_of_lt_of_le hdist (min_le_left _ _))
      simpa [Real.dist_eq] using hδ (x, s) ⟨hx, hs_mem⟩ (x, t) ⟨hx, ht_mem⟩ hd)
  have hle := abs_integral_le_const_mul zero_le_one hpt
  linarith

private lemma continuous_piecewise_three {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : ContinuousOn g (Icc a b)) (hga : g a = f a) :
    Continuous (fun t => if t ≤ a then f t else if t ≤ b then g t else g b) := by
  let h : ℝ → ℝ := fun t => if t ≤ a then f t else if t ≤ b then g t else g b
  have h1 : ContinuousOn h (Iic a) := hf.continuousOn.congr fun t ht => by
    dsimp only [h]; exact ite_eq_left_iff.mpr fun hc => absurd ht hc
  have h2 : ContinuousOn h (Icc a b) := hg.congr fun t ht => by
    dsimp only [h]
    split_ifs with hta htb
    · have : t = a := le_antisymm hta ht.1
      subst this; exact hga.symm
    · rfl
    · exact absurd ht.2 htb
  have h3 : ContinuousOn h (Ici b) := (continuousOn_const (c := g b)).congr fun t ht => by
    dsimp only [h]
    split_ifs with hta htb
    · have ht_eq : t = b := le_antisymm (le_trans hta hab) ht
      have hab_eq : a = b := le_antisymm hab (by linarith)
      rw [ht_eq, ← hab_eq]; exact hga.symm
    · have ht_eq : t = b := le_antisymm htb ht
      rw [ht_eq]
    · rfl
  have h12 : ContinuousOn h (Iic a ∪ Icc a b) :=
    ContinuousOn.union_of_isClosed h1 h2 isClosed_Iic isClosed_Icc
  have h123 : ContinuousOn h ((Iic a ∪ Icc a b) ∪ Ici b) :=
    ContinuousOn.union_of_isClosed h12 h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Iic a ∪ Icc a b) ∪ Ici b = univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total t a with hta | hta
    · exact Or.inl (Or.inl hta)
    · rcases le_total t b with htb | htb
      · exact Or.inl (Or.inr ⟨hta, htb⟩)
      · exact Or.inr htb
  rw [huniv] at h123
  exact continuousOn_univ.mp h123

set_option maxHeartbeats 600000 in
-- Inductive Tonelli delayed characteristic construction with integral equations & Grönwall bound.
private lemma tonelli_approx (M : Model) {A₀ c₀ C_α : ℝ} (hA₀ : 0 < A₀) (hc₀ : 0 < c₀)
    (hmatch : c₀ = (M.ω c₀ / M.ρd) * A₀) (hC_α_nn : 0 ≤ C_α)
    (hC_α : ∀ x ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0, M.α x a ≤ C_α) {h : ℝ} (hh : 0 < h) :
    ∃ A Y : ℝ → ℝ,
      Continuous A ∧ Continuous Y ∧
      (∀ t, 0 ≤ A t) ∧ (∀ t, 0 ≤ Y t) ∧
      (∀ t ≤ 0, A t = A₀) ∧ (∀ t ≤ 0, Y t = c₀) ∧
      (∀ t, A t ≤ (A₀ + c₀) * Real.exp (C_α * ((1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd)) *
        max t 0)) ∧
      (∀ t ≥ 0, Y t = ∫ x in (0 : ℝ)..1,
        charOmega M c₀ (fun s => A (s - h)) (fun s => Y (s - h)) x t) ∧
      (∀ t ≥ 0, A t = A₀ + ∫ s in (0 : ℝ)..t,
        (-M.ω (Y (s - h)) * A s +
          ∫ x in (0 : ℝ)..1,
            M.α x (A (s - h)) *
              charOmega M c₀ (fun u => A (u - h)) (fun u => Y (u - h)) x s)) := by
  set K₀ : ℝ := (1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd)
  have hK₀_pos : 0 < K₀ := by have := M.ω_pos 0 le_rfl; have := M.ρd_pos; positivity
  let Inv (k : ℕ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
    Continuous p.1 ∧ Continuous p.2 ∧
    (∀ t, 0 ≤ p.1 t) ∧ (∀ t, 0 ≤ p.2 t) ∧
    (∀ t ≤ 0, p.1 t = A₀) ∧ (∀ t ≤ 0, p.2 t = c₀) ∧
    (∀ t ≤ (k : ℝ) * h, p.1 t ≤ (A₀ + c₀) * Real.exp (C_α * K₀ * max t 0)) ∧
    (∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), p.2 t = ∫ x in (0 : ℝ)..1,
      charOmega M c₀ (fun s => p.1 (s - h)) (fun s => p.2 (s - h)) x t) ∧
    (∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), p.1 t = A₀ + ∫ s in (0 : ℝ)..t,
      (-M.ω (p.2 (s - h)) * p.1 s +
        ∫ x in (0 : ℝ)..1, M.α x (p.1 (s - h)) *
          charOmega M c₀ (fun u => p.1 (u - h)) (fun u => p.2 (u - h)) x s))
  -- Step function extending an invariant state from k * h to (k + 1) * h.
  let stepFn (k : ℕ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
    let A := p.1
    let Y := p.2
    let Adel : ℝ → ℝ := fun s => A (s - h)
    let Ydel : ℝ → ℝ := fun s => Y (s - h)
    let Ωdel : ℝ → ℝ → ℝ := charOmega M c₀ Adel Ydel
    let Ystep : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..1, Ωdel x t
    let Rstep : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..1, M.α x (Adel s) * Ωdel x s
    let IW : ℝ → ℝ := fun t => ∫ s in ((k : ℝ) * h)..t, M.ω (Ydel s)
    let Astep : ℝ → ℝ := fun t =>
      Real.exp (-IW t) * (A ((k : ℝ) * h) + ∫ s in ((k : ℝ) * h)..t, Real.exp (IW s) * Rstep s)
    (fun t => if t ≤ (k : ℝ) * h then A t else if t ≤ ((k + 1 : ℕ) : ℝ) * h then Astep t
        else Astep (((k + 1 : ℕ) : ℝ) * h),
     fun t => if t ≤ (k : ℝ) * h then Y t else if t ≤ ((k + 1 : ℕ) : ℝ) * h then Ystep t
        else Ystep (((k + 1 : ℕ) : ℝ) * h))
  let iter : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := Nat.rec (fun _ => A₀, fun _ => c₀) stepFn
  have hagree : ∀ k : ℕ, ∀ t ≤ (k : ℝ) * h,
      (iter (k + 1)).1 t = (iter k).1 t ∧ (iter (k + 1)).2 t = (iter k).2 t := fun k t ht => by
    change (if t ≤ (k : ℝ) * h then (iter k).1 t else _) = (iter k).1 t ∧
      (if t ≤ (k : ℝ) * h then (iter k).2 t else _) = (iter k).2 t
    exact ⟨ite_eq_left_iff.mpr fun hc => absurd ht hc, ite_eq_left_iff.mpr fun hc => absurd ht hc⟩
  have hinv : ∀ k : ℕ, Inv k (iter k) := by
    intro k; induction k with
    | zero =>
      refine ⟨continuous_const, continuous_const, fun _ => le_of_lt hA₀, fun _ => le_of_lt hc₀,
        fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro t ht
        have h0 : max t 0 = 0 := max_eq_right (by simpa using ht)
        rw [h0, mul_zero, Real.exp_zero, mul_one]; change A₀ ≤ A₀ + c₀; linarith
      · intro t ht
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        have heq : ∀ x ∈ Icc (0 : ℝ) 1,
            charOmega M c₀ (fun _ => A₀) (fun _ => c₀) x 0 = c₀ := fun x hx =>
          charOmega_zero_right M hmatch hx.1
        have hint : (∫ x in (0 : ℝ)..1, charOmega M c₀ (fun _ => A₀) (fun _ => c₀) x 0) =
            ∫ _ in (0 : ℝ)..1, c₀ := intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le zero_le_one] at hx; exact heq x hx
        change c₀ = ∫ x in (0 : ℝ)..1, charOmega M c₀ (fun _ => A₀) (fun _ => c₀) x 0
        rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      · intro t ht
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0; dsimp only [iter]; simp
    | succ k ih =>
      rcases ih with ⟨hAc, hYc, hAnn, hYnn, hA0, hY0, hAbdd, hYeq, hAeq⟩
      set A := (iter k).1
      set Y := (iter k).2
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh)
      have hab : a < b := by
        dsimp only [a, b]; push_cast; linarith
      set Adel : ℝ → ℝ := fun s => A (s - h)
      set Ydel : ℝ → ℝ := fun s => Y (s - h)
      have hAdel_c : Continuous Adel := hAc.comp (continuous_id.sub continuous_const)
      have hYdel_c : Continuous Ydel := hYc.comp (continuous_id.sub continuous_const)
      have hAdel_nn : ∀ s, 0 ≤ Adel s := fun s => hAnn _
      have hYdel_nn : ∀ s, 0 ≤ Ydel s := fun s => hYnn _
      have hmatch_del : c₀ = (M.ω (Ydel 0) / M.ρd) * Adel 0 := by
        dsimp only [Adel, Ydel]; rw [zero_sub, hA0 (-h) (by linarith), hY0 (-h) (by linarith)]
        exact hmatch
      set Ωdel : ℝ → ℝ → ℝ := charOmega M c₀ Adel Ydel
      have hΩdel_c : ContinuousOn (Function.uncurry Ωdel) (Icc 0 1 ×ˢ Ici 0) :=
        charOmega_continuousOn M hAdel_c hYdel_c hAdel_nn hYdel_nn hmatch_del
      set Ystep : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..1, Ωdel x t
      set Rstep : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..1, M.α x (Adel s) * Ωdel x s
      set IW : ℝ → ℝ := fun t => ∫ s in a..t, M.ω (Ydel s)
      set Astep : ℝ → ℝ := fun t =>
        Real.exp (-IW t) * (A a + ∫ s in a..t, Real.exp (IW s) * Rstep s)
      have hYstep_c : ContinuousOn Ystep (Ici 0) := continuousOn_integral_01 hΩdel_c
      have hR_integrand_c : ContinuousOn (fun p : ℝ × ℝ => M.α p.1 (Adel p.2) * Ωdel p.1 p.2)
          (Icc 0 1 ×ˢ Ici 0) :=
        (M.α_continuousOn.comp
          ((continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))).prodMk
            (hAdel_c.comp continuous_snd).continuousOn)
          fun p hp => ⟨hp.1, hAdel_nn _⟩).mul hΩdel_c
      have hRstep_c : ContinuousOn Rstep (Ici 0) := continuousOn_integral_01 hR_integrand_c
      have hRstep_nn : ∀ s ≥ 0, 0 ≤ Rstep s := fun s _ =>
        intervalIntegral.integral_nonneg zero_le_one fun x hx =>
          mul_nonneg (le_of_lt (M.α_pos x hx _ (hAdel_nn _)))
            (charOmega_nonneg M (le_of_lt hc₀) hAdel_nn hYdel_nn x s)
      have hW_c : Continuous (fun s => M.ω (Ydel s)) :=
        continuousOn_univ.mp (M.ω_continuousOn.comp hYdel_c.continuousOn fun s _ => hYdel_nn _)
      have hIW_c : ContinuousOn IW (Icc a b) :=
        (intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rw [uIcc_of_le (le_of_lt hab)]; exact hW_c.continuousOn.integrableOn_Icc)).mono
          (by rw [uIcc_of_le (le_of_lt hab)])
      have hIW_deriv : ∀ t ∈ Ioo a b, HasDerivAt IW (M.ω (Ydel t)) t := fun t ht =>
        hasDerivAt_primitive_Icc (le_of_lt hab) hW_c.continuousOn ht
      have hER_c : ContinuousOn (fun s => Real.exp (IW s) * Rstep s) (Icc a b) :=
        (Real.continuous_exp.comp_continuousOn hIW_c).mul
          (hRstep_c.mono fun s hs => le_trans ha_nn hs.1)
      have hAstep_c : ContinuousOn Astep (Icc a b) :=
        (Real.continuous_exp.comp_continuousOn hIW_c.neg).mul
          (continuousOn_const.add
            ((intervalIntegral.continuousOn_primitive_interval (μ := volume)
              (by rw [uIcc_of_le (le_of_lt hab)]; exact hER_c.integrableOn_Icc)).mono
              (by rw [uIcc_of_le (le_of_lt hab)])))
      have hAstep_a : Astep a = A a := by simp [Astep, IW]
      have hYstep_a : Ystep a = Y a := by
        rw [hYeq a ⟨ha_nn, le_rfl⟩]
      have hAstep_nn : ∀ t ∈ Icc a b, 0 ≤ Astep t := fun t ht =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (add_nonneg (hAnn a)
          (intervalIntegral.integral_nonneg ht.1 fun s hs =>
            mul_nonneg (le_of_lt (Real.exp_pos _)) (hRstep_nn s (le_trans ha_nn hs.1))))
      have hYstep_nn : ∀ t ∈ Icc a b, 0 ≤ Ystep t := fun t _ =>
        intervalIntegral.integral_nonneg zero_le_one fun x _ =>
          charOmega_nonneg M (le_of_lt hc₀) hAdel_nn hYdel_nn x t
      have hA'_c : Continuous (iter (k + 1)).1 :=
        continuous_piecewise_three (le_of_lt hab) hAc hAstep_c hAstep_a
      have hY'_c : Continuous (iter (k + 1)).2 :=
        continuous_piecewise_three (le_of_lt hab) hYc
          (hYstep_c.mono fun s hs => le_trans ha_nn hs.1) hYstep_a
      have hA'_nn : ∀ t, 0 ≤ (iter (k + 1)).1 t := fun t => by
        change 0 ≤ if t ≤ a then A t else if t ≤ b then Astep t else Astep b
        split_ifs with h1 h2
        · exact hAnn t
        · exact hAstep_nn t ⟨le_of_not_ge h1, h2⟩
        · exact hAstep_nn b ⟨le_of_lt hab, le_rfl⟩
      have hY'_nn : ∀ t, 0 ≤ (iter (k + 1)).2 t := fun t => by
        change 0 ≤ if t ≤ a then Y t else if t ≤ b then Ystep t else Ystep b
        split_ifs with h1 h2
        · exact hYnn t
        · exact hYstep_nn t ⟨le_of_not_ge h1, h2⟩
        · exact hYstep_nn b ⟨le_of_lt hab, le_rfl⟩
      have hA'_0 : ∀ t ≤ 0, (iter (k + 1)).1 t = A₀ := fun t ht => by
        rw [(hagree k t (le_trans ht ha_nn)).1]; exact hA0 t ht
      have hY'_0 : ∀ t ≤ 0, (iter (k + 1)).2 t = c₀ := fun t ht => by
        rw [(hagree k t (le_trans ht ha_nn)).2]; exact hY0 t ht
      -- Agreement of delayed functions on (-∞, b]: (iter (k+1))(s-h) = (iter k)(s-h) for s ≤ b.
      have hdel_eqA : ∀ s ≤ b, (iter (k + 1)).1 (s - h) = Adel s := fun s hs =>
        (hagree k (s - h) (by dsimp only [a, b] at hs ⊢; push_cast at hs; linarith)).1
      have hdel_eqY : ∀ s ≤ b, (iter (k + 1)).2 (s - h) = Ydel s := fun s hs =>
        (hagree k (s - h) (by dsimp only [a, b] at hs ⊢; push_cast at hs; linarith)).2
      -- Exponential bound on (-∞, b].
      have hA'_bdd : ∀ t ≤ b, (iter (k + 1)).1 t ≤ (A₀ + c₀) * Real.exp (C_α * K₀ * max t 0) := by
        intro t ht
        change (if t ≤ a then A t else if t ≤ b then Astep t else Astep b) ≤ _
        split_ifs with hta
        · exact hAbdd t hta
        · have ht_ge : a ≤ t := le_of_not_ge hta
          have ht_nn : 0 ≤ t := le_trans ha_nn ht_ge
          -- First bound Astep t ≤ A a + ∫_a^t Rstep s ds.
          have hIW_nn : 0 ≤ IW t := intervalIntegral.integral_nonneg ht_ge fun s _ =>
            le_of_lt (M.ω_pos _ (hYdel_nn _))
          have hIW_mono : ∀ s ∈ Icc a t, IW s ≤ IW t := fun s hs => by
            have hint : IntervalIntegrable (fun u => M.ω (Ydel u)) volume a t :=
              (hW_c.continuousOn.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc ht_ge
            have hs_mem : s ∈ uIcc a t := Set.mem_uIcc_of_le hs.1 hs.2
            have hadd := integral_add_adjacent_intervals
              (hint.mono_set (uIcc_subset_uIcc_left hs_mem))
              (hint.mono_set (uIcc_subset_uIcc_right hs_mem))
            have htail : 0 ≤ ∫ u in s..t, M.ω (Ydel u) :=
              intervalIntegral.integral_nonneg hs.2 fun u _ => le_of_lt (M.ω_pos _ (hYdel_nn _))
            dsimp only [IW]; linarith
          have hAstep_le : Astep t ≤ A a + ∫ s in a..t, Rstep s := by
            dsimp only [Astep]
            rw [mul_add, ← intervalIntegral.integral_const_mul]
            have h1 : Real.exp (-IW t) * A a ≤ A a := by
              have hexp : Real.exp (-IW t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              simpa using mul_le_mul_of_nonneg_right hexp (hAnn a)
            have h2 : (∫ s in a..t, Real.exp (-IW t) * (Real.exp (IW s) * Rstep s)) ≤
                ∫ s in a..t, Rstep s := by
              refine intervalIntegral.integral_mono_on ht_ge
                ((continuousOn_const.mul
                  (hER_c.mono (Icc_subset_Icc le_rfl ht))).intervalIntegrable_of_Icc
                  (μ := volume) ht_ge)
                ((hRstep_c.mono fun s (hs : s ∈ Icc a t) =>
                  le_trans ha_nn hs.1).intervalIntegrable_of_Icc (μ := volume) ht_ge)
                fun s hs => ?_
              rw [← mul_assoc, ← Real.exp_add]
              have hexp : Real.exp (-IW t + IW s) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [hIW_mono s hs])
              simpa using mul_le_mul_of_nonneg_right hexp (hRstep_nn s (le_trans ha_nn hs.1))
            linarith
          -- Second bound Rstep s ≤ C_α * K₀ * (A₀ + c₀) * exp(C_α * K₀ * s) for s ∈ [a, t].
          have hR_le : ∀ s ∈ Icc a t,
              Rstep s ≤ C_α * K₀ * (A₀ + c₀) * Real.exp (C_α * K₀ * s) := fun s hs => by
            set Bs : ℝ := (A₀ + c₀) * Real.exp (C_α * K₀ * s)
            have hBs_nn : 0 ≤ Bs := by positivity
            have hAdel_le : ∀ u ≤ s, Adel u ≤ Bs := fun u hu => by
              have hu_le : u - h ≤ a := by
                dsimp only [a, b] at ht ⊢; push_cast at ht; linarith [hs.2]
              have h1 := hAbdd (u - h) hu_le
              have hmax : max (u - h) 0 ≤ s :=
                max_le (by linarith) (le_trans ha_nn hs.1)
              have hexp : Real.exp (C_α * K₀ * max (u - h) 0) ≤ Real.exp (C_α * K₀ * s) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax (by positivity))
              exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (by positivity))
            have hc₀_le : c₀ ≤ Bs := by
              have h1 : 1 ≤ Real.exp (C_α * K₀ * s) :=
                Real.one_le_exp (mul_nonneg (by positivity) (le_trans ha_nn hs.1))
              nlinarith
            have hpt : ∀ x ∈ Icc (0 : ℝ) 1, M.α x (Adel s) * Ωdel x s ≤ C_α * (K₀ * Bs) :=
              fun x hx => mul_le_mul (hC_α x hx _ (hAdel_nn _))
                (charOmega_bound M (le_of_lt hc₀) hAdel_c hAdel_nn hYdel_nn hBs_nn
                  (le_trans ha_nn hs.1) hAdel_le hc₀_le hx)
                (charOmega_nonneg M (le_of_lt hc₀) hAdel_nn hYdel_nn x s) hC_α_nn
            have hle := intervalIntegral.integral_mono_on zero_le_one
              ((hR_integrand_c.comp (continuousOn_id.prodMk continuousOn_const)
                fun x (hx : x ∈ Icc 0 1) => ⟨hx, le_trans ha_nn hs.1⟩).intervalIntegrable_of_Icc
                (μ := volume) zero_le_one)
              intervalIntegrable_const hpt
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
            have heq : C_α * (K₀ * Bs) = C_α * K₀ * (A₀ + c₀) * Real.exp (C_α * K₀ * s) := by
              dsimp only [Bs]; ring
            change Rstep s ≤ C_α * (K₀ * Bs) at hle
            linarith
          -- Integrate the exponential derivative on [a, t]!
          have hint_R : (∫ s in a..t, Rstep s) ≤
              (A₀ + c₀) * Real.exp (C_α * K₀ * t) - (A₀ + c₀) * Real.exp (C_α * K₀ * a) := by
            have hF_deriv : ∀ s ∈ uIcc a t,
                HasDerivAt (fun u => (A₀ + c₀) * Real.exp (C_α * K₀ * u))
                  (C_α * K₀ * (A₀ + c₀) * Real.exp (C_α * K₀ * s)) s := fun s _ => by
              have hd := ((hasDerivAt_id s).const_mul (C_α * K₀)).exp.const_mul (A₀ + c₀)
              exact hd.congr_deriv (by dsimp only [id]; ring)
            have hF_int : IntervalIntegrable
                (fun s => C_α * K₀ * (A₀ + c₀) * Real.exp (C_α * K₀ * s)) volume a t :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).intervalIntegrable a t
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
            have hmono := intervalIntegral.integral_mono_on ht_ge
              ((hRstep_c.mono fun s (hs : s ∈ Icc a t) =>
                le_trans ha_nn hs.1).intervalIntegrable_of_Icc (μ := volume) ht_ge) hF_int hR_le
            linarith
          have hAa : A a ≤ (A₀ + c₀) * Real.exp (C_α * K₀ * a) := by
            have := hAbdd a le_rfl
            rwa [max_eq_left ha_nn] at this
          rw [max_eq_left ht_nn]
          linarith
      -- Verify Y' integral equation on [0, b].
      have hY'_eq : ∀ t ∈ Icc (0 : ℝ) b, (iter (k + 1)).2 t = ∫ x in (0 : ℝ)..1,
          charOmega M c₀ (fun s => (iter (k + 1)).1 (s - h))
            (fun s => (iter (k + 1)).2 (s - h)) x t := by
        intro t ht
        have hcongr : (∫ x in (0 : ℝ)..1,
            charOmega M c₀ (fun s => (iter (k + 1)).1 (s - h))
              (fun s => (iter (k + 1)).2 (s - h)) x t) = Ystep t :=
          intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le zero_le_one] at hx
            exact charOmega_congr M hdel_eqA hdel_eqY hx.1 ht.1 ht.2
        rw [hcongr]
        change (if t ≤ a then Y t else if t ≤ b then Ystep t else Ystep b) = Ystep t
        split_ifs with hta htb
        · exact hYeq t ⟨ht.1, hta⟩
        · rfl
        · exact absurd ht.2 htb
      -- Verify A' integral equation on [0, b].
      have hA'_eq : ∀ t ∈ Icc (0 : ℝ) b, (iter (k + 1)).1 t = A₀ + ∫ s in (0 : ℝ)..t,
          (-M.ω ((iter (k + 1)).2 (s - h)) * (iter (k + 1)).1 s +
            ∫ x in (0 : ℝ)..1, M.α x ((iter (k + 1)).1 (s - h)) *
              charOmega M c₀ (fun u => (iter (k + 1)).1 (u - h))
                (fun u => (iter (k + 1)).2 (u - h)) x s) := by
        let G' : ℝ → ℝ := fun s =>
          -M.ω ((iter (k + 1)).2 (s - h)) * (iter (k + 1)).1 s +
            ∫ x in (0 : ℝ)..1, M.α x ((iter (k + 1)).1 (s - h)) *
              charOmega M c₀ (fun u => (iter (k + 1)).1 (u - h))
                (fun u => (iter (k + 1)).2 (u - h)) x s
        have hG'_on_b : ∀ s ∈ Icc (0 : ℝ) b,
            G' s = -M.ω (Ydel s) * (iter (k + 1)).1 s + Rstep s := by
          intro s hs
          dsimp only [G', Rstep]
          rw [hdel_eqY s hs.2]
          congr 1
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le zero_le_one] at hx
          rw [hdel_eqA s hs.2, charOmega_congr M hdel_eqA hdel_eqY hx.1 hs.1 hs.2]
        have hG'_cont : ContinuousOn G' (Icc 0 b) :=
          (((hW_c.continuousOn.neg.mul hA'_c.continuousOn).add hRstep_c).mono
            (fun s (hs : s ∈ Icc 0 b) => hs.1)).congr fun s hs => hG'_on_b s hs
        intro t ht
        change (iter (k + 1)).1 t = A₀ + ∫ s in (0 : ℝ)..t, G' s
        by_cases hta : t ≤ a
        · rw [(hagree k t hta).1]
          have hAeq_t : (iter k).1 t =
              A₀ + ∫ s in (0 : ℝ)..t, (-M.ω (Ydel s) * (iter k).1 s + Rstep s) :=
            hAeq t ⟨ht.1, hta⟩
          rw [hAeq_t]
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ht.1] at hs
          have hsb : s ≤ b := le_trans hs.2 (le_trans hta (le_of_lt hab))
          rw [hG'_on_b s ⟨hs.1, hsb⟩, (hagree k s (le_trans hs.2 hta)).1]
        · have ht_ge : a ≤ t := le_of_not_ge hta
          have hAt : (iter (k + 1)).1 t = Astep t := by
            change (if t ≤ a then A t else if t ≤ b then Astep t else Astep b) = Astep t
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc hta),
              ite_eq_left_iff.mpr (fun hc => absurd ht.2 hc)]
          -- FTC for Astep on [a, t]: Astep t - Astep a = ∫_a^t (-ω(Ydel s) * Astep s + Rstep s) ds.
          have hAstep_deriv : ∀ s ∈ Ioo a b,
              HasDerivAt Astep (-M.ω (Ydel s) * Astep s + Rstep s) s := fun s hs => by
            have hd1 : HasDerivAt (fun u => Real.exp (-IW u))
                (Real.exp (-IW s) * -M.ω (Ydel s)) s := (hIW_deriv s hs).neg.exp
            have hd2 : HasDerivAt (fun u => A a + ∫ r in a..u, Real.exp (IW r) * Rstep r)
                (Real.exp (IW s) * Rstep s) s :=
              (hasDerivAt_primitive_Icc (le_of_lt hab) hER_c hs).const_add (A a)
            have hmul := hd1.mul hd2
            convert hmul using 1
            dsimp only [Astep]
            have hcancel : Real.exp (-IW s) * Real.exp (IW s) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            linear_combination -Rstep s * hcancel
          have hAstep_int : IntervalIntegrable
              (fun s => -M.ω (Ydel s) * Astep s + Rstep s) volume a t :=
            ((hW_c.continuousOn.neg.mul hAstep_c).add
              (hRstep_c.mono fun s hs => le_trans ha_nn hs.1)).mono
              (Icc_subset_Icc le_rfl ht.2) |>.intervalIntegrable_of_Icc ht_ge
          have hftc : (∫ s in a..t, (-M.ω (Ydel s) * Astep s + Rstep s)) = Astep t - A a := by
            rcases eq_or_lt_of_le ht_ge with rfl | hlt
            · simp [hAstep_a]
            · rw [← hAstep_a]
              exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_ge
                (hAstep_c.mono (Icc_subset_Icc le_rfl ht.2))
                (fun s hs => hAstep_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hAstep_int
          have hsplit : (∫ s in (0 : ℝ)..t, G' s) =
              (∫ s in (0 : ℝ)..a, G' s) + (∫ s in a..t, G' s) := by
            have hGt : IntervalIntegrable G' volume 0 t :=
              (hG'_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
            have ha_mem : a ∈ uIcc (0 : ℝ) t := Set.mem_uIcc_of_le ha_nn ht_ge
            exact (integral_add_adjacent_intervals
              (hGt.mono_set (uIcc_subset_uIcc_left ha_mem))
              (hGt.mono_set (uIcc_subset_uIcc_right ha_mem))).symm
          have hpart1 : (∫ s in (0 : ℝ)..a, G' s) = A a - A₀ := by
            have h1 := hAeq a ⟨ha_nn, le_rfl⟩
            have hc : (∫ s in (0 : ℝ)..a, G' s) =
                ∫ s in (0 : ℝ)..a, (-M.ω (Ydel s) * A s + Rstep s) :=
              intervalIntegral.integral_congr fun s hs => by
                rw [uIcc_of_le ha_nn] at hs
                rw [hG'_on_b s ⟨hs.1, le_trans hs.2 (le_of_lt hab)⟩, (hagree k s hs.2).1]
            rw [hc]; linarith
          have hpart2 : (∫ s in a..t, G' s) = Astep t - A a := by
            rw [← hftc]
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le ht_ge] at hs
            rw [hG'_on_b s ⟨le_trans ha_nn hs.1, le_trans hs.2 ht.2⟩]
            have hAs : (iter (k + 1)).1 s = Astep s := by
              change (if s ≤ a then A s else if s ≤ b then Astep s else Astep b) = Astep s
              split_ifs with h1 h2
              · have : s = a := le_antisymm h1 hs.1; subst this; exact hAstep_a.symm
              · rfl
              · exact absurd (le_trans hs.2 ht.2) h2
            rw [hAs]
          rw [hAt, hsplit, hpart1, hpart2]; ring
      exact ⟨hA'_c, hY'_c, hA'_nn, hY'_nn, hA'_0, hY'_0, hA'_bdd, hY'_eq, hA'_eq⟩
  -- Glue all iterates via A_full t := (iter (⌊max t 0 / h⌋₊ + 1)).1 t.
  have hagree_le : ∀ m n : ℕ, m ≤ n → ∀ t ≤ (m : ℝ) * h,
      (iter n).1 t = (iter m).1 t ∧ (iter n).2 t = (iter m).2 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; exact ⟨rfl, rfl⟩
    | @step n hmn ih =>
      intro t ht
      have h1 := hagree n t (le_trans ht (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hmn) (le_of_lt hh)))
      have h2 := ih t ht
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  let idx (t : ℝ) : ℕ := ⌊max t 0 / h⌋₊ + 1
  have hidx_gt : ∀ t : ℝ, t ≤ (idx t : ℝ) * h := fun t => by
    have hlt : max t 0 / h < (idx t : ℝ) := by
      dsimp only [idx]; push_cast; exact Nat.lt_floor_add_one _
    have h1 := (div_lt_iff₀ hh).mp hlt
    linarith [le_max_left t 0]
  let Afull : ℝ → ℝ := fun t => (iter (idx t)).1 t
  let Yfull : ℝ → ℝ := fun t => (iter (idx t)).2 t
  have hfull_eq : ∀ k : ℕ, ∀ t ≤ (k : ℝ) * h,
      Afull t = (iter k).1 t ∧ Yfull t = (iter k).2 t := fun k t ht => by
    dsimp only [Afull, Yfull]
    rcases le_total (idx t) k with hle | hle
    · have h1 := hagree_le (idx t) k hle t (hidx_gt t)
      exact ⟨h1.1.symm, h1.2.symm⟩
    · exact hagree_le k (idx t) hle t ht
  refine ⟨Afull, Yfull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    have h1 := (hinv (idx t + 1)).1.continuousAt (x := t)
    have hlt : t < ((idx t + 1 : ℕ) : ℝ) * h := by
      push_cast; linarith [hidx_gt t]
    exact h1.congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s hs =>
      (hfull_eq (idx t + 1) s (le_of_lt hs)).1.symm)
  · rw [continuous_iff_continuousAt]
    intro t
    have h1 := (hinv (idx t + 1)).2.1.continuousAt (x := t)
    have hlt : t < ((idx t + 1 : ℕ) : ℝ) * h := by
      push_cast; linarith [hidx_gt t]
    exact h1.congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s hs =>
      (hfull_eq (idx t + 1) s (le_of_lt hs)).2.symm)
  · intro t; exact (hinv (idx t)).2.2.1 t
  · intro t; exact (hinv (idx t)).2.2.2.1 t
  · intro t ht; rw [(hfull_eq 0 t (by simpa using ht)).1]; exact (hinv 0).2.2.2.2.1 t ht
  · intro t ht; rw [(hfull_eq 0 t (by simpa using ht)).2]; exact (hinv 0).2.2.2.2.2.1 t ht
  · intro t; exact (hinv (idx t)).2.2.2.2.2.2.1 t (hidx_gt t)
  · intro t ht
    have hk := (hinv (idx t)).2.2.2.2.2.2.2.1 t ⟨ht, hidx_gt t⟩
    rw [show Yfull t = (iter (idx t)).2 t from rfl, hk]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact charOmega_congr M
      (fun s hs => ((hfull_eq (idx t) (s - h) (by linarith [hidx_gt t])).1).symm)
      (fun s hs => ((hfull_eq (idx t) (s - h) (by linarith [hidx_gt t])).2).symm) hx.1 ht le_rfl
  · intro t ht
    have hk := (hinv (idx t)).2.2.2.2.2.2.2.2 t ⟨ht, hidx_gt t⟩
    rw [show Afull t = (iter (idx t)).1 t from rfl, hk]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hsk : s ≤ (idx t : ℝ) * h := le_trans hs.2 (hidx_gt t)
    have hsmk : s - h ≤ (idx t : ℝ) * h := by linarith
    rw [(hfull_eq (idx t) s hsk).1, (hfull_eq (idx t) (s - h) hsmk).2]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [(hfull_eq (idx t) (s - h) hsmk).1]
    congr 1
    exact charOmega_congr M
      (fun u hu => ((hfull_eq (idx t) (u - h) (by linarith)).1).symm)
      (fun u hu => ((hfull_eq (idx t) (u - h) (by linarith)).2).symm) hx.1 hs.1 le_rfl

/-! ### Part 5: Dyadic diagonalization, global solution existence, and instability -/

private noncomputable def dyadic (n : ℕ) : ℝ :=
  (n.unpair.1 : ℝ) / (2 : ℝ) ^ n.unpair.2

private lemma dyadic_nonneg (n : ℕ) : 0 ≤ dyadic n := by
  unfold dyadic; positivity

private lemma dyadic_dense {x : ℝ} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, |dyadic n - x| < δ := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
  have hpow : (q : ℝ) < (2 : ℝ) ^ q := by
    exact_mod_cast Nat.lt_two_pow_self (n := q)
  have h2q : 1 / δ < (2 : ℝ) ^ q := lt_trans hq hpow
  have hinv : 1 / (2 : ℝ) ^ q < δ := by
    rw [div_lt_iff₀ hδ] at h2q
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)]
    linarith
  set p : ℕ := ⌊x * (2 : ℝ) ^ q⌋₊
  refine ⟨Nat.pair p q, ?_⟩
  have hval : dyadic (Nat.pair p q) = (p : ℝ) / (2 : ℝ) ^ q := by
    simp [dyadic, Nat.unpair_pair]
  rw [hval]
  have hp_le : (p : ℝ) ≤ x * (2 : ℝ) ^ q := Nat.floor_le (by positivity)
  have hp_gt : x * (2 : ℝ) ^ q < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (p : ℝ) / (2 : ℝ) ^ q ≤ x := (div_le_iff₀ (by positivity)).mpr hp_le
  have h2 : x - (p : ℝ) / (2 : ℝ) ^ q < 1 / (2 : ℝ) ^ q := by
    have : x * (2 : ℝ) ^ q - (p : ℝ) < 1 := by linarith
    have hdiv := div_lt_div_of_pos_right this (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity)] at hdiv
    exact hdiv
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

private lemma diag_subseq (f : ℕ → ℕ → ℝ) (hbdd : ∀ m, ∃ B, ∀ n, |f n m| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∃ L, Tendsto (fun k => f (φ k) m) atTop (𝓝 L) := by
  have hstep : ∀ (m : ℕ) (s : ℕ → ℕ),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L, Tendsto (fun k => f (s (ψ k)) m) atTop (𝓝 L) := by
    intro m s
    obtain ⟨B, hB⟩ := hbdd m
    have hmem : ∀ k, f (s k) m ∈ Icc (-B) B := fun k => abs_le.mp (hB (s k))
    obtain ⟨L, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ψ, hψ_mono, L, hψ_lim⟩
  choose ψ hψ_mono hψ_lim using hstep
  let seq : ℕ → ℕ → ℕ := Nat.rec id (fun m s => s ∘ ψ m s)
  have hseq_mono : ∀ m, StrictMono (seq m) := by
    intro m; induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hψ_mono m (seq m))
  let φ : ℕ → ℕ := fun k => seq (k + 1) k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change seq (k + 1) k < seq (k + 1) (ψ (k + 1) (seq (k + 1)) (k + 1))
    apply hseq_mono (k + 1)
    have hge := (hψ_mono (k + 1) (seq (k + 1))).id_le (k + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hge
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  obtain ⟨L, hL⟩ := hψ_lim m (seq m)
  refine ⟨L, ?_⟩
  -- For k ≥ m, seq (k + 1) k = seq (m + 1) (idx k) with idx k ≥ k.
  have htail : ∀ d : ℕ, ∃ g : ℕ → ℕ, (∀ i, i ≤ g i) ∧ seq (m + 1 + d) = seq (m + 1) ∘ g := by
    intro d; induction d with
    | zero => exact ⟨id, fun _ => le_rfl, rfl⟩
    | succ d ih =>
      obtain ⟨g, hg_le, hg_eq⟩ := ih
      refine ⟨g ∘ ψ (m + 1 + d) (seq (m + 1 + d)), fun i =>
        le_trans ((hψ_mono _ _).id_le i) (hg_le _), ?_⟩
      change seq (m + 1 + d) ∘ ψ (m + 1 + d) (seq (m + 1 + d)) = _
      rw [hg_eq]; rfl
  choose g hg_le hg_eq using htail
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max N m, fun k hk => ?_⟩
  have hkm : m ≤ k := le_trans (le_max_right _ _) hk
  have hkeq : k + 1 = m + 1 + (k - m) := by omega
  have hφk : φ k = seq (m + 1) (g (k - m) k) := by
    dsimp only [φ]; rw [hkeq, hg_eq (k - m)]; rfl
  rw [hφk]
  exact hN (g (k - m) k) (le_trans (le_trans (le_max_left _ _) hk) (hg_le (k - m) k))

set_option maxHeartbeats 1600000 in
-- Global nonnegative solution existence from small initial data via Tonelli + diagonalization.
private lemma exists_solution_small_init (M : Model) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ → ℝ, ∃ Ω : ℝ → ℝ → ℝ, M.IsSolution A Ω ∧ 0 < A 0 ∧
      A 0 + ∫ x in (0 : ℝ)..1, Ω x 0 < δ := by
  have hρ := M.ρd_pos
  have hb := M.b_pos
  have hω0 := M.ω_pos 0 le_rfl
  set A₀ : ℝ := δ / (2 * (1 + M.ω 0 / M.ρd))
  have hA₀ : 0 < A₀ := by positivity
  obtain ⟨c₀, hc₀_pos, hc₀_lt, hmatch⟩ := exists_matched_init M hA₀
  have hinit_lt : A₀ + c₀ < δ := by
    have h1 : (1 + M.ω 0 / M.ρd) * A₀ = δ / 2 := by
      dsimp only [A₀]; field_simp [ne_of_gt (by positivity : 0 < 1 + M.ω 0 / M.ρd)]
    linarith
  obtain ⟨C_α0, hC_α0⟩ := exists_max_of_continuousOn zero_le_one (continuousOn_α0 M)
  set C_α : ℝ := max C_α0 0
  have hC_α_nn : 0 ≤ C_α := le_max_right C_α0 0
  have hC_α : ∀ x ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0, M.α x a ≤ C_α := fun x hx a ha =>
    le_trans (le_trans ((M.α_strictAntiOn x hx).antitoneOn le_rfl ha ha) (hC_α0 x hx))
      (le_max_left _ _)
  set K₀ : ℝ := (1 + M.ω 0 / M.ρd) * Real.exp (M.b / M.ρd)
  have hK₀_pos : 0 < K₀ := by positivity
  -- Build Tonelli sequence for step h_n = (1 / ρd) / (n + 1).
  let h : ℕ → ℝ := fun n => (1 / M.ρd) / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h n := fun n => by dsimp only [h]; positivity
  have hton := fun n => tonelli_approx M hA₀ hc₀_pos hmatch hC_α_nn hC_α (hh_pos n)
  choose An Yn hAn_c hYn_c hAn_nn hYn_nn hAn_0 hYn_0 hAn_bdd hYn_eq hAn_eq using hton
  -- Bound B(T) for A_n on (-∞, T] and K₀ * B(T) for Ω_n and Y_n on [0, T].
  let B : ℝ → ℝ := fun T => (A₀ + c₀) * Real.exp (C_α * K₀ * T)
  have hB_pos : ∀ T, 0 < B T := fun T => by dsimp only [B]; positivity
  have hAn_le_B : ∀ n T, 0 ≤ T → ∀ s ≤ T, An n s ≤ B T := fun n T hT s hs => by
    have h1 := hAn_bdd n s
    have hmax : max s 0 ≤ T := max_le hs hT
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax (by positivity))) (by positivity))
  have hc₀_le_B : ∀ T, 0 ≤ T → c₀ ≤ B T := fun T hT => by
    have h1 : 1 ≤ Real.exp (C_α * K₀ * T) := Real.one_le_exp (mul_nonneg (by positivity) hT)
    dsimp only [B]; nlinarith
  let Ωn : ℕ → ℝ → ℝ → ℝ := fun n =>
    charOmega M c₀ (fun s => An n (s - h n)) (fun s => Yn n (s - h n))
  have hΩn_le : ∀ n T, 0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1,
      Ωn n x t ≤ K₀ * B T := fun n T hT t ht x hx =>
    charOmega_bound M (le_of_lt hc₀_pos)
      ((hAn_c n).comp (continuous_id.sub continuous_const))
      (fun s => hAn_nn n _) (fun s => hYn_nn n _) (le_of_lt (hB_pos T)) ht.1
      (fun s hs => hAn_le_B n T hT (s - h n) (by linarith [ht.2, hh_pos n]))
      (hc₀_le_B T hT) hx
  have hYn_le : ∀ n T, 0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, Yn n t ≤ K₀ * B T := fun n T hT t ht => by
    rw [hYn_eq n t ht.1]
    have hΩc : ContinuousOn (fun x => Ωn n x t) (Icc 0 1) :=
      (charOmega_continuousOn M ((hAn_c n).comp (continuous_id.sub continuous_const))
        ((hYn_c n).comp (continuous_id.sub continuous_const))
        (fun s => hAn_nn n _) (fun s => hYn_nn n _)
        (by change c₀ = (M.ω (Yn n (0 - h n)) / M.ρd) * An n (0 - h n)
            rw [hAn_0 n (0 - h n) (by linarith [hh_pos n]),
              hYn_0 n (0 - h n) (by linarith [hh_pos n])]; exact hmatch)).comp
          (continuousOn_id.prodMk continuousOn_const)
        fun x (hx : x ∈ Icc 0 1) => ⟨hx, ht.1⟩
    have hle := intervalIntegral.integral_mono_on zero_le_one
      (hΩc.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (intervalIntegrable_const (c := K₀ * B T)) (fun x hx => hΩn_le n T hT t ht x hx)
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hle
  -- Uniform Lipschitz bound for An on [0, T] (independent of n).
  let LA : ℝ → ℝ := fun T => (M.ω 0 + C_α * K₀) * B T
  have hLA_nn : ∀ T, 0 ≤ LA T := fun T => by dsimp only [LA]; have := hB_pos T; positivity
  have hAn_lip : ∀ n T, 0 ≤ T → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |An n t₂ - An n t₁| ≤ LA T * |t₂ - t₁| := by
    have hstep : ∀ n T, 0 ≤ T → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ →
        |An n t₂ - An n t₁| ≤ LA T * (t₂ - t₁) := by
      intro n T hT t₁ ht₁ t₂ ht₂ hle
      let Gn : ℝ → ℝ := fun s =>
        -M.ω (Yn n (s - h n)) * An n s + ∫ x in (0 : ℝ)..1, M.α x (An n (s - h n)) * Ωn n x s
      have hΩn_c : ContinuousOn (Function.uncurry (Ωn n)) (Icc 0 1 ×ˢ Ici 0) :=
        charOmega_continuousOn M ((hAn_c n).comp (continuous_id.sub continuous_const))
          ((hYn_c n).comp (continuous_id.sub continuous_const))
          (fun s => hAn_nn n _) (fun s => hYn_nn n _)
          (by rw [hAn_0 n (0 - h n) (by linarith [hh_pos n]),
                hYn_0 n (0 - h n) (by linarith [hh_pos n])]; exact hmatch)
      have hGn_c : ContinuousOn Gn (Ici 0) := by
        have h1 : ContinuousOn (fun s => -M.ω (Yn n (s - h n)) * An n s) (Ici 0) :=
          ((M.ω_continuousOn.comp ((hYn_c n).comp (continuous_id.sub continuous_const)).continuousOn
            fun s _ => hYn_nn n _).neg.mul (hAn_c n).continuousOn)
        have h2 : ContinuousOn (fun s => ∫ x in (0 : ℝ)..1, M.α x (An n (s - h n)) * Ωn n x s)
            (Ici 0) := continuousOn_integral_01
          ((M.α_continuousOn.comp
            ((continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))).prodMk
              (((hAn_c n).comp (continuous_id.sub continuous_const)).comp
                continuous_snd).continuousOn)
            fun p hp => ⟨hp.1, hAn_nn n _⟩).mul hΩn_c)
        exact h1.add h2
      have hint2 : IntervalIntegrable Gn volume 0 t₂ :=
        (hGn_c.mono fun s (hs : s ∈ Icc 0 t₂) => hs.1).intervalIntegrable_of_Icc ht₂.1
      have hmid : t₁ ∈ uIcc (0 : ℝ) t₂ := Set.mem_uIcc_of_le ht₁.1 hle
      have hdiff : An n t₂ - An n t₁ = ∫ s in t₁..t₂, Gn s := by
        rw [hAn_eq n t₂ ht₂.1, hAn_eq n t₁ ht₁.1]
        have hadd := integral_add_adjacent_intervals
          (hint2.mono_set (uIcc_subset_uIcc_left hmid))
          (hint2.mono_set (uIcc_subset_uIcc_right hmid))
        dsimp only [Gn] at hadd ⊢; linarith
      rw [hdiff]
      refine abs_integral_le_const_mul hle fun s hs => ?_
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
      have h1 : |-M.ω (Yn n (s - h n)) * An n s| ≤ M.ω 0 * B T := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_pos (M.ω_pos _ (hYn_nn n _)),
          abs_of_nonneg (hAn_nn n s)]
        exact mul_le_mul (M.ω_strictAntiOn.antitoneOn le_rfl (hYn_nn n _) (hYn_nn n _))
          (hAn_le_B n T hT s hsT.2) (hAn_nn n s) (le_of_lt hω0)
      have h2 : |∫ x in (0 : ℝ)..1, M.α x (An n (s - h n)) * Ωn n x s| ≤ C_α * (K₀ * B T) := by
        simpa [sub_zero, mul_one] using abs_integral_le_const_mul zero_le_one fun x hx => by
          rw [abs_of_nonneg (mul_nonneg (le_of_lt (M.α_pos x hx _ (hAn_nn n _)))
            (charOmega_nonneg M (le_of_lt hc₀_pos)
              (fun u => hAn_nn n _) (fun u => hYn_nn n _) x s))]
          exact mul_le_mul (hC_α x hx _ (hAn_nn n _)) (hΩn_le n T hT s hsT x hx)
            (charOmega_nonneg M (le_of_lt hc₀_pos) (fun u => hAn_nn n _) (fun u => hYn_nn n _) x s)
            hC_α_nn
      calc |Gn s| ≤ |-M.ω (Yn n (s - h n)) * An n s| +
            |∫ x in (0 : ℝ)..1, M.α x (An n (s - h n)) * Ωn n x s| := abs_add_le _ _
        _ ≤ M.ω 0 * B T + C_α * (K₀ * B T) := add_le_add h1 h2
        _ = LA T := by dsimp only [LA]; ring
    intro n T hT t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep n T hT t₁ ht₁ t₂ ht₂ hle
    · rw [abs_sub_comm (An n t₂), abs_sub_comm t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep n T hT t₂ ht₂ t₁ ht₁ hle
  -- Uniform Lipschitz bound for Yn on [0, T] (independent of n) via charOmega_shift!
  let LY : ℝ → ℝ := fun T =>
    K₀ * B T * (2 * M.ρd + (M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd))
  have hLY_nn : ∀ T, 0 ≤ LY T := fun T => by dsimp only [LY]; have := hB_pos T; positivity
  have hYn_lip : ∀ n T, 0 ≤ T → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |Yn n t₂ - Yn n t₁| ≤ LY T * |t₂ - t₁| := by
    have hstep : ∀ n T, 0 ≤ T → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ →
        |Yn n t₂ - Yn n t₁| ≤ LY T * (t₂ - t₁) := by
      intro n T hT t₁ ht₁ t₂ ht₂ hle
      set d : ℝ := t₂ - t₁
      have hd_nn : 0 ≤ d := sub_nonneg.mpr hle
      by_cases hbig : 1 / M.ρd ≤ d
      · have h1 : |Yn n t₂ - Yn n t₁| ≤ 2 * (K₀ * B T) := by
          have hsub := abs_sub (Yn n t₂) (Yn n t₁)
          rw [abs_of_nonneg (hYn_nn n t₂), abs_of_nonneg (hYn_nn n t₁)] at hsub
          linarith [hYn_le n T hT t₁ ht₁, hYn_le n T hT t₂ ht₂]
        have h2 : 1 ≤ M.ρd * d := by rwa [div_le_iff₀ hρ, mul_comm] at hbig
        have h3 : 2 * (K₀ * B T) ≤ K₀ * B T * (2 * M.ρd) * d := by
          have hnn : 0 ≤ 2 * (K₀ * B T) := by have := hB_pos T; positivity
          have := mul_le_mul_of_nonneg_left h2 hnn
          linarith [show 2 * (K₀ * B T) * (M.ρd * d) = K₀ * B T * (2 * M.ρd) * d by ring]
        have h4 : 0 ≤ K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by
          have := hB_pos T; positivity
        dsimp only [LY]; linarith
      · have hd_lt : d < 1 / M.ρd := not_le.mp hbig
        have hρd_le1 : M.ρd * d ≤ 1 := by
          have := (lt_div_iff₀ hρ).mp hd_lt; linarith
        have h1sub : 0 ≤ 1 - M.ρd * d := by linarith
        have hΩn_c : ContinuousOn (Function.uncurry (Ωn n)) (Icc 0 1 ×ˢ Ici 0) :=
          charOmega_continuousOn M ((hAn_c n).comp (continuous_id.sub continuous_const))
            ((hYn_c n).comp (continuous_id.sub continuous_const))
            (fun s => hAn_nn n _) (fun s => hYn_nn n _)
            (by rw [hAn_0 n (0 - h n) (by linarith [hh_pos n]),
                  hYn_0 n (0 - h n) (by linarith [hh_pos n])]; exact hmatch)
        have hI1 : IntervalIntegrable (fun x => Ωn n x t₁) volume 0 1 :=
          (hΩn_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun x (hx : x ∈ Icc 0 1) => ⟨hx, ht₁.1⟩).intervalIntegrable_of_Icc zero_le_one
        have hI2 : IntervalIntegrable (fun x => Ωn n x t₂) volume 0 1 :=
          (hΩn_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun x (hx : x ∈ Icc 0 1) => ⟨hx, ht₂.1⟩).intervalIntegrable_of_Icc zero_le_one
        have hρd_mem : M.ρd * d ∈ uIcc (0 : ℝ) 1 :=
          Set.mem_uIcc_of_le (mul_nonneg (le_of_lt hρ) hd_nn) hρd_le1
        have h1sub_mem : 1 - M.ρd * d ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le h1sub (by nlinarith)
        have hsp2 : (∫ x in (0 : ℝ)..1, Ωn n x t₂) =
            (∫ x in (0 : ℝ)..(M.ρd * d), Ωn n x t₂) +
            (∫ y in (0 : ℝ)..(1 - M.ρd * d), Ωn n (y + M.ρd * d) t₂) := by
          have h1 := (integral_add_adjacent_intervals
            (hI2.mono_set (uIcc_subset_uIcc_left hρd_mem))
            (hI2.mono_set (uIcc_subset_uIcc_right hρd_mem))).symm
          rw [h1]; congr 1
          have hsh := integral_comp_add_right (fun x => Ωn n x t₂) (M.ρd * d)
            (a := 0) (b := 1 - M.ρd * d)
          simp only [zero_add, sub_add_cancel] at hsh
          exact hsh.symm
        have hsp1 : (∫ x in (0 : ℝ)..1, Ωn n x t₁) =
            (∫ y in (0 : ℝ)..(1 - M.ρd * d), Ωn n y t₁) +
            (∫ y in (1 - M.ρd * d)..1, Ωn n y t₁) :=
          (integral_add_adjacent_intervals
            (hI1.mono_set (uIcc_subset_uIcc_left h1sub_mem))
            (hI1.mono_set (uIcc_subset_uIcc_right h1sub_mem))).symm
        have hI2_sh : IntervalIntegrable (fun y => Ωn n (y + M.ρd * d) t₂) volume 0
            (1 - M.ρd * d) :=
          (hΩn_c.comp ((continuousOn_id.add continuousOn_const).prodMk continuousOn_const)
            fun y (hy : y ∈ Icc 0 (1 - M.ρd * d)) =>
              ⟨⟨show 0 ≤ y + M.ρd * d by nlinarith [hy.1],
                show y + M.ρd * d ≤ 1 by linarith [hy.2]⟩, ht₂.1⟩).intervalIntegrable_of_Icc h1sub
        have hdecomp : Yn n t₂ - Yn n t₁ =
            (∫ x in (0 : ℝ)..(M.ρd * d), Ωn n x t₂) -
            (∫ y in (1 - M.ρd * d)..1, Ωn n y t₁) +
            (∫ y in (0 : ℝ)..(1 - M.ρd * d), (Ωn n (y + M.ρd * d) t₂ - Ωn n y t₁)) := by
          rw [hYn_eq n t₂ ht₂.1, hYn_eq n t₁ ht₁.1, hsp2, hsp1,
            integral_sub hI2_sh (hI1.mono_set (uIcc_subset_uIcc_left h1sub_mem))]
          ring
        rw [hdecomp]
        have hP1 : |∫ x in (0 : ℝ)..(M.ρd * d), Ωn n x t₂| ≤ K₀ * B T * (M.ρd * d) := by
          simpa [sub_zero] using abs_integral_le_const_mul (mul_nonneg (le_of_lt hρ) hd_nn)
            fun x hx => by
              rw [abs_of_nonneg (charOmega_nonneg M (le_of_lt hc₀_pos)
                (fun u => hAn_nn n _) (fun u => hYn_nn n _) x t₂)]
              exact hΩn_le n T hT t₂ ht₂ x ⟨hx.1, le_trans hx.2 hρd_le1⟩
        have hP2 : |∫ y in (1 - M.ρd * d)..1, Ωn n y t₁| ≤ K₀ * B T * (M.ρd * d) := by
          have hsub : 1 - (1 - M.ρd * d) = M.ρd * d := by ring
          simpa [hsub] using abs_integral_le_const_mul (by nlinarith : 1 - M.ρd * d ≤ 1)
            fun y hy => by
              rw [abs_of_nonneg (charOmega_nonneg M (le_of_lt hc₀_pos)
                (fun u => hAn_nn n _) (fun u => hYn_nn n _) y t₁)]
              exact hΩn_le n T hT t₁ ht₁ y ⟨le_trans h1sub hy.1, hy.2⟩
        have hP3 : |∫ y in (0 : ℝ)..(1 - M.ρd * d), (Ωn n (y + M.ρd * d) t₂ - Ωn n y t₁)| ≤
            K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by
          have hpt : ∀ y ∈ Icc (0 : ℝ) (1 - M.ρd * d),
              |Ωn n (y + M.ρd * d) t₂ - Ωn n y t₁| ≤
                K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by
            intro y hy
            have hsh := charOmega_shift M (c₀ := c₀)
              (A := fun u => An n (u - h n)) (Y := fun u => Yn n (u - h n))
              ((hAn_c n).comp (continuous_id.sub continuous_const))
              (fun u => hAn_nn n _) (y := y) (t₁ := t₁) (t₂ := t₂) ht₁.1 hle hy.1
              (by linarith [hy.2])
            set z : ℝ := ∫ u in (0 : ℝ)..d, (M.b - M.α (y + M.ρd * u) (An n (t₁ + u - h n)))
            have hz_eq : Ωn n (y + M.ρd * d) t₂ - Ωn n y t₁ = Ωn n y t₁ * (Real.exp z - 1) := by
              dsimp only [Ωn, d, z] at hsh ⊢
              have : (∫ u in (0 : ℝ)..(t₂ - t₁),
                  (M.b - M.α (y + M.ρd * u) (An n (t₁ + u - h n)))) =
                ∫ u in (0 : ℝ)..(t₂ - t₁),
                  (M.b - M.α (y + M.ρd * u) (An n (t₁ + u - h n))) := rfl
              rw [hsh]; ring
            rw [hz_eq, abs_mul, abs_of_nonneg (charOmega_nonneg M (le_of_lt hc₀_pos)
              (fun u => hAn_nn n _) (fun u => hYn_nn n _) y t₁)]
            have hz_le : |z| ≤ (M.b + C_α) * d := by
              simpa [sub_zero] using abs_integral_le_const_mul hd_nn fun u hu => by
                have hyu : y + M.ρd * u ∈ Icc (0 : ℝ) 1 :=
                  ⟨by nlinarith [hy.1, hu.1], by nlinarith [hy.2, hu.2]⟩
                have h1 := M.α_pos (y + M.ρd * u) hyu (An n (t₁ + u - h n)) (hAn_nn n _)
                have h2 := hC_α (y + M.ρd * u) hyu (An n (t₁ + u - h n)) (hAn_nn n _)
                rw [abs_le]; constructor <;> linarith
            have hz_le_div : |z| ≤ (M.b + C_α) / M.ρd := by
              calc |z| ≤ (M.b + C_α) * d := hz_le
                _ ≤ (M.b + C_α) * (1 / M.ρd) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hd_lt) (by positivity)
                _ = (M.b + C_α) / M.ρd := by ring
            have hexp_lip : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
              rcases le_total 0 z with hnn | hnp
              · rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hnn))]
                have h1 := Real.add_one_le_exp (-z)
                have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos z))
                rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
                linarith
              · rw [abs_of_nonpos hnp, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hnp))]
                have h1 := Real.add_one_le_exp z
                have h2 : 1 ≤ Real.exp (-z) := Real.one_le_exp (by linarith)
                nlinarith
            have hstep' : |Real.exp z - 1| ≤ ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by
              calc |Real.exp z - 1| ≤ |z| * Real.exp |z| := hexp_lip
                _ ≤ ((M.b + C_α) * d) * Real.exp ((M.b + C_α) / M.ρd) :=
                  mul_le_mul hz_le (Real.exp_le_exp.mpr hz_le_div) (le_of_lt (Real.exp_pos _))
                    (by positivity)
                _ = ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by ring
            calc Ωn n y t₁ * |Real.exp z - 1|
                ≤ (K₀ * B T) * (((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d) :=
                  mul_le_mul (hΩn_le n T hT t₁ ht₁ y ⟨hy.1, by nlinarith [hy.2, hρ, hd_nn]⟩)
                    hstep' (abs_nonneg _) (by have := hB_pos T; positivity)
              _ = K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by ring
          have hint_le := abs_integral_le_const_mul h1sub hpt
          have h1le : 1 - M.ρd * d - 0 ≤ 1 := by nlinarith
          have hCnn : 0 ≤ K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by
            have := hB_pos T; positivity
          calc |∫ y in (0 : ℝ)..(1 - M.ρd * d), (Ωn n (y + M.ρd * d) t₂ - Ωn n y t₁)|
              ≤ (K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d) *
                  (1 - M.ρd * d - 0) := hint_le
            _ ≤ (K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d) * 1 :=
              mul_le_mul_of_nonneg_left h1le hCnn
            _ = K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := mul_one _
        have htri1 := abs_add_le
          ((∫ x in (0 : ℝ)..(M.ρd * d), Ωn n x t₂) - ∫ y in (1 - M.ρd * d)..1, Ωn n y t₁)
          (∫ y in (0 : ℝ)..(1 - M.ρd * d), (Ωn n (y + M.ρd * d) t₂ - Ωn n y t₁))
        have htri2 := abs_sub (∫ x in (0 : ℝ)..(M.ρd * d), Ωn n x t₂)
          (∫ y in (1 - M.ρd * d)..1, Ωn n y t₁)
        have hLYeq : LY T * d = K₀ * B T * (M.ρd * d) + K₀ * B T * (M.ρd * d) +
            K₀ * B T * ((M.b + C_α) * Real.exp ((M.b + C_α) / M.ρd)) * d := by
          dsimp only [LY]; ring
        linarith
    intro n T hT t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep n T hT t₁ ht₁ t₂ ht₂ hle
    · rw [abs_sub_comm (Yn n t₂), abs_sub_comm t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep n T hT t₂ ht₂ t₁ ht₁ hle
  -- Diagonalize An and Yn simultaneously on all dyadic rationals!
  let interleave : ℕ → ℕ → ℝ := fun n k =>
    if k % 2 = 0 then An n (dyadic (k / 2)) else Yn n (dyadic (k / 2))
  have hinter_bdd : ∀ k, ∃ M_k, ∀ n, |interleave n k| ≤ M_k := fun k => by
    set d := dyadic (k / 2)
    have hd_nn : 0 ≤ d := dyadic_nonneg _
    refine ⟨max (B d) (K₀ * B d), fun n => ?_⟩
    dsimp only [interleave]
    split_ifs
    · rw [abs_of_nonneg (hAn_nn n d)]
      exact le_trans (hAn_le_B n d hd_nn d le_rfl) (le_max_left _ _)
    · rw [abs_of_nonneg (hYn_nn n d)]
      exact le_trans (hYn_le n d hd_nn d ⟨hd_nn, le_rfl⟩) (le_max_right _ _)
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := diag_subseq interleave hinter_bdd
  have hA_dconv : ∀ m, ∃ L, Tendsto (fun k => An (φ k) (dyadic m)) atTop (𝓝 L) := fun m => by
    obtain ⟨L, hL⟩ := hφ_conv (2 * m)
    refine ⟨L, ?_⟩
    simpa [interleave] using hL
  have hY_dconv : ∀ m, ∃ L, Tendsto (fun k => Yn (φ k) (dyadic m)) atTop (𝓝 L) := fun m => by
    obtain ⟨L, hL⟩ := hφ_conv (2 * m + 1)
    refine ⟨L, ?_⟩
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simpa [interleave, hmod, hdiv] using hL
  -- From dyadic convergence + uniform Lipschitz on [0, T + 1], get uniform Cauchy on [0, T].
  have huc_of : ∀ (u : ℕ → ℝ → ℝ) (Lfn : ℝ → ℝ),
      (∀ T, 0 ≤ Lfn T) →
      (∀ k T, 0 ≤ T → ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
        |u k t₂ - u k t₁| ≤ Lfn T * |t₂ - t₁|) →
      (∀ m, ∃ L, Tendsto (fun k => u k (dyadic m)) atTop (𝓝 L)) →
      ∀ T ≥ 0, ∀ ε > 0, ∃ N, ∀ k₁ ≥ N, ∀ k₂ ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
        |u k₁ t - u k₂ t| < ε := by
    intro u Lfn hLnn hlip hconv T hT ε hε
    set L : ℝ := Lfn (T + 1)
    have hL : 0 ≤ L := hLnn (T + 1)
    set d0 : ℝ := min (1 / 2) (ε / (6 * (L + 1)))
    have hd0_pos : 0 < d0 := by positivity
    set K : ℕ := ⌊T / d0⌋₊ + 1
    have hcov : ∀ i : Fin K, ∃ m : ℕ, |dyadic m - (i : ℝ) * d0| < d0 := fun i =>
      dyadic_dense (mul_nonneg (Nat.cast_nonneg i.1) (le_of_lt hd0_pos)) hd0_pos
    choose mi hmi using hcov
    have hNi_ex : ∀ i : Fin K, ∃ N : ℕ, ∀ k₁ ≥ N, ∀ k₂ ≥ N,
        |u k₁ (dyadic (mi i)) - u k₂ (dyadic (mi i))| < ε / 3 := fun i => by
      obtain ⟨Li, hLi⟩ := hconv (mi i)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLi) (ε / 6) (by positivity)
      refine ⟨N, fun k₁ hk₁ k₂ hk₂ => ?_⟩
      have h1 := hN k₁ hk₁; have h2 := hN k₂ hk₂
      rw [Real.dist_eq] at h1 h2
      have htri := abs_sub_le (u k₁ (dyadic (mi i))) Li (u k₂ (dyadic (mi i)))
      rw [abs_sub_comm Li] at htri
      linarith
    choose Ni hNi using hNi_ex
    set N : ℕ := (Finset.univ : Finset (Fin K)).sup Ni
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ t ht => ?_⟩
    set j : ℕ := ⌊t / d0⌋₊
    have hj_lt : j < K := by
      have : j ≤ ⌊T / d0⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (le_of_lt hd0_pos))
      omega
    let i : Fin K := ⟨j, hj_lt⟩
    have hj_le : (j : ℝ) * d0 ≤ t :=
      (le_div_iff₀ hd0_pos).mp (Nat.floor_le (div_nonneg ht.1 (le_of_lt hd0_pos)))
    have hj_gt : t < ((j : ℝ) + 1) * d0 := (div_lt_iff₀ hd0_pos).mp (Nat.lt_floor_add_one _)
    have htd : |t - dyadic (mi i)| < 2 * d0 := by
      have hti : |t - (j : ℝ) * d0| ≤ d0 := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri := abs_sub_le t ((j : ℝ) * d0) (dyadic (mi i))
      rw [abs_sub_comm ((j : ℝ) * d0)] at htri
      linarith [hmi i]
    have hdm_le : dyadic (mi i) ≤ T + 1 := by
      have h1 : d0 ≤ 1 / 2 := min_le_left _ _
      linarith [(abs_lt.mp htd).1, ht.2]
    have hL2d : L * (2 * d0) ≤ ε / 3 := by
      have h1 : d0 ≤ ε / (6 * (L + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 6 * (L + 1))).mp h1
      nlinarith
    have h1 : |u k₁ t - u k₁ (dyadic (mi i))| ≤ ε / 3 :=
      le_trans (le_trans (hlip k₁ (T + 1) (by linarith) (dyadic (mi i)) ⟨dyadic_nonneg _, hdm_le⟩
        t ⟨ht.1, by linarith [ht.2]⟩) (mul_le_mul_of_nonneg_left (le_of_lt htd) hL)) hL2d
    have h2 : |u k₂ t - u k₂ (dyadic (mi i))| ≤ ε / 3 :=
      le_trans (le_trans (hlip k₂ (T + 1) (by linarith) (dyadic (mi i)) ⟨dyadic_nonneg _, hdm_le⟩
        t ⟨ht.1, by linarith [ht.2]⟩) (mul_le_mul_of_nonneg_left (le_of_lt htd) hL)) hL2d
    have h3 : |u k₁ (dyadic (mi i)) - u k₂ (dyadic (mi i))| < ε / 3 :=
      hNi i k₁ (le_trans (Finset.le_sup (Finset.mem_univ i)) hk₁)
        k₂ (le_trans (Finset.le_sup (Finset.mem_univ i)) hk₂)
    have ht1 := abs_sub_le (u k₁ t) (u k₁ (dyadic (mi i))) (u k₂ t)
    have ht2 := abs_sub_le (u k₁ (dyadic (mi i))) (u k₂ (dyadic (mi i))) (u k₂ t)
    rw [abs_sub_comm (u k₂ (dyadic (mi i)))] at ht2
    linarith
  have hA_uc := huc_of (fun k => An (φ k)) LA hLA_nn (fun k => hAn_lip (φ k)) hA_dconv
  have hY_uc := huc_of (fun k => Yn (φ k)) LY hLY_nn (fun k => hYn_lip (φ k)) hY_dconv
  -- Define limits A, Y on ℝ (constant A₀, c₀ for t ≤ 0).
  have hA_lim_ex : ∀ t : ℝ, ∃ L, Tendsto (fun k => An (φ k) t) atTop (𝓝 L) := fun t => by
    by_cases ht : t ≤ 0
    · exact ⟨A₀, by simp_rw [hAn_0 _ t ht]; exact tendsto_const_nhds⟩
    · have ht0 : 0 ≤ t := le_of_lt (not_le.mp ht)
      have hcauchy : CauchySeq (fun k => An (φ k) t) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hA_uc t ht0 ε hε
        exact ⟨N, fun k₁ hk₁ k₂ hk₂ => by
          rw [Real.dist_eq]; exact hN k₁ hk₁ k₂ hk₂ t ⟨ht0, le_rfl⟩⟩
      exact cauchySeq_tendsto_of_complete hcauchy
  have hY_lim_ex : ∀ t : ℝ, ∃ L, Tendsto (fun k => Yn (φ k) t) atTop (𝓝 L) := fun t => by
    by_cases ht : t ≤ 0
    · exact ⟨c₀, by simp_rw [hYn_0 _ t ht]; exact tendsto_const_nhds⟩
    · have ht0 : 0 ≤ t := le_of_lt (not_le.mp ht)
      have hcauchy : CauchySeq (fun k => Yn (φ k) t) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hY_uc t ht0 ε hε
        exact ⟨N, fun k₁ hk₁ k₂ hk₂ => by
          rw [Real.dist_eq]; exact hN k₁ hk₁ k₂ hk₂ t ⟨ht0, le_rfl⟩⟩
      exact cauchySeq_tendsto_of_complete hcauchy
  choose A hA_lim using hA_lim_ex
  choose Y hY_lim using hY_lim_ex
  have hA_nn : ∀ t, 0 ≤ A t := fun t =>
    ge_of_tendsto' (hA_lim t) fun k => hAn_nn (φ k) t
  have hY_nn : ∀ t, 0 ≤ Y t := fun t =>
    ge_of_tendsto' (hY_lim t) fun k => hYn_nn (φ k) t
  have hA_0 : ∀ t ≤ 0, A t = A₀ := fun t ht =>
    tendsto_nhds_unique (hA_lim t) (by simp_rw [hAn_0 _ t ht]; exact tendsto_const_nhds)
  have hY_0 : ∀ t ≤ 0, Y t = c₀ := fun t ht =>
    tendsto_nhds_unique (hY_lim t) (by simp_rw [hYn_0 _ t ht]; exact tendsto_const_nhds)
  -- Uniform convergence of An (φ k) → A and Yn (φ k) → Y on every (-∞, T]!
  have hA_unif : ∀ T ≥ 0, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t ≤ T, |An (φ k) t - A t| ≤ ε := by
    intro T hT ε hε
    obtain ⟨N, hN⟩ := hA_uc T hT ε hε
    refine ⟨N, fun k hk t ht => ?_⟩
    by_cases ht0 : t ≤ 0
    · rw [hAn_0 _ t ht0, hA_0 t ht0, sub_self, abs_zero]; exact le_of_lt hε
    · have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨le_of_lt (not_le.mp ht0), ht⟩
      exact le_of_tendsto (Tendsto.abs (tendsto_const_nhds.sub (hA_lim t)))
        (Filter.eventually_atTop.mpr ⟨N, fun m hm => le_of_lt (hN k hk m hm t ht_mem)⟩)
  have hY_unif : ∀ T ≥ 0, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t ≤ T, |Yn (φ k) t - Y t| ≤ ε := by
    intro T hT ε hε
    obtain ⟨N, hN⟩ := hY_uc T hT ε hε
    refine ⟨N, fun k hk t ht => ?_⟩
    by_cases ht0 : t ≤ 0
    · rw [hYn_0 _ t ht0, hY_0 t ht0, sub_self, abs_zero]; exact le_of_lt hε
    · have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨le_of_lt (not_le.mp ht0), ht⟩
      exact le_of_tendsto (Tendsto.abs (tendsto_const_nhds.sub (hY_lim t)))
        (Filter.eventually_atTop.mpr ⟨N, fun m hm => le_of_lt (hN k hk m hm t ht_mem)⟩)
  -- Continuity of A and Y on ℝ (from Lipschitzness on [0, T] + constant on (-∞, 0]).
  have hA_lip_lim : ∀ T ≥ 0, ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |A t₂ - A t₁| ≤ LA T * |t₂ - t₁| := fun T hT t₁ ht₁ t₂ ht₂ =>
    le_of_tendsto (Tendsto.abs ((hA_lim t₂).sub (hA_lim t₁)))
      (Filter.Eventually.of_forall fun k => hAn_lip (φ k) T hT t₁ ht₁ t₂ ht₂)
  have hY_lip_lim : ∀ T ≥ 0, ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |Y t₂ - Y t₁| ≤ LY T * |t₂ - t₁| := fun T hT t₁ ht₁ t₂ ht₂ =>
    le_of_tendsto (Tendsto.abs ((hY_lim t₂).sub (hY_lim t₁)))
      (Filter.Eventually.of_forall fun k => hYn_lip (φ k) T hT t₁ ht₁ t₂ ht₂)
  have hcont_of_lip : ∀ (f : ℝ → ℝ) (f₀ : ℝ) (Lfn : ℝ → ℝ),
      (∀ T, 0 ≤ Lfn T) → (∀ t ≤ 0, f t = f₀) →
      (∀ T ≥ 0, ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, |f t₂ - f t₁| ≤ Lfn T * |t₂ - t₁|) →
      Continuous f := by
    intro f f₀ Lfn hLnn hf0 hlip
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    set T := max t 0 + 1
    have hT : 0 ≤ T := by linarith [le_max_right t 0]
    have hLT_nn : 0 ≤ Lfn T := hLnn T
    refine ⟨min 1 (ε / (Lfn T + 1)), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hs1 : |s - t| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s - t| < ε / (Lfn T + 1) := lt_of_lt_of_le hs (min_le_right _ _)
    have hst_T : s ≤ T ∧ t ≤ T := ⟨by linarith [(abs_lt.mp hs1).2, le_max_left t 0],
      by linarith [le_max_left t 0]⟩
    have hmul : Lfn T * |s - t| < ε := by
      have h1 : |s - t| * (Lfn T + 1) < ε :=
        (lt_div_iff₀ (by positivity : 0 < Lfn T + 1)).mp hs2
      nlinarith [abs_nonneg (s - t)]
    by_cases ht0 : t ≤ 0
    · by_cases hs0 : s ≤ 0
      · rw [hf0 s hs0, hf0 t ht0, sub_self, abs_zero]; exact hε
      · have hs_nn : 0 ≤ s := le_of_lt (not_le.mp hs0)
        rw [hf0 t ht0, ← hf0 0 le_rfl]
        have hle := hlip T hT 0 ⟨le_rfl, hT⟩ s ⟨hs_nn, hst_T.1⟩
        rw [sub_zero, abs_of_nonneg hs_nn] at hle
        have : s ≤ |s - t| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        nlinarith [hLnn T]
    · have ht_nn : 0 ≤ t := le_of_lt (not_le.mp ht0)
      by_cases hs0 : s ≤ 0
      · rw [hf0 s hs0, ← hf0 0 le_rfl]
        have hle := hlip T hT t ⟨ht_nn, hst_T.2⟩ 0 ⟨le_rfl, hT⟩
        rw [zero_sub, abs_neg, abs_of_nonneg ht_nn] at hle
        have : t ≤ |s - t| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        nlinarith [hLnn T]
      · have hs_nn : 0 ≤ s := le_of_lt (not_le.mp hs0)
        exact lt_of_le_of_lt (hlip T hT t ⟨ht_nn, hst_T.2⟩ s ⟨hs_nn, hst_T.1⟩) hmul
  have hA_c : Continuous A := hcont_of_lip A A₀ LA hLA_nn hA_0 hA_lip_lim
  have hY_c : Continuous Y := hcont_of_lip Y c₀ LY hLY_nn hY_0 hY_lip_lim
  -- Delayed sequences An(φ k)(· - h(φ k)) → A and Yn(φ k)(· - h(φ k)) → Y uniformly on (-∞, T]!
  have hh_lim : Tendsto (fun k => h (φ k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (M.ρd * ε))
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos (φ k))]
    have hge : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (le_trans hk (hφ_mono.id_le k))
    have h1 : 1 / (M.ρd * ε) < (φ k : ℝ) + 1 := by linarith
    have h2 : 1 < ((φ k : ℝ) + 1) * (M.ρd * ε) := (div_lt_iff₀ (by positivity)).mp h1
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1), div_lt_iff₀ hρ]
    nlinarith
  have hAdel_unif : ∀ T ≥ 0, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t ≤ T,
      |An (φ k) (t - h (φ k)) - A t| ≤ ε := by
    intro T hT ε hε
    obtain ⟨N₁, hN₁⟩ := hA_unif T hT (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hh_lim) (ε / (2 * (LA T + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun k hk t ht => ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk) (t - h (φ k)) (by linarith [hh_pos (φ k)])
    have hhk : h (φ k) < ε / (2 * (LA T + 1)) := by
      have := hN₂ k (le_trans (le_max_right _ _) hk)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hh_pos (φ k))] at this
    have h2 : |A (t - h (φ k)) - A t| ≤ ε / 2 := by
      have hmul : LA T * h (φ k) ≤ ε / 2 := by
        have hm := (lt_div_iff₀ (by positivity : 0 < 2 * (LA T + 1))).mp hhk
        nlinarith [hLA_nn T, hh_pos (φ k)]
      by_cases ht0 : t ≤ 0
      · rw [hA_0 (t - h (φ k)) (by linarith [hh_pos (φ k)]), hA_0 t ht0, sub_self, abs_zero]
        exact le_of_lt (by positivity)
      · have ht_nn : 0 ≤ t := le_of_lt (not_le.mp ht0)
        by_cases htm : t - h (φ k) ≤ 0
        · rw [hA_0 (t - h (φ k)) htm, ← hA_0 0 le_rfl]
          have hle := hA_lip_lim T hT t ⟨ht_nn, ht⟩ 0 ⟨le_rfl, hT⟩
          rw [zero_sub, abs_neg, abs_of_nonneg ht_nn] at hle
          have : t ≤ h (φ k) := by linarith
          nlinarith [hLA_nn T]
        · have hle := hA_lip_lim T hT t ⟨ht_nn, ht⟩ (t - h (φ k))
            ⟨le_of_lt (not_le.mp htm), by linarith [hh_pos (φ k)]⟩
          rw [show t - h (φ k) - t = -h (φ k) by ring, abs_neg, abs_of_pos (hh_pos (φ k))] at hle
          linarith
    linarith [abs_sub_le (An (φ k) (t - h (φ k))) (A (t - h (φ k))) (A t)]
  have hYdel_unif : ∀ T ≥ 0, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t ≤ T,
      |Yn (φ k) (t - h (φ k)) - Y t| ≤ ε := by
    intro T hT ε hε
    obtain ⟨N₁, hN₁⟩ := hY_unif T hT (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hh_lim) (ε / (2 * (LY T + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun k hk t ht => ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk) (t - h (φ k)) (by linarith [hh_pos (φ k)])
    have hhk : h (φ k) < ε / (2 * (LY T + 1)) := by
      have := hN₂ k (le_trans (le_max_right _ _) hk)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hh_pos (φ k))] at this
    have h2 : |Y (t - h (φ k)) - Y t| ≤ ε / 2 := by
      have hmul : LY T * h (φ k) ≤ ε / 2 := by
        have hm := (lt_div_iff₀ (by positivity : 0 < 2 * (LY T + 1))).mp hhk
        nlinarith [hLY_nn T, hh_pos (φ k)]
      by_cases ht0 : t ≤ 0
      · rw [hY_0 (t - h (φ k)) (by linarith [hh_pos (φ k)]), hY_0 t ht0, sub_self, abs_zero]
        exact le_of_lt (by positivity)
      · have ht_nn : 0 ≤ t := le_of_lt (not_le.mp ht0)
        by_cases htm : t - h (φ k) ≤ 0
        · rw [hY_0 (t - h (φ k)) htm, ← hY_0 0 le_rfl]
          have hle := hY_lip_lim T hT t ⟨ht_nn, ht⟩ 0 ⟨le_rfl, hT⟩
          rw [zero_sub, abs_neg, abs_of_nonneg ht_nn] at hle
          have : t ≤ h (φ k) := by linarith
          nlinarith [hLY_nn T]
        · have hle := hY_lip_lim T hT t ⟨ht_nn, ht⟩ (t - h (φ k))
            ⟨le_of_lt (not_le.mp htm), by linarith [hh_pos (φ k)]⟩
          rw [show t - h (φ k) - t = -h (φ k) by ring, abs_neg, abs_of_pos (hh_pos (φ k))] at hle
          linarith
    linarith [abs_sub_le (Yn (φ k) (t - h (φ k))) (Y (t - h (φ k))) (Y t)]
  -- Define limit Ω := charOmega M c₀ A Y and prove Ωn (φ k) → Ω uniformly on [0, 1] × [0, T].
  let Ω : ℝ → ℝ → ℝ := charOmega M c₀ A Y
  have hmatch_lim : c₀ = (M.ω (Y 0) / M.ρd) * A 0 := by
    rw [hA_0 0 le_rfl, hY_0 0 le_rfl]; exact hmatch
  have hΩ_unif : ∀ T ≥ 0, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1,
      |Ωn (φ k) x t - Ω x t| ≤ ε := by
    intro T hT ε hε
    set E_M : ℝ := Real.exp ((M.b + C_α) / M.ρd)
    set C_M : ℝ := (1 + M.ω 0 / M.ρd) * B T + c₀ + 1
    have hE_M_pos : 0 < E_M := Real.exp_pos _
    have hC_M_pos : 0 < C_M := by have := hB_pos T; positivity
    -- Uniform continuity of α on [0, 1] × [0, B T] and ω on [0, K₀ * B T].
    have hα_uc : UniformContinuousOn (Function.uncurry M.α) (Icc 0 1 ×ˢ Icc 0 (B T)) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (M.α_continuousOn.mono fun p hp => ⟨hp.1, hp.2.1⟩)
    have hω_uc : UniformContinuousOn M.ω (Icc 0 (K₀ * B T)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (M.ω_continuousOn.mono fun y hy => hy.1)
    set η_α : ℝ := min 1 (ε * M.ρd / (4 * C_M * E_M * Real.exp (1 / M.ρd)))
    have hη_α_pos : 0 < η_α := by positivity
    obtain ⟨δ_α, hδ_α_pos, hδ_α⟩ := Metric.uniformContinuousOn_iff.mp hα_uc η_α hη_α_pos
    set η_ω : ℝ := ε * M.ρd / (4 * (B T + 1) * E_M)
    have hη_ω_pos : 0 < η_ω := by have := hB_pos T; positivity
    obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ := Metric.uniformContinuousOn_iff.mp hω_uc η_ω hη_ω_pos
    set η_A : ℝ := min (δ_α / 2) (ε * M.ρd / (4 * M.ω 0 * E_M))
    have hη_A_pos : 0 < η_A := by positivity
    obtain ⟨N₁, hN₁⟩ := hAdel_unif T hT η_A hη_A_pos
    obtain ⟨N₂, hN₂⟩ := hYdel_unif T hT (δ_ω / 2) (by positivity)
    refine ⟨max N₁ N₂, fun k hk t ht x hx => ?_⟩
    have hAd_k := hN₁ k (le_trans (le_max_left _ _) hk)
    have hYd_k := hN₂ k (le_trans (le_max_right _ _) hk)
    have hA_le_BT : ∀ s ≤ T, A s ≤ B T := fun s hs =>
      le_of_tendsto (hA_lim s) (Filter.Eventually.of_forall fun m => hAn_le_B (φ m) T hT s hs)
    have hY_le_BT : ∀ s ≤ T, Y s ≤ K₀ * B T := fun s hs => by
      by_cases hs0 : s ≤ 0
      · rw [hY_0 s hs0]
        have h1 : 1 ≤ K₀ := by
          have : 1 ≤ Real.exp (M.b / M.ρd) := Real.one_le_exp (by positivity)
          dsimp only [K₀]; nlinarith [div_nonneg (le_of_lt hω0) (le_of_lt hρ)]
        nlinarith [hc₀_le_B T hT]
      · exact le_of_tendsto (hY_lim s)
          (Filter.Eventually.of_forall fun m => hYn_le (φ m) T hT s ⟨le_of_lt (not_le.mp hs0), hs⟩)
    have hα_close : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ≤ T,
        |M.α z (An (φ k) (s - h (φ k))) - M.α z (A s)| < η_α := fun z hz s hs => by
      have hd : dist (z, An (φ k) (s - h (φ k))) (z, A s) < δ_α := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt hδ_α_pos
          (by linarith [hAd_k s hs, min_le_left (δ_α / 2) (ε * M.ρd / (4 * M.ω 0 * E_M))])
      have h1 := hδ_α (z, An (φ k) (s - h (φ k)))
        ⟨hz, ⟨hAn_nn _ _, hAn_le_B (φ k) T hT _ (by linarith [hh_pos (φ k)])⟩⟩
        (z, A s) ⟨hz, ⟨hA_nn s, hA_le_BT s hs⟩⟩ hd
      simpa [Real.dist_eq] using h1
    -- Helper: |exp u1 - exp u2| ≤ E_M * exp(1/ρd) * |u1 - u2| for u2 ≤ (b+C_α)/ρd, |u1-u2| ≤ 1/ρd.
    have hexp_diff : ∀ u1 u2 : ℝ, u2 ≤ (M.b + C_α) / M.ρd → |u1 - u2| ≤ η_α / M.ρd →
        |Real.exp u1 - Real.exp u2| ≤ E_M * Real.exp (1 / M.ρd) * (η_α / M.ρd) :=
      fun u1 u2 hu2 hdu => by
      have heq : Real.exp u1 - Real.exp u2 = Real.exp u2 * (Real.exp (u1 - u2) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlip : |Real.exp (u1 - u2) - 1| ≤ |u1 - u2| * Real.exp |u1 - u2| := by
        rcases le_total 0 (u1 - u2) with hnn | hnp
        · rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hnn))]
          have h1 := Real.add_one_le_exp (-(u1 - u2))
          have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (u1 - u2)))
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
        · rw [abs_of_nonpos hnp, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hnp))]
          have h1 := Real.add_one_le_exp (u1 - u2)
          have h2 : 1 ≤ Real.exp (-(u1 - u2)) := Real.one_le_exp (by linarith)
          nlinarith
      have hdu1 : |u1 - u2| ≤ 1 / M.ρd :=
        le_trans hdu (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hρ))
      have h1 : |Real.exp (u1 - u2) - 1| ≤ Real.exp (1 / M.ρd) * (η_α / M.ρd) :=
        le_trans hlip (by
          calc |u1 - u2| * Real.exp |u1 - u2|
              ≤ (η_α / M.ρd) * Real.exp (1 / M.ρd) :=
                mul_le_mul hdu (Real.exp_le_exp.mpr hdu1)
                  (le_of_lt (Real.exp_pos _)) (by positivity)
            _ = Real.exp (1 / M.ρd) * (η_α / M.ρd) := mul_comm _ _)
      calc Real.exp u2 * |Real.exp (u1 - u2) - 1|
          ≤ E_M * (Real.exp (1 / M.ρd) * (η_α / M.ρd)) :=
            mul_le_mul (Real.exp_le_exp.mpr hu2) h1 (abs_nonneg _) (le_of_lt hE_M_pos)
        _ = E_M * Real.exp (1 / M.ρd) * (η_α / M.ρd) := by ring
    have hη_α_bound : C_M * (E_M * Real.exp (1 / M.ρd) * (η_α / M.ρd)) ≤ ε / 4 := by
      have h1 : η_α ≤ ε * M.ρd / (4 * C_M * E_M * Real.exp (1 / M.ρd)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 4 * C_M * E_M * Real.exp (1 / M.ρd))).mp h1
      have h3 : C_M * (E_M * Real.exp (1 / M.ρd) * (η_α / M.ρd)) * (4 * M.ρd) =
          η_α * (4 * C_M * E_M * Real.exp (1 / M.ρd)) := by field_simp [ne_of_gt hρ]
      nlinarith
    dsimp only [Ωn, Ω]; unfold charOmega
    split_ifs with hxt
    · set τ := t - x / M.ρd
      have hτ_le : τ ≤ T := by
        have : 0 ≤ x / M.ρd := div_nonneg hx.1 (le_of_lt hρ); linarith [ht.2]
      set u1 := ∫ u in (0 : ℝ)..(x / M.ρd), (M.b - M.α (M.ρd * u) (An (φ k) (τ + u - h (φ k))))
      set u2 := ∫ u in (0 : ℝ)..(x / M.ρd), (M.b - M.α (M.ρd * u) (A (τ + u)))
      have hu2_le : u2 ≤ (M.b + C_α) / M.ρd := by
        have habs := abs_integral_le_const_mul (div_nonneg hx.1 (le_of_lt hρ))
          (f := fun u => M.b - M.α (M.ρd * u) (A (τ + u))) (C := M.b + C_α) fun u hu => by
            have hxu : M.ρd * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by
              have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
              rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1; exact h1.trans hx.2⟩
            have h1 := M.α_pos (M.ρd * u) hxu (A (τ + u)) (hA_nn _)
            have h2 := hC_α (M.ρd * u) hxu (A (τ + u)) (hA_nn _)
            rw [abs_le]; constructor <;> linarith
        have h1 : (M.b + C_α) * (x / M.ρd - 0) ≤ (M.b + C_α) * (1 / M.ρd) :=
          mul_le_mul_of_nonneg_left
            (by linarith [div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)]) (by positivity)
        have h2 := (abs_le.mp habs).2
        linarith [show (M.b + C_α) * (1 / M.ρd) = (M.b + C_α) / M.ρd by ring]
      have hdu : |u1 - u2| ≤ η_α / M.ρd := by
        have hi1 : IntervalIntegrable (fun u => M.b - M.α (M.ρd * u) (An (φ k) (τ + u - h (φ k))))
            volume 0 (x / M.ρd) :=
          (continuousOn_const.sub (M.α_continuousOn.comp
            ((continuousOn_const.mul continuousOn_id).prodMk
              (((hAn_c (φ k)).comp
                ((continuous_const.add continuous_id).sub continuous_const)).continuousOn))
            fun u (hu : u ∈ Icc 0 (x / M.ρd)) => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], by
              have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
              rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1; exact h1.trans hx.2⟩,
              hAn_nn _ _⟩)).intervalIntegrable_of_Icc (div_nonneg hx.1 (le_of_lt hρ))
        have hi2 : IntervalIntegrable (fun u => M.b - M.α (M.ρd * u) (A (τ + u)))
            volume 0 (x / M.ρd) :=
          (continuousOn_const.sub (M.α_continuousOn.comp
            ((continuousOn_const.mul continuousOn_id).prodMk
              (hA_c.comp (continuous_const.add continuous_id)).continuousOn)
            fun u (hu : u ∈ Icc 0 (x / M.ρd)) => ⟨⟨show 0 ≤ M.ρd * u by nlinarith [hu.1], by
              have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
              rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1; exact h1.trans hx.2⟩,
              hA_nn _⟩)).intervalIntegrable_of_Icc (div_nonneg hx.1 (le_of_lt hρ))
        have heq : u1 - u2 = ∫ u in (0 : ℝ)..(x / M.ρd),
            (M.α (M.ρd * u) (A (τ + u)) - M.α (M.ρd * u) (An (φ k) (τ + u - h (φ k)))) := by
          dsimp only [u1, u2]; rw [← integral_sub hi1 hi2]
          exact intervalIntegral.integral_congr fun u _ => by ring
        rw [heq]
        have habs := abs_integral_le_const_mul (div_nonneg hx.1 (le_of_lt hρ))
          (C := η_α) fun u hu => by
          have hxu : M.ρd * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by
            have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
            rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1; exact h1.trans hx.2⟩
          rw [abs_sub_comm]
          exact le_of_lt (hα_close _ hxu (τ + u) (by dsimp only [τ]; linarith [hu.2, ht.2]))
        have h1 : η_α * (x / M.ρd - 0) ≤ η_α * (1 / M.ρd) :=
          mul_le_mul_of_nonneg_left
            (by linarith [div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)]) (le_of_lt hη_α_pos)
        linarith [show η_α * (1 / M.ρd) = η_α / M.ρd by ring]
      have hu1_le : Real.exp u1 ≤ E_M := by
        have h1 : u1 ≤ (M.b + C_α) / M.ρd := by
          have habs := abs_integral_le_const_mul (div_nonneg hx.1 (le_of_lt hρ))
            (f := fun u => M.b - M.α (M.ρd * u) (An (φ k) (τ + u - h (φ k))))
            (C := M.b + C_α) fun u hu => by
              have hxu : M.ρd * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by
                have h1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hρ)
                rw [mul_div_cancel₀ _ (ne_of_gt hρ)] at h1; exact h1.trans hx.2⟩
              have h1 := M.α_pos (M.ρd * u) hxu (An (φ k) (τ + u - h (φ k))) (hAn_nn _ _)
              have h2 := hC_α (M.ρd * u) hxu (An (φ k) (τ + u - h (φ k))) (hAn_nn _ _)
              rw [abs_le]; constructor <;> linarith
          have h2 : (M.b + C_α) * (x / M.ρd - 0) ≤ (M.b + C_α) * (1 / M.ρd) :=
            mul_le_mul_of_nonneg_left
              (by linarith [div_le_div_of_nonneg_right hx.2 (le_of_lt hρ)]) (by positivity)
          linarith [(abs_le.mp habs).2, show (M.b + C_α) * (1 / M.ρd) = (M.b + C_α) / M.ρd by ring]
        exact Real.exp_le_exp.mpr h1
      set p1 := (M.ω (Yn (φ k) (τ - h (φ k))) / M.ρd) * An (φ k) (τ - h (φ k))
      set p2 := (M.ω (Y τ) / M.ρd) * A τ
      have hp_diff : |p1 - p2| * Real.exp u1 ≤ ε / 2 := by
        have hω_d : |M.ω (Yn (φ k) (τ - h (φ k))) - M.ω (Y τ)| < η_ω := by
          have hYdel_le : Yn (φ k) (τ - h (φ k)) ≤ K₀ * B T := by
            by_cases h0 : τ - h (φ k) ≤ 0
            · rw [hYn_0 _ _ h0]
              have : 1 ≤ K₀ := by
                have := Real.one_le_exp (by positivity : 0 ≤ M.b / M.ρd)
                dsimp only [K₀]; nlinarith [div_nonneg (le_of_lt hω0) (le_of_lt hρ)]
              nlinarith [hc₀_le_B T hT]
            · exact hYn_le (φ k) T hT _ ⟨le_of_lt (not_le.mp h0), by linarith [hh_pos (φ k)]⟩
          have hd : dist (Yn (φ k) (τ - h (φ k))) (Y τ) < δ_ω := by
            rw [Real.dist_eq]; linarith [hYd_k τ hτ_le]
          simpa [Real.dist_eq] using hδ_ω _ ⟨hYn_nn _ _, hYdel_le⟩ _ ⟨hY_nn _, hY_le_BT τ hτ_le⟩ hd
        have hdecomp : p1 - p2 =
            ((M.ω (Yn (φ k) (τ - h (φ k))) - M.ω (Y τ)) / M.ρd) * An (φ k) (τ - h (φ k)) +
            (M.ω (Y τ) / M.ρd) * (An (φ k) (τ - h (φ k)) - A τ) := by dsimp only [p1, p2]; ring
        have h1 : |((M.ω (Yn (φ k) (τ - h (φ k))) - M.ω (Y τ)) / M.ρd) * An (φ k) (τ - h (φ k))| ≤
            (η_ω / M.ρd) * B T := by
          rw [abs_mul, abs_div, abs_of_pos hρ, abs_of_nonneg (hAn_nn _ _)]
          exact mul_le_mul (div_le_div_of_nonneg_right (le_of_lt hω_d) (le_of_lt hρ))
            (hAn_le_B (φ k) T hT _ (by linarith [hh_pos (φ k)])) (hAn_nn _ _) (by positivity)
        have h2 : |(M.ω (Y τ) / M.ρd) * (An (φ k) (τ - h (φ k)) - A τ)| ≤ (M.ω 0 / M.ρd) * η_A := by
          rw [abs_mul, abs_div, abs_of_pos hρ, abs_of_pos (M.ω_pos _ (hY_nn _))]
          exact mul_le_mul (div_le_div_of_nonneg_right
            (M.ω_strictAntiOn.antitoneOn le_rfl (hY_nn _) (hY_nn _)) (le_of_lt hρ))
            (hAd_k τ hτ_le) (abs_nonneg _) (by positivity)
        have h3 : (η_ω / M.ρd) * B T * E_M ≤ ε / 4 := by
          have : (η_ω / M.ρd) * (B T + 1) * E_M = ε / 4 := by
            dsimp only [η_ω]
            field_simp [ne_of_gt hρ, ne_of_gt (by positivity : 0 < B T + 1), ne_of_gt hE_M_pos]
          have : (η_ω / M.ρd) * B T * E_M ≤ (η_ω / M.ρd) * (B T + 1) * E_M := by
            have : 0 ≤ (η_ω / M.ρd) * E_M := by positivity
            nlinarith
          linarith
        have h4 : (M.ω 0 / M.ρd) * η_A * E_M ≤ ε / 4 := by
          have hle : η_A ≤ ε * M.ρd / (4 * M.ω 0 * E_M) := min_le_right _ _
          have hm := (le_div_iff₀ (by positivity : 0 < 4 * M.ω 0 * E_M)).mp hle
          have heq : (M.ω 0 / M.ρd) * η_A * E_M * (4 * M.ρd) = η_A * (4 * M.ω 0 * E_M) := by
            field_simp [ne_of_gt hρ]
          nlinarith
        have hsum : |p1 - p2| ≤ (η_ω / M.ρd) * B T + (M.ω 0 / M.ρd) * η_A := by
          rw [hdecomp]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
        calc |p1 - p2| * Real.exp u1 ≤ ((η_ω / M.ρd) * B T + (M.ω 0 / M.ρd) * η_A) * E_M :=
              mul_le_mul hsum hu1_le (le_of_lt (Real.exp_pos _)) (by have := hB_pos T; positivity)
          _ = (η_ω / M.ρd) * B T * E_M + (M.ω 0 / M.ρd) * η_A * E_M := by ring
          _ ≤ ε / 4 + ε / 4 := add_le_add h3 h4
          _ = ε / 2 := by ring
      have hp2_le : p2 ≤ C_M := by
        have h1 : p2 ≤ (M.ω 0 / M.ρd) * B T :=
          mul_le_mul (div_le_div_of_nonneg_right
            (M.ω_strictAntiOn.antitoneOn le_rfl (hY_nn _) (hY_nn _)) (le_of_lt hρ))
            (hA_le_BT τ hτ_le) (hA_nn _) (by positivity)
        dsimp only [C_M]; nlinarith [hB_pos T]
      have hdecomp_all : p1 * Real.exp u1 - p2 * Real.exp u2 =
          (p1 - p2) * Real.exp u1 + p2 * (Real.exp u1 - Real.exp u2) := by ring
      change |p1 * Real.exp u1 - p2 * Real.exp u2| ≤ ε
      rw [hdecomp_all]
      have hterm1 : |(p1 - p2) * Real.exp u1| ≤ ε / 2 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hp_diff
      have hterm2 : |p2 * (Real.exp u1 - Real.exp u2)| ≤ ε / 4 := by
        have hp2_nn : 0 ≤ p2 :=
          mul_nonneg (div_nonneg (le_of_lt (M.ω_pos _ (hY_nn _))) (le_of_lt hρ)) (hA_nn _)
        rw [abs_mul, abs_of_nonneg hp2_nn]
        exact le_trans (mul_le_mul hp2_le (hexp_diff u1 u2 hu2_le hdu)
          (abs_nonneg _) (le_of_lt hC_M_pos)) hη_α_bound
      linarith [abs_add_le ((p1 - p2) * Real.exp u1) (p2 * (Real.exp u1 - Real.exp u2))]
    · have hxt' : M.ρd * t < x := not_le.mp hxt
      have ht_le : t ≤ 1 / M.ρd := (le_div_iff₀ hρ).mpr (by linarith [hx.2])
      set u1 := ∫ u in (0 : ℝ)..t, (M.b - M.α (x - M.ρd * t + M.ρd * u) (An (φ k) (u - h (φ k))))
      set u2 := ∫ u in (0 : ℝ)..t, (M.b - M.α (x - M.ρd * t + M.ρd * u) (A u))
      have hu2_le : u2 ≤ (M.b + C_α) / M.ρd := by
        have habs := abs_integral_le_const_mul ht.1
          (f := fun u => M.b - M.α (x - M.ρd * t + M.ρd * u) (A u)) (C := M.b + C_α) fun u hu => by
            have hxu : x - M.ρd * t + M.ρd * u ∈ Icc (0 : ℝ) 1 :=
              ⟨by nlinarith [hu.1, hxt'], by nlinarith [hu.2, hx.2]⟩
            have h1 := M.α_pos (x - M.ρd * t + M.ρd * u) hxu (A u) (hA_nn _)
            have h2 := hC_α (x - M.ρd * t + M.ρd * u) hxu (A u) (hA_nn _)
            rw [abs_le]; constructor <;> linarith
        have h1 : (M.b + C_α) * (t - 0) ≤ (M.b + C_α) * (1 / M.ρd) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [(abs_le.mp habs).2, show (M.b + C_α) * (1 / M.ρd) = (M.b + C_α) / M.ρd by ring]
      have hdu : |u1 - u2| ≤ η_α / M.ρd := by
        have hi1 : IntervalIntegrable
            (fun u => M.b - M.α (x - M.ρd * t + M.ρd * u) (An (φ k) (u - h (φ k)))) volume 0 t :=
          (continuousOn_const.sub (M.α_continuousOn.comp
            ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
              ((hAn_c (φ k)).comp (continuous_id.sub continuous_const)).continuousOn)
            fun u (hu : u ∈ Icc 0 t) =>
              ⟨⟨show 0 ≤ x - M.ρd * t + M.ρd * u by nlinarith [hu.1, hxt'],
                show x - M.ρd * t + M.ρd * u ≤ 1 by nlinarith [hu.2, hx.2]⟩,
                hAn_nn _ _⟩)).intervalIntegrable_of_Icc ht.1
        have hi2 : IntervalIntegrable
            (fun u => M.b - M.α (x - M.ρd * t + M.ρd * u) (A u)) volume 0 t :=
          (continuousOn_const.sub (M.α_continuousOn.comp
            ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).prodMk
              hA_c.continuousOn)
            fun u (hu : u ∈ Icc 0 t) =>
              ⟨⟨show 0 ≤ x - M.ρd * t + M.ρd * u by nlinarith [hu.1, hxt'],
                show x - M.ρd * t + M.ρd * u ≤ 1 by nlinarith [hu.2, hx.2]⟩,
                hA_nn _⟩)).intervalIntegrable_of_Icc ht.1
        have heq : u1 - u2 = ∫ u in (0 : ℝ)..t,
            (M.α (x - M.ρd * t + M.ρd * u) (A u) -
              M.α (x - M.ρd * t + M.ρd * u) (An (φ k) (u - h (φ k)))) := by
          dsimp only [u1, u2]; rw [← integral_sub hi1 hi2]
          exact intervalIntegral.integral_congr fun u _ => by ring
        rw [heq]
        have habs := abs_integral_le_const_mul ht.1 (C := η_α) fun u hu => by
          have hxu : x - M.ρd * t + M.ρd * u ∈ Icc (0 : ℝ) 1 :=
            ⟨by nlinarith [hu.1, hxt'], by nlinarith [hu.2, hx.2]⟩
          rw [abs_sub_comm]
          exact le_of_lt (hα_close _ hxu u (le_trans hu.2 ht.2))
        have h1 : η_α * (t - 0) ≤ η_α * (1 / M.ρd) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hη_α_pos)
        linarith [show η_α * (1 / M.ρd) = η_α / M.ρd by ring]
      change |c₀ * Real.exp u1 - c₀ * Real.exp u2| ≤ ε
      rw [← mul_sub, abs_mul, abs_of_pos hc₀_pos]
      have hc_le : c₀ ≤ C_M := by
        dsimp only [C_M]
        have : 0 ≤ (1 + M.ω 0 / M.ρd) * B T := by have := hB_pos T; positivity
        linarith
      have h1 := le_trans (mul_le_mul hc_le (hexp_diff u1 u2 hu2_le hdu) (abs_nonneg _)
        (le_of_lt hC_M_pos)) hη_α_bound
      linarith
  -- Pass to the limit in Y(t) = ∫₀¹ Ω(x, t) dx and A(t) = A₀ + ∫₀^t (...) ds.
  have hΩ_c : ContinuousOn (Function.uncurry Ω) (Icc 0 1 ×ˢ Ici 0) :=
    charOmega_continuousOn M hA_c hY_c hA_nn hY_nn hmatch_lim
  have hY_int : ∀ t ≥ 0, Y t = ∫ x in (0 : ℝ)..1, Ω x t := fun t ht => by
    have hlim_rhs : Tendsto (fun k => ∫ x in (0 : ℝ)..1, Ωn (φ k) x t) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, Ω x t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hΩ_unif t ht (ε / 2) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      have hΩk_c : ContinuousOn (fun x => Ωn (φ k) x t) (Icc 0 1) :=
        (charOmega_continuousOn M ((hAn_c (φ k)).comp (continuous_id.sub continuous_const))
          ((hYn_c (φ k)).comp (continuous_id.sub continuous_const))
          (fun s => hAn_nn _ _) (fun s => hYn_nn _ _)
          (by change c₀ = (M.ω (Yn (φ k) (0 - h (φ k))) / M.ρd) * An (φ k) (0 - h (φ k))
              rw [hAn_0 _ (0 - h (φ k)) (by linarith [hh_pos (φ k)]),
                  hYn_0 _ (0 - h (φ k)) (by linarith [hh_pos (φ k)])]; exact hmatch)).comp
          (continuousOn_id.prodMk continuousOn_const) fun x (hx : x ∈ Icc 0 1) => ⟨hx, ht⟩
      have hΩ_ct : ContinuousOn (fun x => Ω x t) (Icc 0 1) :=
        hΩ_c.comp (continuousOn_id.prodMk continuousOn_const) fun x (hx : x ∈ Icc 0 1) => ⟨hx, ht⟩
      rw [Real.dist_eq, ← integral_sub (hΩk_c.intervalIntegrable_of_Icc zero_le_one)
        (hΩ_ct.intervalIntegrable_of_Icc zero_le_one)]
      have hle := abs_integral_le_const_mul zero_le_one fun x hx => hN k hk t ⟨ht, le_rfl⟩ x hx
      linarith
    have hlim_lhs : Tendsto (fun k => ∫ x in (0 : ℝ)..1, Ωn (φ k) x t) atTop (𝓝 (Y t)) := by
      simpa [hYn_eq _ t ht] using hY_lim t
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hA_int : ∀ t ≥ 0, A t = A₀ + ∫ s in (0 : ℝ)..t,
      (-M.ω (Y s) * A s + ∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s) := fun t ht => by
    let G : ℝ → ℝ := fun s => -M.ω (Y s) * A s + ∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s
    let Gk : ℕ → ℝ → ℝ := fun k s =>
      -M.ω (Yn (φ k) (s - h (φ k))) * An (φ k) s +
        ∫ x in (0 : ℝ)..1, M.α x (An (φ k) (s - h (φ k))) * Ωn (φ k) x s
    have hG_c : ContinuousOn G (Ici 0) :=
      ((M.ω_continuousOn.comp hY_c.continuousOn fun s _ => hY_nn s).neg.mul hA_c.continuousOn).add
        (continuousOn_integral_01 ((M.α_continuousOn.comp
          ((continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))).prodMk
            (hA_c.comp continuous_snd).continuousOn)
          fun p hp => ⟨hp.1, hA_nn _⟩).mul hΩ_c))
    -- Uniform convergence Gk k → G on [0, t].
    have hG_unif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ s ∈ Icc (0 : ℝ) t, |Gk k s - G s| ≤ ε := by
      intro ε hε
      have hα_uc : UniformContinuousOn (Function.uncurry M.α) (Icc 0 1 ×ˢ Icc 0 (B t)) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (M.α_continuousOn.mono fun p hp => ⟨hp.1, hp.2.1⟩)
      have hω_uc : UniformContinuousOn M.ω (Icc 0 (K₀ * B t)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (M.ω_continuousOn.mono fun y hy => hy.1)
      obtain ⟨δ_α, hδ_α_pos, hδ_α⟩ := Metric.uniformContinuousOn_iff.mp hα_uc
        (ε / (4 * (K₀ * B t + 1))) (by have := hB_pos t; positivity)
      obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ := Metric.uniformContinuousOn_iff.mp hω_uc
        (ε / (4 * (B t + 1))) (by have := hB_pos t; positivity)
      obtain ⟨N₁, hN₁⟩ := hA_unif t ht (ε / (4 * M.ω 0)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hYdel_unif t ht (δ_ω / 2) (by positivity)
      obtain ⟨N₃, hN₃⟩ := hAdel_unif t ht (δ_α / 2) (by positivity)
      obtain ⟨N₄, hN₄⟩ := hΩ_unif t ht (ε / (4 * (C_α + 1))) (by positivity)
      refine ⟨max (max N₁ N₂) (max N₃ N₄), fun k hk s hs => ?_⟩
      have hk1 : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      have hk2 : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      have hk3 : N₃ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      have hk4 : N₄ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      have hA_le_Bt : A s ≤ B t :=
        le_of_tendsto (hA_lim s) (Filter.Eventually.of_forall fun m => hAn_le_B (φ m) t ht s hs.2)
      have hY_le_Bt : Y s ≤ K₀ * B t :=
        le_of_tendsto (hY_lim s) (Filter.Eventually.of_forall fun m => hYn_le (φ m) t ht s hs)
      have hYdel_le : Yn (φ k) (s - h (φ k)) ≤ K₀ * B t := by
        by_cases h0 : s - h (φ k) ≤ 0
        · rw [hYn_0 _ _ h0]
          have : 1 ≤ K₀ := by
            have := Real.one_le_exp (by positivity : 0 ≤ M.b / M.ρd)
            dsimp only [K₀]; nlinarith [div_nonneg (le_of_lt hω0) (le_of_lt hρ)]
          nlinarith [hc₀_le_B t ht]
        · exact hYn_le (φ k) t ht _ ⟨le_of_lt (not_le.mp h0), by linarith [hs.2, hh_pos (φ k)]⟩
      have hω_d : |M.ω (Yn (φ k) (s - h (φ k))) - M.ω (Y s)| < ε / (4 * (B t + 1)) := by
        have hd : dist (Yn (φ k) (s - h (φ k))) (Y s) < δ_ω := by
          rw [Real.dist_eq]; linarith [hN₂ k hk2 s hs.2]
        simpa [Real.dist_eq] using hδ_ω _ ⟨hYn_nn _ _, hYdel_le⟩ _ ⟨hY_nn _, hY_le_Bt⟩ hd
      have hpart1 :
          |(-M.ω (Yn (φ k) (s - h (φ k))) * An (φ k) s) - (-M.ω (Y s) * A s)| ≤ ε / 2 := by
        have heq : -M.ω (Yn (φ k) (s - h (φ k))) * An (φ k) s - (-M.ω (Y s) * A s) =
            -(M.ω (Yn (φ k) (s - h (φ k))) - M.ω (Y s)) * An (φ k) s -
              M.ω (Y s) * (An (φ k) s - A s) := by ring
        rw [heq]
        have ha : |-(M.ω (Yn (φ k) (s - h (φ k))) - M.ω (Y s)) * An (φ k) s| ≤ ε / 4 := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (hAn_nn _ _)]
          have h1 : |M.ω (Yn (φ k) (s - h (φ k))) - M.ω (Y s)| * An (φ k) s ≤
              (ε / (4 * (B t + 1))) * B t :=
            mul_le_mul (le_of_lt hω_d) (hAn_le_B (φ k) t ht s hs.2)
              (hAn_nn _ _) (by have := hB_pos t; positivity)
          have h2 : (ε / (4 * (B t + 1))) * (B t + 1) = ε / 4 := by
            field_simp [ne_of_gt (by have := hB_pos t; positivity : 0 < B t + 1)]
          have h3 : (ε / (4 * (B t + 1))) * B t ≤ (ε / (4 * (B t + 1))) * (B t + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by have := hB_pos t; positivity)
          linarith
        have hb' : |M.ω (Y s) * (An (φ k) s - A s)| ≤ ε / 4 := by
          rw [abs_mul, abs_of_pos (M.ω_pos _ (hY_nn _))]
          have h1 : M.ω (Y s) * |An (φ k) s - A s| ≤ M.ω 0 * (ε / (4 * M.ω 0)) :=
            mul_le_mul (M.ω_strictAntiOn.antitoneOn le_rfl (hY_nn _) (hY_nn _))
              (hN₁ k hk1 s hs.2) (abs_nonneg _) (le_of_lt hω0)
          have h2 : M.ω 0 * (ε / (4 * M.ω 0)) = ε / 4 := by field_simp [ne_of_gt hω0]
          linarith
        linarith [abs_sub (-(M.ω (Yn (φ k) (s - h (φ k))) - M.ω (Y s)) * An (φ k) s)
          (M.ω (Y s) * (An (φ k) s - A s))]
      have hpart2 : |(∫ x in (0 : ℝ)..1, M.α x (An (φ k) (s - h (φ k))) * Ωn (φ k) x s) -
          (∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s)| ≤ ε / 2 := by
        have hΩk_c : ContinuousOn (fun x => Ωn (φ k) x s) (Icc 0 1) :=
          (charOmega_continuousOn M ((hAn_c (φ k)).comp (continuous_id.sub continuous_const))
            ((hYn_c (φ k)).comp (continuous_id.sub continuous_const))
            (fun u => hAn_nn _ _) (fun u => hYn_nn _ _)
            (by change c₀ = (M.ω (Yn (φ k) (0 - h (φ k))) / M.ρd) * An (φ k) (0 - h (φ k))
                rw [hAn_0 _ (0 - h (φ k)) (by linarith [hh_pos (φ k)]),
                    hYn_0 _ (0 - h (φ k)) (by linarith [hh_pos (φ k)])]; exact hmatch)).comp
            (continuousOn_id.prodMk continuousOn_const) fun x (hx : x ∈ Icc 0 1) => ⟨hx, hs.1⟩
        have hΩ_cs : ContinuousOn (fun x => Ω x s) (Icc 0 1) :=
          hΩ_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun x (hx : x ∈ Icc 0 1) => ⟨hx, hs.1⟩
        have hi1 : IntervalIntegrable
            (fun x => M.α x (An (φ k) (s - h (φ k))) * Ωn (φ k) x s) volume 0 1 :=
          ((M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun x (hx : x ∈ Icc 0 1) => ⟨hx, hAn_nn _ _⟩).mul
              hΩk_c).intervalIntegrable_of_Icc zero_le_one
        have hi2 : IntervalIntegrable (fun x => M.α x (A s) * Ω x s) volume 0 1 :=
          ((M.α_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun x (hx : x ∈ Icc 0 1) => ⟨hx, hA_nn _⟩).mul
              hΩ_cs).intervalIntegrable_of_Icc zero_le_one
        rw [← integral_sub hi1 hi2]
        simpa [sub_zero, mul_one] using abs_integral_le_const_mul zero_le_one
          (C := ε / 2) fun x hx => by
          have heq : M.α x (An (φ k) (s - h (φ k))) * Ωn (φ k) x s - M.α x (A s) * Ω x s =
              (M.α x (An (φ k) (s - h (φ k))) - M.α x (A s)) * Ωn (φ k) x s +
              M.α x (A s) * (Ωn (φ k) x s - Ω x s) := by ring
          rw [heq]
          have hα_d :
              |M.α x (An (φ k) (s - h (φ k))) - M.α x (A s)| < ε / (4 * (K₀ * B t + 1)) := by
            have hd : dist (x, An (φ k) (s - h (φ k))) (x, A s) < δ_α := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq]
              exact max_lt hδ_α_pos (by linarith [hN₃ k hk3 s hs.2])
            simpa [Real.dist_eq] using hδ_α _
              ⟨hx, ⟨hAn_nn _ _, hAn_le_B (φ k) t ht _ (by linarith [hs.2, hh_pos (φ k)])⟩⟩
              _ ⟨hx, ⟨hA_nn s, hA_le_Bt⟩⟩ hd
          have ha : |(M.α x (An (φ k) (s - h (φ k))) - M.α x (A s)) * Ωn (φ k) x s| ≤ ε / 4 := by
            rw [abs_mul, abs_of_nonneg (charOmega_nonneg M (le_of_lt hc₀_pos)
              (fun u => hAn_nn _ _) (fun u => hYn_nn _ _) x s)]
            have h1 := mul_le_mul (le_of_lt hα_d) (hΩn_le (φ k) t ht s hs x hx)
              (charOmega_nonneg M (le_of_lt hc₀_pos)
                (fun u => hAn_nn _ _) (fun u => hYn_nn _ _) x s)
              (by have := hB_pos t; positivity)
            have h2 : (ε / (4 * (K₀ * B t + 1))) * (K₀ * B t + 1) = ε / 4 := by
              field_simp [ne_of_gt (by have := hB_pos t; positivity : 0 < K₀ * B t + 1)]
            have h3 : (ε / (4 * (K₀ * B t + 1))) * (K₀ * B t) ≤
                (ε / (4 * (K₀ * B t + 1))) * (K₀ * B t + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by have := hB_pos t; positivity)
            linarith
          have hb' : |M.α x (A s) * (Ωn (φ k) x s - Ω x s)| ≤ ε / 4 := by
            rw [abs_mul, abs_of_pos (M.α_pos x hx _ (hA_nn s))]
            have h1 := mul_le_mul (hC_α x hx _ (hA_nn s)) (hN₄ k hk4 s hs x hx)
              (abs_nonneg _) hC_α_nn
            have h2 : (C_α + 1) * (ε / (4 * (C_α + 1))) = ε / 4 := by
              field_simp [ne_of_gt (by positivity : 0 < C_α + 1)]
            have h3 : C_α * (ε / (4 * (C_α + 1))) ≤ (C_α + 1) * (ε / (4 * (C_α + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          linarith [abs_add_le ((M.α x (An (φ k) (s - h (φ k))) - M.α x (A s)) * Ωn (φ k) x s)
            (M.α x (A s) * (Ωn (φ k) x s - Ω x s))]
      have hdiff : Gk k s - G s =
          ((-M.ω (Yn (φ k) (s - h (φ k))) * An (φ k) s) - (-M.ω (Y s) * A s)) +
          ((∫ x in (0 : ℝ)..1, M.α x (An (φ k) (s - h (φ k))) * Ωn (φ k) x s) -
            (∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s)) := by dsimp only [Gk, G]; ring
      rw [hdiff]
      linarith [abs_add_le ((-M.ω (Yn (φ k) (s - h (φ k))) * An (φ k) s) - (-M.ω (Y s) * A s))
        ((∫ x in (0 : ℝ)..1, M.α x (An (φ k) (s - h (φ k))) * Ωn (φ k) x s) -
          (∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s))]
    have hlim_rhs : Tendsto (fun k => A₀ + ∫ s in (0 : ℝ)..t, Gk k s) atTop
        (𝓝 (A₀ + ∫ s in (0 : ℝ)..t, G s)) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hG_unif (ε / (2 * (t + 1))) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      have hΩk_c : ContinuousOn (Function.uncurry (Ωn (φ k))) (Icc 0 1 ×ˢ Ici 0) :=
        charOmega_continuousOn M ((hAn_c (φ k)).comp (continuous_id.sub continuous_const))
          ((hYn_c (φ k)).comp (continuous_id.sub continuous_const))
          (fun s => hAn_nn _ _) (fun s => hYn_nn _ _)
          (by rw [hAn_0 _ (0 - h (φ k)) (by linarith [hh_pos (φ k)]),
                  hYn_0 _ (0 - h (φ k)) (by linarith [hh_pos (φ k)])]; exact hmatch)
      have hGk_c : ContinuousOn (Gk k) (Ici 0) :=
        ((M.ω_continuousOn.comp
          ((hYn_c (φ k)).comp (continuous_id.sub continuous_const)).continuousOn
          fun s _ => hYn_nn _ _).neg.mul (hAn_c (φ k)).continuousOn).add
          (continuousOn_integral_01 ((M.α_continuousOn.comp
            ((continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))).prodMk
              (((hAn_c (φ k)).comp (continuous_id.sub continuous_const)).comp
                continuous_snd).continuousOn)
            fun p hp => ⟨hp.1, hAn_nn _ _⟩).mul hΩk_c))
      rw [Real.dist_eq, ← integral_sub
        ((hGk_c.mono fun s (hs : s ∈ Icc 0 t) => hs.1).intervalIntegrable_of_Icc ht)
        ((hG_c.mono fun s (hs : s ∈ Icc 0 t) => hs.1).intervalIntegrable_of_Icc ht)]
      have hle := abs_integral_le_const_mul ht fun s hs => hN k hk s hs
      have h1 : (ε / (2 * (t + 1))) * (t - 0) ≤ (ε / (2 * (t + 1))) * (t + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (ε / (2 * (t + 1))) * (t + 1) = ε / 2 := by
        field_simp [ne_of_gt (by positivity : 0 < t + 1)]
      linarith
    have hlim_lhs : Tendsto (fun k => A₀ + ∫ s in (0 : ℝ)..t, Gk k s) atTop (𝓝 (A t)) := by
      have heq : (fun k => A₀ + ∫ s in (0 : ℝ)..t, Gk k s) = fun k => An (φ k) t :=
        funext fun k => (hAn_eq (φ k) t ht).symm
      rw [heq]; exact hA_lim t
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  -- Assemble M.IsSolution A Ω!
  refine ⟨A, Ω, ?_, ?_, ?_⟩
  · refine ⟨fun t _ => hA_nn t,
      fun t _ x _ => charOmega_nonneg M (le_of_lt hc₀_pos) hA_nn hY_nn x t,
      hA_c.continuousOn, hΩ_c, ?_, ?_, ?_⟩
    · intro t ht
      let G : ℝ → ℝ := fun s =>
        -M.ω (∫ x in (0 : ℝ)..1, Ω x s) * A s + ∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s
      have hG_eq : ∀ s ≥ 0, G s = -M.ω (Y s) * A s + ∫ x in (0 : ℝ)..1, M.α x (A s) * Ω x s :=
        fun s hs => by dsimp only [G]; rw [hY_int s hs]
      have hG_c : ContinuousOn G (Icc 0 (t + 1)) :=
        (((M.ω_continuousOn.comp hY_c.continuousOn
          fun s _ => hY_nn s).neg.mul hA_c.continuousOn).add
          (continuousOn_integral_01 ((M.α_continuousOn.comp
            ((continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))).prodMk
              (hA_c.comp continuous_snd).continuousOn)
            fun p hp => ⟨hp.1, hA_nn _⟩).mul hΩ_c))).mono (fun s (hs : s ∈ Icc 0 (t + 1)) => hs.1)
          |>.congr fun s hs => hG_eq s hs.1
      have hd := (hasDerivAt_primitive_Icc (by linarith) hG_c ⟨ht, by linarith⟩).const_add A₀
      exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds ht (by linarith : t < t + 1)) fun s hs => by
          symm
          rw [hA_int s (le_of_lt hs.1)]
          congr 1
          exact intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le (le_of_lt hs.1)] at hu; exact hG_eq u hu.1)
    · intro t ht x hx
      exact charOmega_transport M hA_c hA_nn ht hx
    · intro t ht
      dsimp only [Ω]
      rw [charOmega_zero_left M c₀ A Y (le_of_lt ht), hY_int t (le_of_lt ht)]
  · rw [hA_0 0 le_rfl]; exact hA₀
  · rw [hA_0 0 le_rfl, ← hY_int 0 le_rfl, hY_0 0 le_rfl]; exact hinit_lt

/-- **Instability above the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5).
In the leukaemic stem cell model
(`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` continuous,
positive, strictly decreasing in `A` and tending to `0`, and activation rate `ω(y)` continuous,
positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), if
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx > 1`, then the zero steady state is
unstable: it is not Lyapunov stable among nonnegative solutions for the total population
`A(t) + ∫₀¹ Ω(x, t) dx`. The source's proof of Proposition 5.5 uses a bound on `∂α/∂A`, which
`Model` does not assume: it does not require `α` to be differentiable in `A`.

Source: Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5. -/
public theorem not_zeroStable_of_one_lt_reproductionNumber (M : Model)
    (h : 1 < M.reproductionNumber) : ¬ M.ZeroStable := by
  intro hstab
  obtain ⟨ε, hε_pos, hesc⟩ := exists_escape_threshold_of_one_lt_reproductionNumber M h
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε_pos
  obtain ⟨A, Ω, hsol, hA0, hinit⟩ := exists_solution_small_init M hδ_pos
  obtain ⟨t, ht, hge⟩ := hesc A Ω hsol hA0
  exact not_lt_of_ge hge (hδ A Ω hsol hinit t ht)

end WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted
