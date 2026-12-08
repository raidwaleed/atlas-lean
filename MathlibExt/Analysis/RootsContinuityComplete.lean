/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Filter

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Connected.PathConnected

@[expose] public section

namespace MathlibExt.Analysis.RootsContinuityWanted

open Polynomial Filter MeasureTheory Metric Set Topology
open scoped Real

section Helpers

private lemma eval_derivative_div_eval_eq_sum_inv (p : Polynomial ℂ) (hp : p ≠ 0)
    (w : ℂ) (hw : p.eval w ≠ 0) :
    p.derivative.eval w / p.eval w = (p.roots.map fun r => (w - r)⁻¹).sum := by
  have hcard : p.roots.card = p.natDegree :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p))
  have hfac : C p.leadingCoeff * (p.roots.map fun r => X - C r).prod = p :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hprod_aux : ∀ (s : Multiset ℂ), (∀ r ∈ s, w - r ≠ 0) →
      (s.map fun r => X - C r).prod.derivative.eval w / (s.map fun r => X - C r).prod.eval w =
        (s.map fun r => (w - r)⁻¹).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp
    | cons a s ih =>
      intro hne
      have ha : w - a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      have hs : ∀ r ∈ s, w - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      set P := (s.map fun r => X - C r).prod
      have hP_ne : P.eval w ≠ 0 := by
        rw [Polynomial.eval_multiset_prod]
        intro h0
        rw [Multiset.prod_eq_zero_iff] at h0
        rcases Multiset.mem_map.mp h0 with ⟨q, hq, hq0⟩
        rcases Multiset.mem_map.mp hq with ⟨r, hr, rfl⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hq0
        exact hs r hr hq0
      have hmul : ((a ::ₘ s).map fun r => X - C r).prod = (X - C a) * P := by
        simp [P]
      rw [hmul, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Multiset.map_cons, Multiset.sum_cons, ← ih hs]
      field_simp [ha, hP_ne]
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hne : ∀ r ∈ p.roots, w - r ≠ 0 := by
    intro r hr h0
    have hr_eq : w = r := sub_eq_zero.mp h0
    rw [hr_eq] at hw
    exact hw (Polynomial.isRoot_of_mem_roots hr)
  conv_lhs => rw [← hfac]
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, mul_div_mul_left _ _ hlead_ne]
  exact hprod_aux p.roots hne

private lemma circleIntegral_sub_inv_of_gt {z₀ r : ℂ} {ε : ℝ} (hε : 0 < ε) (hgt : ε < ‖r - z₀‖) :
    (∮ w in C(z₀, ε), (w - r)⁻¹) = 0 := by
  have hdiff : DiffContOnCl ℂ (fun w : ℂ => (w - r)⁻¹) (ball z₀ ε) := by
    have hne : ∀ w ∈ closedBall z₀ ε, w - r ≠ 0 := by
      intro w hw h0
      have hwr : w = r := sub_eq_zero.mp h0
      rw [hwr, mem_closedBall, dist_eq_norm] at hw
      linarith
    have hda : ∀ w ∈ closedBall z₀ ε, DifferentiableAt ℂ (fun z : ℂ => (z - r)⁻¹) w := fun w hw =>
      (differentiableAt_id.sub_const r).inv (hne w hw)
    refine ⟨fun w hw => (hda w (ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
    rw [closure_ball z₀ hε.ne']
    exact fun w hw => (hda w hw).continuousAt.continuousWithinAt
  exact hdiff.circleIntegral_eq_zero hε.le

private lemma circleIntegral_logDeriv_eq_card (p : Polynomial ℂ) (hp : p ≠ 0)
    (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) (hno : ∀ w ∈ sphere z₀ ε, p.eval w ≠ 0) :
    (∮ w in C(z₀, ε), p.derivative.eval w / p.eval w) =
      (2 * Real.pi * Complex.I) * ((p.roots.filter fun r => ‖r - z₀‖ < ε).card : ℂ) := by
  have hcongr : EqOn (fun w => p.derivative.eval w / p.eval w)
      (fun w => (p.roots.map fun r => (w - r)⁻¹).sum) (sphere z₀ ε) := by
    intro w hw
    exact eval_derivative_div_eval_eq_sum_inv p hp w (hno w hw)
  have hEq : (∮ w in C(z₀, ε), p.derivative.eval w / p.eval w) =
      ∮ w in C(z₀, ε), (p.roots.map fun r => (w - r)⁻¹).sum := by
    refine circleIntegral.integral_congr hε.le fun w hw => hcongr hw
  rw [hEq]
  have hr_ne : ∀ r ∈ p.roots, ‖r - z₀‖ ≠ ε := by
    intro r hr heq
    have hmem : r ∈ sphere z₀ ε := by rwa [mem_sphere, dist_eq_norm]
    exact hno r hmem (Polynomial.isRoot_of_mem_roots hr)
  have hsum : ∀ (s : Multiset ℂ), (∀ r ∈ s, ‖r - z₀‖ ≠ ε) →
      (∮ w in C(z₀, ε), (s.map fun r => (w - r)⁻¹).sum) =
        (2 * Real.pi * Complex.I) * ((s.filter fun r => ‖r - z₀‖ < ε).card : ℂ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp [circleIntegral]
    | cons a s ih =>
      intro hne
      have ha_ne : ‖a - z₀‖ ≠ ε := hne a (Multiset.mem_cons_self a s)
      have hs_ne : ∀ r ∈ s, ‖r - z₀‖ ≠ ε := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      have hint_a : CircleIntegrable (fun w : ℂ => (w - a)⁻¹) z₀ ε := by
        refine ContinuousOn.circleIntegrable hε.le ?_
        intro w hw
        have hwa : w - a ≠ 0 := by
          intro h0
          have hwa' : w = a := sub_eq_zero.mp h0
          rw [hwa', mem_sphere, dist_eq_norm] at hw
          exact ha_ne hw
        exact (continuousAt_id.sub continuousAt_const).inv₀ hwa |>.continuousWithinAt
      have hint_s : CircleIntegrable (fun w : ℂ => (s.map fun r => (w - r)⁻¹).sum) z₀ ε := by
        refine ContinuousOn.circleIntegrable hε.le ?_
        have hcont : ∀ (t : Multiset ℂ), (∀ r ∈ t, ‖r - z₀‖ ≠ ε) →
            ContinuousOn (fun w : ℂ => (t.map fun r => (w - r)⁻¹).sum) (sphere z₀ ε) := by
          intro t
          induction t using Multiset.induction_on with
          | empty => intro _; simpa using continuousOn_const
          | cons b t iht =>
            intro hbt
            have hb_ne : ‖b - z₀‖ ≠ ε := hbt b (Multiset.mem_cons_self b t)
            have ht_ne : ∀ r ∈ t, ‖r - z₀‖ ≠ ε := fun r hr => hbt r (Multiset.mem_cons_of_mem hr)
            have hcb : ContinuousOn (fun w : ℂ => (w - b)⁻¹) (sphere z₀ ε) := by
              intro w hw
              have hwb : w - b ≠ 0 := by
                intro h0
                have hwb' : w = b := sub_eq_zero.mp h0
                rw [hwb', mem_sphere, dist_eq_norm] at hw
                exact hb_ne hw
              exact (continuousAt_id.sub continuousAt_const).inv₀ hwb |>.continuousWithinAt
            exact (hcb.add (iht ht_ne)).congr fun w _ => by
              simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
        exact hcont s hs_ne
      have hadd : (∮ w in C(z₀, ε), ((a ::ₘ s).map fun r => (w - r)⁻¹).sum) =
          (∮ w in C(z₀, ε), (w - a)⁻¹) +
            (∮ w in C(z₀, ε), (s.map fun r => (w - r)⁻¹).sum) := by
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact circleIntegral.integral_add hint_a hint_s
      rw [hadd, ih hs_ne]
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have hmem : a ∈ ball z₀ ε := by rwa [mem_ball, dist_eq_norm]
        rw [circleIntegral.integral_sub_inv_of_mem_ball hmem,
          Multiset.filter_cons_of_pos (p := fun r => ‖r - z₀‖ < ε) s hlt,
          Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        ring
      · rw [circleIntegral_sub_inv_of_gt hε hgt, zero_add,
          Multiset.filter_cons_of_neg (p := fun r => ‖r - z₀‖ < ε) s (not_lt.mpr hgt.le)]
  exact hsum p.roots hr_ne

private lemma continuousOn_homotopy_circleIntegral (f g : Polynomial ℂ) (z₀ : ℂ) {ε : ℝ}
    (hε : 0 < ε)
    (hno : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ sphere z₀ ε,
      ((C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w) ≠ 0) :
    ContinuousOn (fun t : ℝ =>
      ∮ w in C(z₀, ε),
        (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).derivative.eval w /
          (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w)
      (Icc 0 1) := by
  let P : ℝ → ℂ → ℂ := fun t w =>
    ((1 - t : ℝ) : ℂ) * f.eval w + (t : ℂ) * g.eval w
  let P' : ℝ → ℂ → ℂ := fun t w =>
    ((1 - t : ℝ) : ℂ) * f.derivative.eval w + (t : ℂ) * g.derivative.eval w
  have hP_eq : ∀ t w, (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w = P t w := by
    intro t w; simp [P]
  have hP'_eq : ∀ t w,
      (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).derivative.eval w = P' t w := by
    intro t w
    simp [P', Polynomial.derivative_add]
  let F : ℝ → ℝ → ℂ := fun t θ =>
    deriv (circleMap z₀ ε) θ • (P' t (circleMap z₀ ε θ) / P t (circleMap z₀ ε θ))
  have hint_eq : ∀ t : ℝ,
      (∮ w in C(z₀, ε),
        (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).derivative.eval w /
          (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, F t θ := by
    intro t
    simp only [circleIntegral, hP_eq, hP'_eq, F]
  simp_rw [hint_eq]
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hcm : Continuous (fun p : ℝ × ℝ => circleMap z₀ ε p.2) :=
      (continuous_circleMap z₀ ε).comp continuous_snd
    have hdcm : Continuous (fun p : ℝ × ℝ => deriv (circleMap z₀ ε) p.2) := by
      have : (fun θ : ℝ => deriv (circleMap z₀ ε) θ) =
          fun θ => circleMap 0 ε θ * Complex.I := by
        funext θ; exact deriv_circleMap z₀ ε θ
      rw [show (fun p : ℝ × ℝ => deriv (circleMap z₀ ε) p.2) =
        fun p => circleMap 0 ε p.2 * Complex.I from by funext p; exact congrFun this p.2]
      exact ((continuous_circleMap 0 ε).comp continuous_snd).mul continuous_const
    have h1t : Continuous (fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
    have ht : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have hP_cont : Continuous (fun p : ℝ × ℝ => P p.1 (circleMap z₀ ε p.2)) :=
      (h1t.mul (f.continuous.comp hcm)).add (ht.mul (g.continuous.comp hcm))
    have hP'_cont : Continuous (fun p : ℝ × ℝ => P' p.1 (circleMap z₀ ε p.2)) :=
      (h1t.mul (f.derivative.continuous.comp hcm)).add
        (ht.mul (g.derivative.continuous.comp hcm))
    refine hdcm.continuousOn.smul (hP'_cont.continuousOn.div hP_cont.continuousOn ?_)
    intro p hp
    rw [← hP_eq]
    exact hno p.1 hp.1 (circleMap z₀ ε p.2) (circleMap_mem_sphere z₀ hε.le p.2)
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn hjoint with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩
    exact le_trans (norm_nonneg _) (hM _ h0)
  have hdom : ContinuousOn (fun t : ℝ => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F t θ) (Icc 0 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ : ℝ => M) ?_ ?_ ?_ ?_
    · intro t ht
      have hct : ContinuousOn (F t) (Icc (0 : ℝ) (2 * Real.pi)) :=
        hjoint.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨ht, hθ⟩)
      exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hM (t, θ) ⟨ht, Ioc_subset_Icc_self hθ⟩
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hjoint.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, Ioc_subset_Icc_self hθ⟩)
  have hrew : ∀ t : ℝ,
      (∫ θ in (0 : ℝ)..2 * Real.pi, F t θ) = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F t θ :=
    fun t => intervalIntegral.integral_of_le (by positivity)
  simpa only [hrew] using hdom

private lemma nat_cast_constant_of_continuousOn_Icc {c : ℝ → ℕ}
    (hcont : ContinuousOn (fun t : ℝ => (c t : ℂ)) (Icc (0 : ℝ) 1)) :
    c 1 = c 0 := by
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, (c t : ℂ) = (c 0 : ℂ) := by
    let U : Set ℝ := {t | (c t : ℂ) = (c 0 : ℂ)}
    have h0U : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ U := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    have hclopen : ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ s ∈ 𝓝[Icc (0 : ℝ) 1] t, ∀ u ∈ s, c u = c t := by
      intro t ht
      have hct : ContinuousWithinAt (fun u : ℝ => (c u : ℂ)) (Icc (0 : ℝ) 1) t := hcont t ht
      rw [Metric.continuousWithinAt_iff] at hct
      rcases hct 1 zero_lt_one with ⟨δ, hδ, hball⟩
      refine ⟨Icc (0 : ℝ) 1 ∩ ball t δ, inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)), fun u ⟨huI, huB⟩ => ?_⟩
      have hlt : dist (c u : ℂ) (c t : ℂ) < 1 := hball huI huB
      by_contra hne
      rw [Complex.dist_eq] at hlt
      have hge : (1 : ℝ) ≤ ‖(c u : ℂ) - (c t : ℂ)‖ := by
        have hsub : ((c u : ℂ) - (c t : ℂ)) = (((c u : ℤ) - (c t : ℤ) : ℤ) : ℂ) := by
          push_cast; ring
        rw [hsub, Complex.norm_intCast]
        have hne' : (c u : ℤ) - (c t : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        have h1 : (1 : ℤ) ≤ |(c u : ℤ) - (c t : ℤ)| := Int.one_le_abs hne'
        exact_mod_cast h1
      linarith
    have hopenU : IsOpen (((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' U) := by
      rw [isOpen_iff_mem_nhds]
      intro ⟨t, ht⟩ htU
      rcases hclopen t ht with ⟨s, hs, hcs⟩
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
      rcases hs with ⟨V, hV, hVs⟩
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hV) ?_
      intro ⟨u, hu⟩ huV
      have hu_eq : c u = c t := hcs u (hVs ⟨huV, hu⟩)
      change (c u : ℂ) = (c 0 : ℂ)
      rw [hu_eq]
      exact htU
    have hclosedU : IsClosed (((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' U) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro ⟨t, ht⟩ htU
      rcases hclopen t ht with ⟨s, hs, hcs⟩
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
      rcases hs with ⟨V, hV, hVs⟩
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hV) ?_
      intro ⟨u, hu⟩ huV
      have hu_eq : c u = c t := hcs u (hVs ⟨huV, hu⟩)
      change (c u : ℂ) ≠ (c 0 : ℂ)
      rw [hu_eq]
      exact htU
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))
    have hne : (((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' U).Nonempty := ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩
    have huniv : ((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' U = univ :=
      isClopen_iff.mp ⟨hclosedU, hopenU⟩ |>.resolve_left hne.ne_empty
    intro t ht
    have : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ ((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' U := by rw [huniv]; trivial
    exact this
  exact Nat.cast_injective (hconst 1 ⟨zero_le_one, le_rfl⟩)

end Helpers

open Classical in
/-- Roots of a complex polynomial of degree `n ≥ 1` depend continuously on its coefficients:
for every positive radius `ε` at most half the distance between any two distinct roots, there
is a positive coefficient tolerance `δ` such that every degree-`n` polynomial whose coefficients
of indices `0, …, n` differ by less than `δ` has exactly the original root's multiplicity in
each open disc of radius `ε` about a root of the original polynomial.

The roots are quantified directly through `f.roots`, and their multiplicities are given by
`Polynomial.rootMultiplicity`. The pairwise separation condition is vacuous when there is only
one distinct root. Filtering the multiset `g.roots` preserves multiplicities.

Source: M. B. Nathanson and D. A. Ross, *Continuity of the roots of a polynomial*,
Comm. Algebra 52 (2024), no. 6, 2509–2518, Section 1 and Theorems 3 and 6 as numbered in
arXiv:2206.13013v3, https://doi.org/10.1080/00927872.2023.2301540. -/
public theorem exists_pos_delta_roots_disc_card
    (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → ε ≤ ‖z - w‖ / 2) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : Polynomial ℂ, g.natDegree = n →
        (∀ i : ℕ, i ≤ n → ‖g.coeff i - f.coeff i‖ < δ) →
        ∀ z ∈ f.roots,
          (g.roots.filter fun w => ‖w - z‖ < ε).card = Polynomial.rootMultiplicity z f := by
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hf; omega
  have hlead_pos : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  have hf_card : f.roots.card = n := by
    rw [← hf]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f)
  let R : ℝ := 1 + (∑ z ∈ f.roots.toFinset, ‖z‖) + ε
  have hR_ge : 1 ≤ R := by
    have hsum_nn : 0 ≤ ∑ z ∈ f.roots.toFinset, ‖z‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  let δ : ℝ := ‖f.leadingCoeff‖ * ε ^ n / (2 * ((n + 1 : ℕ) : ℝ) * R ^ n)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun g hg hcoeff z₀ hz₀ => ?_⟩
  have hf_lb : ∀ w ∈ sphere z₀ ε, ‖f.leadingCoeff‖ * ε ^ n ≤ ‖f.eval w‖ := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hfac : C f.leadingCoeff * (f.roots.map fun r => X - C r).prod = f :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f))
    conv_rhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, norm_mul]
    have hterm : ∀ r ∈ f.roots, ε ≤ ‖w - r‖ := by
      intro r hr
      by_cases hrz : r = z₀
      · rw [hrz, hw]
      · have hs := hsep z₀ hz₀ r hr (Ne.symm hrz)
        have htri : ‖z₀ - r‖ ≤ ‖w - z₀‖ + ‖w - r‖ := by
          calc
            ‖z₀ - r‖ = ‖(z₀ - w) + (w - r)‖ := by ring_nf
            _ ≤ ‖z₀ - w‖ + ‖w - r‖ := norm_add_le _ _
            _ = ‖w - z₀‖ + ‖w - r‖ := by rw [norm_sub_rev]
        linarith
    have hprod_aux : ∀ (s : Multiset ℂ), (∀ r ∈ s, ε ≤ ‖w - r‖) →
        ε ^ s.card ≤ ‖((s.map fun r => X - C r).map (eval w)).prod‖ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
          norm_mul, eval_sub, eval_X, eval_C]
        exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
          (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
          (by positivity) (norm_nonneg _)
    have hprod_ge := hprod_aux f.roots hterm
    rw [hf_card] at hprod_ge
    exact mul_le_mul_of_nonneg_left hprod_ge hlead_pos.le
  have hdiff_ub : ∀ w ∈ sphere z₀ ε, ‖g.eval w - f.eval w‖ < ‖f.leadingCoeff‖ * ε ^ n / 2 := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hw_le : ‖w‖ ≤ R := by
      have hz₀_le : ‖z₀‖ ≤ ∑ z ∈ f.roots.toFinset, ‖z‖ :=
        Finset.single_le_sum (f := fun z => ‖z‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.mpr hz₀)
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
        calc
          ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      dsimp only [R]; linarith
    have hev : g.eval w - f.eval w =
        ∑ i ∈ Finset.range (n + 1), (g.coeff i - f.coeff i) * w ^ i := by
      have hg_ev : g.eval w = ∑ i ∈ Finset.range (n + 1), g.coeff i * w ^ i :=
        Polynomial.eval_eq_sum_range' (by omega : g.natDegree < n + 1) w
      have hf_ev : f.eval w = ∑ i ∈ Finset.range (n + 1), f.coeff i * w ^ i :=
        Polynomial.eval_eq_sum_range' (by omega : f.natDegree < n + 1) w
      rw [hg_ev, hf_ev, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hev]
    have hsum_lt : ‖∑ i ∈ Finset.range (n + 1), (g.coeff i - f.coeff i) * w ^ i‖ <
        ∑ _i ∈ Finset.range (n + 1), δ * R ^ n := by
      refine lt_of_le_of_lt (norm_sum_le _ _) ?_
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) ?_
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow]
      have hpow_le : ‖w‖ ^ i ≤ R ^ n :=
        le_trans (pow_le_pow_left₀ (norm_nonneg w) hw_le i) (pow_le_pow_right₀ hR_ge hi_le)
      calc
        ‖g.coeff i - f.coeff i‖ * ‖w‖ ^ i ≤ ‖g.coeff i - f.coeff i‖ * R ^ n :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ < δ * R ^ n := mul_lt_mul_of_pos_right (hcoeff i hi_le) (by positivity)
    calc
      ‖∑ i ∈ Finset.range (n + 1), (g.coeff i - f.coeff i) * w ^ i‖
          < ∑ _i ∈ Finset.range (n + 1), δ * R ^ n := hsum_lt
      _ = ((n + 1 : ℕ) : ℝ) * (δ * R ^ n) := by simp
      _ = ‖f.leadingCoeff‖ * ε ^ n / 2 := by
        dsimp only [δ]
        have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h2 : R ^ n ≠ 0 := pow_ne_zero n hR_pos.ne'
        field_simp [h1, h2]
  have hno : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ sphere z₀ ε,
      (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w ≠ 0 := by
    intro t ht w hw h0
    have hev : (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w =
        f.eval w + (t : ℂ) * (g.eval w - f.eval w) := by
      simp only [eval_add, eval_mul, eval_C, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hev] at h0
    have hfeq : f.eval w = -((t : ℂ) * (g.eval w - f.eval w)) := eq_neg_of_add_eq_zero_left h0
    have hnorm_eq : ‖f.eval w‖ = ‖(t : ℂ) * (g.eval w - f.eval w)‖ :=
      (congrArg norm hfeq).trans (norm_neg _)
    have h1 := hf_lb w hw
    have h2 := hdiff_ub w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hnorm_eq
    have h3 : t * ‖g.eval w - f.eval w‖ ≤ ‖g.eval w - f.eval w‖ :=
      mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hpos : 0 < ‖f.leadingCoeff‖ * ε ^ n := by positivity
    linarith
  let c : ℝ → ℕ := fun t =>
    ((C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).roots.filter fun w => ‖w - z₀‖ < ε).card
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hc_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      (c t : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C(z₀, ε),
          (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).derivative.eval w /
            (C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g).eval w) := by
    intro t ht
    have hht_ne : C ((1 - t : ℝ) : ℂ) * f + C (t : ℂ) * g ≠ 0 := by
      intro hzero
      have hmem : z₀ + (ε : ℂ) ∈ sphere z₀ ε := by
        simp [Real.norm_of_nonneg hε.le]
      have hne := hno t ht (z₀ + ε) hmem
      rw [hzero, eval_zero] at hne
      exact hne rfl
    rw [circleIntegral_logDeriv_eq_card _ hht_ne z₀ hε (hno t ht)]
    dsimp only [c]
    field_simp [h2pi_ne]
  have hc_cont : ContinuousOn (fun t : ℝ => (c t : ℂ)) (Icc 0 1) := by
    refine (continuousOn_const.mul
      (continuousOn_homotopy_circleIntegral f g z₀ hε hno)).congr fun t ht => hc_eq t ht
  have hc10 : c 1 = c 0 := nat_cast_constant_of_continuousOn_Icc hc_cont
  have hc1 : c 1 = (g.roots.filter fun w => ‖w - z₀‖ < ε).card := by
    simp [c]
  have hc0 : c 0 = Polynomial.rootMultiplicity z₀ f := by
    have hfilt : (f.roots.filter fun w => ‖w - z₀‖ < ε) = f.roots.filter (· = z₀) := by
      refine Multiset.filter_congr fun w hw => ?_
      constructor
      · intro hlt
        by_contra hne
        have hs := hsep w hw z₀ hz₀ hne
        linarith
      · intro heq
        rw [heq, sub_self, norm_zero]
        exact hε
    have hcount : (f.roots.filter (· = z₀)).card = f.roots.count z₀ := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
      exact Multiset.filter_congr fun w _ => eq_comm
    simp only [c, sub_zero, Complex.ofReal_one, map_one, one_mul, Complex.ofReal_zero,
      map_zero, zero_mul, add_zero]
    rw [hfilt, hcount, Polynomial.count_roots]
  rw [← hc1, hc10, hc0]

end MathlibExt.Analysis.RootsContinuityWanted
