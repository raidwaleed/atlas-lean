/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.MultiphaseGliomaAcidityExistsIsWeakSolution
public import DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tests for global weak solutions of the multiphase glioma–acidity model

The existence theorem is applied on the open unit ball of `ℝⁿ`, whose boundary is a Lipschitz graph
near each of its points:

* on the disc, with `K_mn > K_cm`, logistic growth of glioma cells, decay of normal tissue, acid
  production by glioma cells, a discontinuous initial datum, and the time-dependent total flux
  `t (∂₁η, -∂₀η)` of an arbitrary stream function `η ∈ C_c^∞(Ω)`;
* in every positive dimension, with `K_mn = K_cm`, linear decay and zero total flux.

A corollary tests the solution with a constant: without glioma reactions the total glioma mass is
conserved, so a solution with nonzero initial glioma mass does not vanish.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidityExistsIsWeakSolution

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn IsTestFunctionOn)
open Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity
open DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidity
open WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted

/-- The function `s ↦ √(1 - min(s, 1/2)²)` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_sqrt_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |√(1 - min s (1 / 2) ^ 2) - √(1 - min t (1 / 2) ^ 2)| ≤ |s - t| := by
  have hm : |min s (1 / 2) - min t (1 / 2)| ≤ |s - t| := by
    simpa using abs_min_sub_min_le_max s (1 / 2) t (1 / 2)
  set a := min s (1 / 2) with ha
  set b := min t (1 / 2) with hb
  have ha0 : 0 ≤ a := le_min hs (by norm_num)
  have hb0 : 0 ≤ b := le_min ht (by norm_num)
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  have hb1 : b ≤ 1 / 2 := min_le_right _ _
  have h1 : 1 / 2 ≤ √(1 - a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : 1 / 2 ≤ √(1 - b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have h4 : √(1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  refine le_trans ?_ hm
  have h5 : |√(1 - a ^ 2) - √(1 - b ^ 2)| * (√(1 - a ^ 2) + √(1 - b ^ 2)) =
      |a - b| * (a + b) := by
    have e : (√(1 - a ^ 2) - √(1 - b ^ 2)) * (√(1 - a ^ 2) + √(1 - b ^ 2)) =
        -((a - b) * (a + b)) := by linear_combination h3 - h4
    have e' := congrArg abs e
    rwa [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(1 - a ^ 2) + √(1 - b ^ 2)),
      abs_of_nonneg (by linarith : 0 ≤ a + b)] at e'
  nlinarith [abs_nonneg (√(1 - a ^ 2) - √(1 - b ^ 2)), abs_nonneg (a - b)]

/-- The open unit ball of `ℝⁿ` is open, connected and bounded, and near each boundary point `x` it
lies below a Lipschitz graph in the direction `x`. -/
theorem ball_lipschitzDomain (N : ℕ) :
    IsOpen (Metric.ball (0 : E N) 1) ∧ IsConnected (Metric.ball (0 : E N) 1) ∧
      Bornology.IsBounded (Metric.ball (0 : E N) 1) ∧
      ∀ x ∈ frontier (Metric.ball (0 : E N) 1), ∃ r > 0, ∃ e : E N, ‖e‖ = 1 ∧
        ∃ (L : NNReal) (γ : E N → ℝ), LipschitzWith L γ ∧
          Metric.ball (0 : E N) 1 ∩ Metric.ball x r =
            {y ∈ Metric.ball x r | inner ℝ y e < γ (y - inner ℝ y e • e)} := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : E N) 1).isConnected
    (Metric.nonempty_ball.2 one_pos), Metric.isBounded_ball, ?_⟩
  intro x hx
  rw [frontier_ball (0 : E N) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  refine ⟨1 / 2, by norm_num, x, hx, 1, fun z => √(1 - min ‖z‖ (1 / 2) ^ 2), ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (abs_sqrt_sub_le (norm_nonneg y) (norm_nonneg z)).trans (abs_norm_sub_norm_le y z)
  · ext y
    rw [mem_inter_iff, mem_sep_iff, and_comm]
    refine and_congr_right fun hy => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    set s : ℝ := inner ℝ y x with hs
    have hd : inner ℝ (y - x) x = s - 1 := by rw [inner_sub_left, hxx]
    have hds : |s - 1| ≤ ‖y - x‖ := by
      have h := abs_real_inner_le_norm (y - x) x
      rwa [hd, hx, mul_one] at h
    have hs0 : 0 < s := by linarith [(abs_le.1 hds).1]
    have hz : ‖y - s • x‖ ^ 2 = ‖y‖ ^ 2 - s ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hx, ← hs, Real.norm_eq_abs, mul_one,
        sq_abs]
      ring
    have hz' : ‖y - s • x‖ ^ 2 = ‖y - x‖ ^ 2 - (s - 1) ^ 2 := by
      rw [hz, norm_sub_sq_real, hx, ← hs]
      ring
    have hz1 : ‖y - s • x‖ ≤ 1 / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      nlinarith [sq_nonneg (s - 1), norm_nonneg (y - x)]
    change ‖y‖ < 1 ↔ s < √(1 - min ‖y - s • x‖ (1 / 2) ^ 2)
    rw [min_eq_left hz1, Real.lt_sqrt hs0.le, hz]
    constructor
    · intro h
      nlinarith [norm_nonneg y]
    · intro h
      nlinarith [norm_nonneg y]

/-- **Flux of a stream function.** For `η ∈ C_c^∞(Ω)` on `Ω ⊆ ℝ²`, the total flux
`t (∂₁η, -∂₀η)` is admissible. -/
theorem totalFluxAdmissible_stream {Ω : Set (E 2)} {η : E 2 → ℝ} (hη : IsTestFunctionOn Ω η) :
    TotalFluxAdmissible Ω
      (fun t i x => t * (![partialDeriv 1 η, fun x => -partialDeriv 0 η x] i x)) := by
  have hc : ∀ i, Continuous (partialDeriv i η) := fun i =>
    (hη.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : ∀ i, HasCompactSupport (partialDeriv i η) := fun i => hη.2.1.fderiv_apply ℝ _
  have ht : ∀ i, IsTestFunctionOn Ω (partialDeriv i η) := fun i =>
    ⟨(hη.1.fderiv_right (by simp)).clm_apply contDiff_const, hcs i,
      (tsupport_fderiv_apply_subset ℝ _).trans hη.2.2⟩
  have hm : ∀ i, MemLp (partialDeriv i η) 2 (volume.restrict Ω) := fun i =>
    ((hc i).memLp_of_hasCompactSupport (hcs i)).restrict Ω
  have hv : ∀ i : Fin 2, MemLp (![partialDeriv 1 η, fun x => -partialDeriv 0 η x] i) 2
      (volume.restrict Ω) := by
    intro i
    fin_cases i
    · exact hm 1
    · exact (hm 0).neg
  have hsymm : ∀ x, partialDeriv 0 (partialDeriv 1 η) x = partialDeriv 1 (partialDeriv 0 η) x := by
    intro x
    have hd : DifferentiableAt ℝ (fderiv ℝ η) x :=
      ((hη.1.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
    have he : ∀ i j, partialDeriv i (partialDeriv j η) x =
        fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i j
      unfold partialDeriv
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [he, he]
    exact (hη.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  refine ⟨fun T hT i => ?_, ae_of_all _ fun t => ⟨fun i => (hv i).const_mul t, ?_⟩⟩
  · have h1 : MemLp (fun t : ℝ => t) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
        isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
      refine MemLp.of_bound (by fun_prop) T ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.le
    have h2 := h1.integrable_sq.mul_prod (hv i).integrable_sq
    refine (memLp_two_iff_integrable_sq
      (h1.aestronglyMeasurable.comp_fst.mul (hv i).aestronglyMeasurable.comp_snd)).2 ?_
    refine h2.congr (ae_of_all _ fun z => ?_)
    exact (mul_pow _ _ 2).symm
  · intro φ Dφ hφ hD
    have h0 := (hD 0).2 _ (ht 1)
    have h1 := (hD 1).2 _ (ht 0)
    have i0 : Integrable (fun x => Dφ 0 x * partialDeriv 1 η x) (volume.restrict Ω) :=
      (hD 0).1.integrable_mul (hm 1)
    have i1 : Integrable (fun x => Dφ 1 x * partialDeriv 0 η x) (volume.restrict Ω) :=
      (hD 1).1.integrable_mul (hm 0)
    have e : ∀ x, ∑ i : Fin 2, t * (![partialDeriv 1 η, fun x => -partialDeriv 0 η x] i x) *
        Dφ i x = t * (Dφ 0 x * partialDeriv 1 η x - Dφ 1 x * partialDeriv 0 η x) := by
      intro x
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp only [e]
    rw [integral_const_mul, integral_sub i0 i1]
    simp only [hsymm] at h0
    linarith [congrArg (t * ·) (h0.symm.trans h1), mul_sub t (∫ x in Ω, Dφ 0 x * partialDeriv 1 η x)
      (∫ x in Ω, Dφ 1 x * partialDeriv 0 η x), (by linarith [h0, h1] :
        ∫ x in Ω, Dφ 0 x * partialDeriv 1 η x = ∫ x in Ω, Dφ 1 x * partialDeriv 0 η x)]

/-- **Logistic growth and acid production.** `f_c = u_c (1 - u_c - u_m)`, `f_m = -u_m` and
`f_h = u_c - h` are admissible reaction terms. -/
theorem reactionHypotheses_logistic :
    ReactionHypotheses (fun v => v.1 * (1 - v.1 - v.2.1)) (fun v => -v.2.1)
      (fun v => v.1 - v.2.2) where
  lipschitz_c := by
    refine ⟨3, LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_⟩
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨h1, h2, h3, -⟩ := hv
    obtain ⟨k1, k2, k3, -⟩ := hw
    simp only at h1 h2 h3 k1 k2 k3 ⊢
    have d1 : |v1 - w1| ≤ dist (v1, v2, v3) (w1, w2, w3) := by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact le_max_left _ _
    have d2 : |v2 - w2| ≤ dist (v1, v2, v3) (w1, w2, w3) := by
      rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    rw [Real.dist_eq]
    have e : v1 * (1 - v1 - v2) - w1 * (1 - w1 - w2) =
        (v1 - w1) * (1 - v1 - v2) - w1 * ((v1 - w1) + (v2 - w2)) := by ring
    rw [e]
    have b1 := abs_le.1 d1
    have b2 := abs_le.1 d2
    have hd : 0 ≤ dist (v1, v2, v3) (w1, w2, w3) := dist_nonneg
    refine abs_le.2 ⟨?_, ?_⟩ <;> push_cast <;>
      nlinarith [mul_le_mul_of_nonneg_right b1.1 (by linarith : 0 ≤ 1 - v1 - v2),
        mul_le_mul_of_nonneg_right b1.2 (by linarith : 0 ≤ 1 - v1 - v2),
        mul_le_mul_of_nonneg_left b1.1 k1, mul_le_mul_of_nonneg_left b1.2 k1,
        mul_le_mul_of_nonneg_left b2.1 k1, mul_le_mul_of_nonneg_left b2.2 k1,
        mul_nonneg hd h1, mul_nonneg hd h2, mul_nonneg hd k2,
        mul_nonneg hd (by linarith : 0 ≤ 1 - w1)]
  lipschitz_m := reactionHypotheses_decay.lipschitz_m
  lipschitz_h := ⟨1 + 1 * 1, (LipschitzWith.prod_fst.sub
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)).lipschitzOnWith⟩
  fc_nonneg := fun _ _ h => by simp [h]
  fm_nonneg := fun _ _ h => by simp [h]
  add_nonpos := fun v hv h => by
    have h1 := hv.2.1
    have h2 : 1 - v.1 - v.2.1 = 0 := by linarith
    simp [h2, h1]
  fh_nonneg := fun v hv h => by simpa [h] using hv.1

/-- **Discontinuous initial datum.** Glioma cells at volume fraction `1/2` in the half ball
`x₀ > 0`, tissue at `1/4`, acidity `‖x‖`. -/
theorem isInitialDatum_half (N : ℕ) [NeZero N] :
    IsInitialDatum (Metric.ball (0 : E N) 1) ({x | 0 < x 0}.indicator fun _ => 1 / 2)
      (fun _ => 1 / 4) (fun x => ‖x‖) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E N) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hs : MeasurableSet {x : E N | 0 < x 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine ⟨(memLp_top_const _).indicator hs.nullMeasurableSet, memLp_top_const _, ?_,
    ae_of_all _ fun x => ?_⟩
  · refine MemLp.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simpa using (mem_ball_zero_iff.1 hx).le
  · by_cases hx : 0 < x 0
    · refine ⟨?_, ?_, ?_, norm_nonneg x⟩ <;> simp [indicator, hx]
      norm_num
    · refine ⟨?_, ?_, ?_, norm_nonneg x⟩ <;> simp [indicator, hx]
      norm_num

/-- **Disc, unequal drag, stream flux.** `K_cm = K_cn = 1 < K_mn = 2`, logistic growth, acid
production, a discontinuous datum and the total flux of a stream function `η ∈ C_c^∞(Ω)`. -/
example {η : E 2 → ℝ} (hη : IsTestFunctionOn (Metric.ball (0 : E 2) 1) η) :
    ∃ (uc um h : ℝ → E 2 → ℝ) (Duc Dum Dh : ℝ → Fin 2 → E 2 → ℝ),
      IsWeakSolution unequalDrag (Metric.ball (0 : E 2) 1) (fun v => v.1 * (1 - v.1 - v.2.1))
        (fun v => -v.2.1) (fun v => v.1 - v.2.2)
        (fun t i x => t * (![partialDeriv 1 η, fun x => -partialDeriv 0 η x] i x))
        ({x | 0 < x 0}.indicator fun _ => 1 / 2) (fun _ => 1 / 4) (fun x => ‖x‖)
        uc um h Duc Dum Dh :=
  exists_isWeakSolution unequalDrag unequalDrag_ordered unequalDrag_Kcn_eq unequalDrag_positivity
    (ball_lipschitzDomain 2).1 (ball_lipschitzDomain 2).2.1 (ball_lipschitzDomain 2).2.2.1
    (ball_lipschitzDomain 2).2.2.2 reactionHypotheses_logistic (totalFluxAdmissible_stream hη)
    (isInitialDatum_half 2)

/-- **Ball of `ℝⁿ` with `n > 0`, equal drag.** `K_cm = K_cn = K_mn = 1`, linear decay and zero
total flux. -/
example (N : ℕ) [NeZero N] :
    ∃ (uc um h : ℝ → E N → ℝ) (Duc Dum Dh : ℝ → Fin N → E N → ℝ),
      IsWeakSolution equalDrag (Metric.ball (0 : E N) 1) (fun v => -v.1) (fun v => -v.2.1)
        (fun v => -v.2.2) (fun _ _ _ => 0) ({x | 0 < x 0}.indicator fun _ => 1 / 2)
        (fun _ => 1 / 4) (fun x => ‖x‖) uc um h Duc Dum Dh :=
  exists_isWeakSolution equalDrag equalDrag_ordered rfl equalDrag_positivity
    (ball_lipschitzDomain N).1 (ball_lipschitzDomain N).2.1 (ball_lipschitzDomain N).2.2.1
    (ball_lipschitzDomain N).2.2.2 reactionHypotheses_decay (totalFluxAdmissible_zero _)
    (isInitialDatum_half N)

/-- **Conservation of glioma mass.** Without glioma reactions, for every admissible total flux and
datum on the unit ball there is a weak solution with `∫ ψ'(t) ∫_Ω u_c(t) dt = -ψ(0) ∫_Ω u_c0` for
every smooth compactly supported `ψ`. If `∫_Ω u_c0 ≠ 0`, then it is not true that the glioma mass
`∫_Ω u_c(t)` is zero for almost every `t > 0`. -/
theorem exists_isWeakSolution_mass {N : ℕ} {fm fh : ℝ × ℝ × ℝ → ℝ}
    (hf : ReactionHypotheses (fun _ => 0) fm fh) {J : ℝ → Fin N → E N → ℝ}
    (hJ : TotalFluxAdmissible (Metric.ball (0 : E N) 1) J) {uc0 um0 h0 : E N → ℝ}
    (hdata : IsInitialDatum (Metric.ball (0 : E N) 1) uc0 um0 h0) :
    ∃ (uc um h : ℝ → E N → ℝ) (Duc Dum Dh : ℝ → Fin N → E N → ℝ),
      IsWeakSolution unequalDrag (Metric.ball (0 : E N) 1) (fun _ => 0) fm fh J uc0 um0 h0
        uc um h Duc Dum Dh ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ t in Ioi (0 : ℝ), deriv ψ t * (∫ x in Metric.ball (0 : E N) 1, uc t x) =
          -(ψ 0 * ∫ x in Metric.ball (0 : E N) 1, uc0 x)) ∧
      (∫ x in Metric.ball (0 : E N) 1, uc0 x ≠ 0 →
        ¬ ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∫ x in Metric.ball (0 : E N) 1, uc t x = 0) := by
  obtain ⟨uc, um, h, Duc, Dum, Dh, hs⟩ := exists_isWeakSolution unequalDrag unequalDrag_ordered
    unequalDrag_Kcn_eq unequalDrag_positivity (ball_lipschitzDomain N).1
    (ball_lipschitzDomain N).2.1 (ball_lipschitzDomain N).2.2.1 (ball_lipschitzDomain N).2.2.2
    hf hJ hdata
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E N) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ t in Ioi (0 : ℝ), deriv ψ t * (∫ x in Metric.ball (0 : E N) 1, uc t x) =
        -(ψ 0 * ∫ x in Metric.ball (0 : E N) 1, uc0 x) := by
    intro ψ hψ hc
    have h1 := (hs.2.2.2 (fun _ => 1) (fun _ _ => 0) (memLp_const 1)
      (fun i => ⟨memLp_const 0, isWeakPartialDerivOn_const _ i 1⟩) ψ hψ hc).1
    simp only [mul_one, mul_zero, Finset.sum_const_zero, integral_zero, neg_zero, add_zero] at h1
    linarith
  refine ⟨uc, um, h, Duc, Dum, Dh, hs, key, fun h0 hz => h0 ?_⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 := key b b.contDiff b.hasCompactSupport
  have h2 : ∫ t in Ioi (0 : ℝ), deriv b t * (∫ x in Metric.ball (0 : E N) 1, uc t x) = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hz] with t ht
    simp [ht]
  have h3 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  rw [h2, h3, one_mul] at h1
  linarith

end DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidityExistsIsWeakSolution

end
