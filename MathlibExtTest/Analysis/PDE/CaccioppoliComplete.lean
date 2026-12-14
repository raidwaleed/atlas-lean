/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.CaccioppoliComplete
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for `CaccioppoliComplete`

Provides:
1. A positive nonzero instantiation of `caccioppoli_energy_inequality` in dimension $n = 1$ with
   $\lambda = \Lambda = \kappa = 1$, $U = B_3(0)$, $r = 1$, $R = 2$, $k = 0$, and the non-constant
   harmonic function $u(x) = x_0$, verifying both the Caccioppoli energy bound and strict
   positivity of the left-hand side $\int_{B_1(0)} |\partial_0 u|^2 = 2 > 0$.
2. A genuine negative boundary test dropping only the weak-solution hypothesis `hsol` (while all
   ellipticity, boundedness, $H^1(U)$, weak-derivative, and compact-ball hypotheses hold),
   using the oscillatory family $u_m(x) = \sin(m x_0)$ to prove that no constant $C > 0$ can
   satisfy the Caccioppoli inequality without `hsol`.
-/

namespace MathlibExtTest.Analysis.PDE.CaccioppoliComplete

open MeasureTheory
open scoped ContDiff ENNReal
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

private noncomputable def e1Equiv : E 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma e1_measurePreserving : MeasurePreserving e1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    ((PiLp.volume_preserving_toLp (Fin 1)).symm (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)))

private lemma e1_ball_preimage (R : ℝ) :
    e1Equiv ⁻¹' Set.Ioo (-R) R = Metric.ball (0 : E 1) R := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioo, Metric.mem_ball, dist_zero_right, e1Equiv,
    MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply]
  have hnorm : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_lt]
  rfl

private lemma integral_e1_ball (R : ℝ) (f : ℝ → ℝ) :
    (∫ x in Metric.ball (0 : E 1) R, f (x 0)) = ∫ t in Set.Ioo (-R) R, f t := by
  rw [← e1_ball_preimage R]
  have hmp := e1_measurePreserving
  have h := hmp.setIntegral_preimage_emb e1Equiv.measurableEmbedding f (Set.Ioo (-R) R)
  simpa [e1Equiv] using h

private lemma isWeakPartialDerivOn_of_contDiff {U : Set (E 1)} {u g : E 1 → ℝ}
    (hu : ContDiff ℝ 1 u) (hg : ∀ x, fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) = g x) :
    IsWeakPartialDerivOn U 0 u g := by
  intro φ hφ
  have hpd_cd : ContDiff ℝ ∞ (partialDeriv 0 φ) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).contDiff.comp
      (hφ.1.fderiv_right (by simp))
  have hpd_supp : tsupport (partialDeriv 0 φ) ⊆ U := by
    refine (closure_minimal ?_ isClosed_closure).trans hφ.2.2
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h0 : partialDeriv 0 φ x = 0 := by
      change fderiv ℝ φ x (EuclideanSpace.single 0 (1 : ℝ)) = 0
      have hfd : fderiv ℝ φ x = 0 := by simpa using hev.fderiv_eq
      rw [hfd]; simp
    exact hx h0
  have hpd_cs : HasCompactSupport (partialDeriv 0 φ) :=
    hφ.2.1.of_isClosed_subset isClosed_closure (by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      by_contra hnot
      have hev : φ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : partialDeriv 0 φ x = 0 := by
        change fderiv ℝ φ x (EuclideanSpace.single 0 (1 : ℝ)) = 0
        have hfd : fderiv ℝ φ x = 0 := by simpa using hev.fderiv_eq
        rw [hfd]; simp
      exact hx h0)
  have hset1 : ∫ x in U, u x * partialDeriv 0 φ x = ∫ x, u x * partialDeriv 0 φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport (partialDeriv 0 φ) := fun h => hx (hpd_supp h)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hset2 : ∫ x in U, g x * φ x = ∫ x, g x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hnot : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hset1, hset2]
  have hg_cont : Continuous g := by
    have : g = fun x => fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun x => (hg x).symm
    rw [this]
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).continuous).comp
      (hu.continuous_fderiv one_ne_zero)
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (f := u) (g := φ)
    (by
      have : (fun x => fderiv ℝ u x (EuclideanSpace.single 0 1) * φ x) = fun x => g x * φ x := by
        ext x; rw [hg x]
      rw [this]
      exact (hg_cont.mul hφ.1.continuous).integrable_of_hasCompactSupport
        (μ := volume) hφ.2.1.mul_left)
    ((hu.continuous.mul hpd_cd.continuous).integrable_of_hasCompactSupport
      (μ := volume) hpd_cs.mul_left)
    ((hu.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport
      (μ := volume) hφ.2.1.mul_left)
    (fun x _ => hu.differentiable one_ne_zero x)
    (fun x _ => hφ.1.differentiable (by simp) x)
  simpa [partialDeriv, hg] using h1

/-- Positive nonzero test for `caccioppoli_energy_inequality`: for $n = 1$, $\lambda = \Lambda =
\kappa = 1$, $U = B_3(0)$, $u(x) = x_0$, $Du_0 \equiv 1$, $r = 1$, $R = 2$, $k = 0$, the
inequality holds with a strictly positive left-hand side $\int_{B_1(0)} 1 = 2 > 0$. -/
example :
    ∃ C : ℝ, 0 < C ∧
      0 < (∫ _x in Metric.ball (0 : E 1) 1, ∑ _i : Fin 1, (1 : ℝ) ^ 2) ∧
      (∫ _x in Metric.ball (0 : E 1) 1, ∑ _i : Fin 1, (1 : ℝ) ^ 2) ≤
        C / (2 - 1) ^ 2 * ∫ x in Metric.ball (0 : E 1) 2, ((x 0) - 0) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := caccioppoli_energy_inequality 1 1
  set U : Set (E 1) := Metric.ball 0 3
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set a : Fin 1 → Fin 1 → E 1 → ℝ := fun _ _ _ => 1
  set u : E 1 → ℝ := fun x => x 0
  set Du : Fin 1 → E 1 → ℝ := fun _ _ => 1
  have hu_cd : ContDiff ℝ 1 u :=
    ((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).contDiff).of_le le_top
  have hu_mem : MemLp u 2 (volume.restrict U) := by
    refine memLp_top_of_bound hu_cd.continuous.aestronglyMeasurable 3 ?_ |>.mono_exponent le_top
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hx3 : ‖x‖ < 3 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have h1 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    simpa [u, Real.norm_eq_abs] using h1.trans hx3.le
  have hDu_mem : ∀ i : Fin 1, MemLp (Du i) 2 (volume.restrict U) := fun _ => memLp_const 1
  have hDu_weak : ∀ i : Fin 1, IsWeakPartialDerivOn U i u (Du i) := fun i => by
    fin_cases i
    refine isWeakPartialDerivOn_of_contDiff hu_cd fun x => ?_
    have hd : HasFDerivAt u (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).hasFDerivAt
    rw [hd.fderiv]
    simp [Du, EuclideanSpace.proj, EuclideanSpace.single]
  have hsol : IsWeakSolutionOn U (fun i j x => a j i x) 0 0 0 u := by
    refine ⟨hu_mem, Du, fun i => ⟨hDu_mem i, hDu_weak i⟩, fun φ hφ => ?_⟩
    simp only [a, Du, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, integral_zero,
      Fin.sum_univ_one, one_mul]
    have hpd := isWeakPartialDerivOn_of_contDiff (U := U) (u := fun _ => (1 : ℝ)) (g := fun _ => 0)
      contDiff_const (fun x => by simp) φ hφ
    simpa using hpd
  have hbound := hC 1 1 zero_lt_one le_rfl (div_one 1) U Metric.isOpen_ball a
    (fun _ _ => memLp_const 1)
    (Filter.Eventually.of_forall fun _ ξ => by simp [a]; ring_nf; rfl)
    (Filter.Eventually.of_forall fun _ _ _ => by simp [a])
    u ⟨hu_mem, fun i => ⟨Du i, hDu_mem i, hDu_weak i⟩⟩ hsol Du
    (fun i => ⟨hDu_mem i, hDu_weak i⟩) 0 1 2 zero_lt_one (by norm_num)
    ((isCompact_closedBall (0 : E 1) 2).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall))
    ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num)))
    0
  refine ⟨C, hC_pos, ?_, hbound⟩
  have heq : (∫ x in Metric.ball (0 : E 1) 1, ∑ _i : Fin 1, (1 : ℝ) ^ 2) =
      ∫ _t in Set.Ioo (-1 : ℝ) 1, (1 : ℝ) := by
    simpa [Fin.sum_univ_one] using integral_e1_ball 1 (fun _ => (1 : ℝ))
  rw [heq, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- Genuine negative boundary test for `caccioppoli_energy_inequality`: dropping only `hsol`
(keeping `lam = Λ = κ = 1`, `U = B_3(0)`, `a = id`, `MemH1On U u`, `hDu`, `r = 1`, `R = 2`,
`k = 0`, and compact ball closure in `U`), no constant $C > 0$ can bound the Dirichlet energy on
$B_1(0)$ by $C / (2 - 1)^2 \int_{B_2(0)} u^2$, as witnessed by $u_m(x) = \sin(m x_0)$. -/
example :
    let U : Set (E 1) := Metric.ball 0 3
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (u : E 1 → ℝ) (Du : Fin 1 → E 1 → ℝ),
        MemH1On U u →
        (∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)) →
        (∫ x in Metric.ball (0 : E 1) 1, ∑ i, (Du i x) ^ 2) ≤
          C / (2 - 1) ^ 2 * ∫ x in Metric.ball (0 : E 1) 2, (u x - 0) ^ 2 := by
  intro U
  rintro ⟨C, hC_pos, hC⟩
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set m : ℝ := max (4 * C + 2) 2
  have hm_ge2 : 2 ≤ m := le_max_right _ _
  have hm_pos : 0 < m := by linarith
  have hm_gt : 4 * C < m ^ 2 / 2 := by
    have h1 : 4 * C + 2 ≤ m := le_max_left _ _
    nlinarith
  set u : E 1 → ℝ := fun x => Real.sin (m * x 0)
  set Du : Fin 1 → E 1 → ℝ := fun _ x => m * Real.cos (m * x 0)
  have hu_cd : ContDiff ℝ 1 u :=
    Real.contDiff_sin.of_le le_top |>.comp
      (contDiff_const.mul
        (((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).contDiff).of_le le_top))
  have hu_mem : MemLp u 2 (volume.restrict U) :=
    (memLp_top_of_bound hu_cd.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        simpa [u, Real.norm_eq_abs] using Real.abs_sin_le_one (m * x 0))).mono_exponent le_top
  have hDu_mem : ∀ i : Fin 1, MemLp (Du i) 2 (volume.restrict U) := fun i => by
    have hcont : Continuous (Du i) :=
      continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous))
    refine (memLp_top_of_bound hcont.aestronglyMeasurable m
      (Filter.Eventually.of_forall fun x => ?_)).mono_exponent le_top
    rw [Real.norm_eq_abs]
    dsimp only [Du]
    rw [abs_mul, abs_of_pos hm_pos]
    exact mul_le_of_le_one_right hm_pos.le (Real.abs_cos_le_one _)
  have hDu_weak : ∀ i : Fin 1, IsWeakPartialDerivOn U i u (Du i) := fun i => by
    fin_cases i
    refine isWeakPartialDerivOn_of_contDiff hu_cd fun x => ?_
    have h1 : HasFDerivAt (fun y : E 1 => m * y 0)
        (m • (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).hasFDerivAt).const_mul m
    have h2 := (Real.hasDerivAt_sin (m * x 0)).comp_hasFDerivAt x h1
    change fderiv ℝ (Real.sin ∘ fun y : E 1 => m * y 0) x (EuclideanSpace.single 0 1) = _
    rw [h2.fderiv]
    simp [Du, EuclideanSpace.proj, EuclideanSpace.single, smul_eq_mul, mul_comm]
  have hineq := hC u Du ⟨hu_mem, fun i => ⟨Du i, hDu_mem i, hDu_weak i⟩⟩
    (fun i => ⟨hDu_mem i, hDu_weak i⟩)
  -- Upper bound RHS: `∫_{B_2(0)} sin(m x₀)^2 ≤ 4`
  have hrhs_le : ∫ x in Metric.ball (0 : E 1) 2, (u x - 0) ^ 2 ≤ 4 := by
    have heq : (∫ x in Metric.ball (0 : E 1) 2, (u x - 0) ^ 2) =
        ∫ t in Set.Ioo (-2 : ℝ) 2, (Real.sin (m * t)) ^ 2 := by
      simpa [u] using integral_e1_ball 2 (fun t => (Real.sin (m * t)) ^ 2)
    rw [heq]
    have hmono : (∫ t in Set.Ioo (-2 : ℝ) 2, (Real.sin (m * t)) ^ 2) ≤
        ∫ _t in Set.Ioo (-2 : ℝ) 2, (1 : ℝ) := by
      refine setIntegral_mono_on ?_
        (integrableOn_const (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne)
        measurableSet_Ioo fun t _ => ?_
      · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
          |>.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
      · nlinarith [Real.sin_sq_le_one (m * t)]
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  -- Lower bound LHS: `∫_{B_1(0)} (m cos(m x₀))^2 ≥ m^2 / 2`
  have hlhs_ge : m ^ 2 / 2 ≤ ∫ x in Metric.ball (0 : E 1) 1, ∑ i : Fin 1, (Du i x) ^ 2 := by
    have heq : (∫ x in Metric.ball (0 : E 1) 1, ∑ i : Fin 1, (Du i x) ^ 2) =
        ∫ t in Set.Ioo (-1 : ℝ) 1, m ^ 2 * (Real.cos (m * t)) ^ 2 := by
      have h1 : (fun x : E 1 => ∑ i : Fin 1, (Du i x) ^ 2) =
          fun x => m ^ 2 * (Real.cos (m * x 0)) ^ 2 := by
        ext x; simp [Du]; ring
      rw [h1]
      exact integral_e1_ball 1 (fun t => m ^ 2 * (Real.cos (m * t)) ^ 2)
    rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ => m ^ 2 * (s / 2 + Real.sin (2 * m * s) / (4 * m)))
          (m ^ 2 * (Real.cos (m * t)) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 2 * m * s) (2 * m) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * m)
      have h2 : HasDerivAt (fun s : ℝ => s / 2 + Real.sin (2 * m * s) / (4 * m))
          (1 / 2 + Real.cos (2 * m * t) * (2 * m) / (4 * m)) t :=
        ((hasDerivAt_id' t).div_const 2).add ((h1.sin).div_const (4 * m))
      have hcos : 1 / 2 + Real.cos (2 * m * t) * (2 * m) / (4 * m) = (Real.cos (m * t)) ^ 2 := by
        have hdbl : Real.cos (2 * m * t) = 2 * (Real.cos (m * t)) ^ 2 - 1 := by
          rw [show 2 * m * t = 2 * (m * t) by ring, Real.cos_two_mul]
        rw [hdbl]
        field_simp [hm_pos.ne']
        ring
      rw [hcos] at h2
      exact h2.const_mul (m ^ 2)
    have hint : IntervalIntegrable (fun t : ℝ => m ^ 2 * (Real.cos (m * t)) ^ 2) volume (-1) 1 :=
      (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).pow 2)).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin : |Real.sin (2 * m * 1)| ≤ 1 := Real.abs_sin_le_one _
    have hsin_neg : Real.sin (2 * m * -1) = -Real.sin (2 * m * 1) := by
      rw [show 2 * m * -1 = -(2 * m * 1) by ring, Real.sin_neg]
    rw [hsin_neg]
    have hdiv_ge : -(1 / 2 : ℝ) ≤ Real.sin (2 * m * 1) / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]
      have hlow : -1 ≤ Real.sin (2 * m * 1) := (abs_le.mp hsin).1
      nlinarith
    have hsimp : m ^ 2 * (1 / 2 + Real.sin (2 * m * 1) / (4 * m)) -
        m ^ 2 * (-1 / 2 + -Real.sin (2 * m * 1) / (4 * m)) =
        m ^ 2 * (1 + Real.sin (2 * m * 1) / (2 * m)) := by ring
    rw [hsimp]
    nlinarith
  have h1 : C / (2 - 1) ^ 2 * ∫ x in Metric.ball (0 : E 1) 2, (u x - 0) ^ 2 ≤ 4 * C := by
    have : C / (2 - 1) ^ 2 = C := by norm_num
    rw [this]
    nlinarith
  linarith

end MathlibExtTest.Analysis.PDE.CaccioppoliComplete
