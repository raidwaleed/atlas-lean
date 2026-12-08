/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Electric field of a uniformly charged ball -/

open MeasureTheory Filter
open scoped Topology

namespace WantedExt.Physics

open Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private noncomputable def cylEquiv : ℝ × (ℝ × ℝ) ≃ᵐ ℝ³ :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private lemma cylEquiv_apply (z u v : ℝ) :
    cylEquiv (z, (u, v)) = WithLp.toLp 2 ![u, v, z] := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_cylEquiv :
    MeasurePreserving cylEquiv (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
      (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact h3.comp (h2.comp h1)

private lemma norm_cylEquiv_sq (z u v : ℝ) :
    ‖cylEquiv (z, (u, v))‖ ^ 2 = u ^ 2 + v ^ 2 + z ^ 2 := by
  rw [cylEquiv_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, sq_abs]

private lemma norm_zAxis_sub_cylEquiv_sq (r z u v : ℝ) :
    ‖WithLp.toLp 2 ![0, 0, r] - cylEquiv (z, (u, v))‖ ^ 2 = u ^ 2 + v ^ 2 + (r - z) ^ 2 := by
  rw [cylEquiv_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, sq_abs]

private lemma exists_rotation_to_zAxis (x : ℝ³) :
    ∃ T : ℝ³ ≃ₗᵢ[ℝ] ℝ³, T (WithLp.toLp 2 ![0, 0, ‖x‖]) = x := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨LinearIsometryEquiv.refl ℝ ℝ³, ?_⟩
    ext i
    fin_cases i <;> simp
  · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let u : ℝ³ := ‖x‖⁻¹ • x
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_three, sq_abs] using h1
    have hux : ∀ i : Fin 3, ‖x‖ * u i = x i := fun i => by
      simp [u, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hxn]
    by_cases h01 : u 0 = 0 ∧ u 1 = 0
    · have hu2 : u 2 = 1 ∨ u 2 = -1 := by
        have : u 2 ^ 2 = 1 := by nlinarith [hu_sq, h01.1, h01.2]
        exact sq_eq_one_iff.mp this
      rcases hu2 with h1 | hm1
      · refine ⟨LinearIsometryEquiv.refl ℝ ℝ³, ?_⟩
        ext i
        fin_cases i <;> simp [← hux, h01.1, h01.2, h1]
      · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
        ext i
        fin_cases i <;> simp [← hux, h01.1, h01.2, hm1]
    · set u0 : ℝ := u 0
      set u1 : ℝ := u 1
      set u2 : ℝ := u 2
      have hs_pos : 0 < u0 ^ 2 + u1 ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
        have h1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
        exact h01 ⟨h0, h1⟩
      set s : ℝ := Real.sqrt (u0 ^ 2 + u1 ^ 2)
      have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      have hs2 : s ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt hs_pos.le
      have hs3 : s ^ 3 = s * (u0 ^ 2 + u1 ^ 2) := by rw [pow_succ, hs2]; ring
      have hs4 : s ^ 4 = (u0 ^ 2 + u1 ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
      have hu2 : u2 ^ 2 = 1 - u0 ^ 2 - u1 ^ 2 := by linarith [hu_sq]
      have hnorm_alg : ∀ v0 v1 v2 : ℝ,
          ((-u1 / s) * v0 + (-u0 * u2 / s) * v1 + u0 * v2) ^ 2 +
            ((u0 / s) * v0 + (-u1 * u2 / s) * v1 + u1 * v2) ^ 2 +
            (s * v1 + u2 * v2) ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
        intro v0 v1 v2
        field_simp [hs_ne]
        ring_nf
        simp only [hs4, hs3, hs2, hu2]
        ring
      let T : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
        { toFun := fun v => WithLp.toLp 2 ![
            (-u1 / s) * v 0 + (-u0 * u2 / s) * v 1 + u0 * v 2,
            (u0 / s) * v 0 + (-u1 * u2 / s) * v 1 + u1 * v 2,
            s * v 1 + u2 * v 2]
          invFun := fun w => WithLp.toLp 2 ![
            (-u1 / s) * w 0 + (u0 / s) * w 1,
            (-u0 * u2 / s) * w 0 + (-u1 * u2 / s) * w 1 + s * w 2,
            u0 * w 0 + u1 * w 1 + u2 * w 2]
          left_inv := fun v => by
            ext j
            set v0 := v 0; set v1 := v 1; set v2 := v 2
            fin_cases j
            · change (-u1 / s) * ((-u1 / s) * v0 + (-u0 * u2 / s) * v1 + u0 * v2) +
                (u0 / s) * ((u0 / s) * v0 + (-u1 * u2 / s) * v1 + u1 * v2) = v0
              field_simp [hs_ne]; ring_nf; simp only [hs2]; ring
            · change (-u0 * u2 / s) * ((-u1 / s) * v0 + (-u0 * u2 / s) * v1 + u0 * v2) +
                (-u1 * u2 / s) * ((u0 / s) * v0 + (-u1 * u2 / s) * v1 + u1 * v2) +
                s * (s * v1 + u2 * v2) = v1
              field_simp [hs_ne]; ring_nf; simp only [hs4, hs3, hs2, hu2]; ring
            · change u0 * ((-u1 / s) * v0 + (-u0 * u2 / s) * v1 + u0 * v2) +
                u1 * ((u0 / s) * v0 + (-u1 * u2 / s) * v1 + u1 * v2) +
                u2 * (s * v1 + u2 * v2) = v2
              field_simp [hs_ne]; ring_nf; simp only [hs2, hu2]; ring
          right_inv := fun w => by
            ext j
            set w0 := w 0; set w1 := w 1; set w2 := w 2
            fin_cases j
            · change (-u1 / s) * ((-u1 / s) * w0 + (u0 / s) * w1) +
                (-u0 * u2 / s) * ((-u0 * u2 / s) * w0 + (-u1 * u2 / s) * w1 + s * w2) +
                u0 * (u0 * w0 + u1 * w1 + u2 * w2) = w0
              field_simp [hs_ne]; ring_nf; simp only [hs2, hu2]; ring
            · change (u0 / s) * ((-u1 / s) * w0 + (u0 / s) * w1) +
                (-u1 * u2 / s) * ((-u0 * u2 / s) * w0 + (-u1 * u2 / s) * w1 + s * w2) +
                u1 * (u0 * w0 + u1 * w1 + u2 * w2) = w1
              field_simp [hs_ne]; ring_nf; simp only [hs2, hu2]; ring
            · change s * ((-u0 * u2 / s) * w0 + (-u1 * u2 / s) * w1 + s * w2) +
                u2 * (u0 * w0 + u1 * w1 + u2 * w2) = w2
              field_simp [hs_ne]; ring_nf; simp only [hs2, hu2]; ring
          map_add' := fun a b => by
            ext j
            fin_cases j <;> (simp; ring)
          map_smul' := fun c v => by
            ext j
            fin_cases j <;> (simp; ring)
          norm_map' := fun v => by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
            exact hnorm_alg (v 0) (v 1) (v 2) }
      refine ⟨T, ?_⟩
      ext i
      fin_cases i <;> simp [T, u0, u1, u2, ← hux, mul_comm]

private lemma integrable_coulomb_on_ball {R : ℝ} (_hR : 0 < R) (x : ℝ³) :
    IntegrableOn (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ • (x - y)) (Metric.closedBall 0 R) ∧
    IntegrableOn (fun y : ℝ³ => (‖x - y‖ : ℝ)⁻¹) (Metric.closedBall 0 R) := by
  have hsub : Metric.closedBall (0 : ℝ³) R ⊆ Metric.ball x (R + ‖x‖ + 1) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc
      ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ < R + ‖x‖ + 1 := by linarith
  have hint_rpow : ∀ α : ℝ, α < 3 →
      IntegrableOn (fun y : ℝ³ => ‖x - y‖ ^ (-α)) (Metric.ball x (R + ‖x‖ + 1)) := by
    intro α hα
    have hball : IntegrableOn (fun z : ℝ³ => ‖z‖ ^ (-α)) (Metric.ball (0 : ℝ³) (R + ‖x‖ + 1)) := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := α)
        (by rw [finrank_euclideanSpace_fin]; norm_num)
        (by rw [finrank_euclideanSpace_fin]; exact hα)
      · filter_upwards with z
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]
      · exact (continuous_norm.measurable.pow_const (-α)).aestronglyMeasurable
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ³) (-x)
    have hpre : (fun y : ℝ³ => y + -x) ⁻¹' Metric.ball 0 (R + ‖x‖ + 1) =
        Metric.ball x (R + ‖x‖ + 1) := by
      ext y
      simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
    have hcomp : IntegrableOn (fun y : ℝ³ => ‖y + -x‖ ^ (-α)) (Metric.ball x (R + ‖x‖ + 1)) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage
        (Homeomorph.addRight (-x)).measurableEmbedding).mpr hball
    refine hcomp.congr_fun (fun y _ => ?_) Metric.isOpen_ball.measurableSet
    dsimp only
    rw [← sub_eq_add_neg, norm_sub_rev]
  constructor
  · have hdom := (hint_rpow 2 (by norm_num)).mono_set hsub
    have hmeas : AEStronglyMeasurable (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ • (x - y))
        (volume.restrict (Metric.closedBall 0 R)) :=
      (((continuous_const.sub continuous_id).norm.pow 3).measurable.inv.smul
        (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))]
    by_cases hxy : ‖x - y‖ = 0
    · simp [hxy, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
    · rw [Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      field_simp [hxy]
      ring_nf
      exact le_rfl
  · have hdom := (hint_rpow 1 (by norm_num)).mono_set hsub
    refine hdom.congr_fun (fun y _ => ?_) measurableSet_closedBall
    simp [Real.rpow_neg_one]

private lemma disk_integral_inv_sqrt {a b : ℝ} (ha : 0 < a) :
    ∫ p : ℝ × ℝ,
      (if p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2 then (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + b ^ 2))⁻¹ else 0) =
      2 * π * (Real.sqrt (a ^ 2 + b ^ 2) - |b|) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hfun : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π →
      p.1 • (if (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ≤ a ^ 2
        then (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + b ^ 2))⁻¹
        else 0) =
      (if p.1 ≤ a then p.1 * (Real.sqrt (p.1 ^ 2 + b ^ 2))⁻¹ else 0) * (1 : ℝ) := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    have hle : p.1 ^ 2 ≤ a ^ 2 ↔ p.1 ≤ a := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hsq, smul_eq_mul, mul_one]
    simp only [hle]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun ρ : ℝ => if ρ ≤ a then ρ * (Real.sqrt (ρ ^ 2 + b ^ 2))⁻¹ else 0)
      (g := fun _ : ℝ => (1 : ℝ)),
    setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have hrad : ∫ ρ in Set.Ioi (0 : ℝ), (if ρ ≤ a then ρ * (Real.sqrt (ρ ^ 2 + b ^ 2))⁻¹ else 0) =
      Real.sqrt (a ^ 2 + b ^ 2) - |b| := by
    have hsplit : (fun ρ : ℝ => if ρ ≤ a then ρ * (Real.sqrt (ρ ^ 2 + b ^ 2))⁻¹ else 0) =
        Set.indicator (Set.Iic a) (fun ρ => ρ * (Real.sqrt (ρ ^ 2 + b ^ 2))⁻¹) := by
      funext ρ; simp [Set.indicator]
    rw [hsplit, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ha.le]
    let G : ℝ → ℝ := fun ρ => Real.sqrt (ρ ^ 2 + b ^ 2)
    have hderiv : ∀ ρ ∈ Set.Ioo 0 a,
        HasDerivAt G (ρ * (Real.sqrt (ρ ^ 2 + b ^ 2))⁻¹) ρ := by
      intro ρ hρ
      have hpos : 0 < ρ ^ 2 + b ^ 2 := by nlinarith [hρ.1, sq_nonneg b]
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * ρ) ρ := by
        simpa [pow_one] using ((hasDerivAt_id ρ).pow 2).add_const (b ^ 2)
      have h2 := h1.sqrt hpos.ne'
      convert h2 using 1
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hcontG : ContinuousOn G (Set.Icc 0 a) :=
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).continuousOn
    have hint : IntervalIntegrable (fun ρ : ℝ => ρ * (Real.sqrt (ρ ^ 2 + b ^ 2))⁻¹) volume 0 a := by
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
      · exact (continuous_id.measurable.mul
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).measurable.inv
          ).aestronglyMeasurable
      · filter_upwards with ρ
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        by_cases hρ0 : ρ = 0
        · simp [hρ0]
        · have hpos : 0 < Real.sqrt (ρ ^ 2 + b ^ 2) :=
            Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hρ0, sq_nonneg b])
          rw [← div_eq_mul_inv, div_le_one hpos]
          calc
            |ρ| = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq_eq_abs ρ).symm
            _ ≤ Real.sqrt (ρ ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcontG hderiv hint]
    simp [G, Real.sqrt_sq_eq_abs]
  rw [hrad]
  ring

private lemma disk_integral_inv_cube {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∫ p : ℝ × ℝ,
      (if p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2
        then b * ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + b ^ 2)) ^ 3)⁻¹ else 0) =
      2 * π * (b / |b| - b / Real.sqrt (a ^ 2 + b ^ 2)) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hfun : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π →
      p.1 • (if (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ≤ a ^ 2
        then b * ((Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + b ^ 2)) ^ 3)⁻¹
        else 0) =
      (if p.1 ≤ a then b * p.1 * ((Real.sqrt (p.1 ^ 2 + b ^ 2)) ^ 3)⁻¹ else 0) * (1 : ℝ) := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    have hle : p.1 ^ 2 ≤ a ^ 2 ↔ p.1 ≤ a := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hsq, smul_eq_mul, mul_one]
    simp only [hle]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun,
    Measure.volume_eq_prod,
    setIntegral_prod_mul
      (f := fun ρ : ℝ => if ρ ≤ a then b * ρ * ((Real.sqrt (ρ ^ 2 + b ^ 2)) ^ 3)⁻¹ else 0)
      (g := fun _ : ℝ => (1 : ℝ)),
    setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have hrad : ∫ ρ in Set.Ioi (0 : ℝ),
      (if ρ ≤ a then b * ρ * ((Real.sqrt (ρ ^ 2 + b ^ 2)) ^ 3)⁻¹ else 0) =
      b / |b| - b / Real.sqrt (a ^ 2 + b ^ 2) := by
    have hsplit : (fun ρ : ℝ => if ρ ≤ a then b * ρ * ((Real.sqrt (ρ ^ 2 + b ^ 2)) ^ 3)⁻¹ else 0) =
        Set.indicator (Set.Iic a) (fun ρ => b * ρ * ((Real.sqrt (ρ ^ 2 + b ^ 2)) ^ 3)⁻¹) := by
      funext ρ; simp [Set.indicator]
    rw [hsplit, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ha.le]
    let G : ℝ → ℝ := fun ρ => -b / Real.sqrt (ρ ^ 2 + b ^ 2)
    have hpos_all : ∀ ρ : ℝ, 0 < ρ ^ 2 + b ^ 2 := fun ρ =>
      by nlinarith [sq_nonneg ρ, sq_pos_of_ne_zero hb]
    have hderiv : ∀ ρ ∈ Set.uIcc 0 a,
        HasDerivAt G (b * ρ * ((Real.sqrt (ρ ^ 2 + b ^ 2)) ^ 3)⁻¹) ρ := by
      intro ρ _
      have hpos := hpos_all ρ
      have hsq : Real.sqrt (ρ ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * ρ) ρ := by
        simpa [pow_one] using ((hasDerivAt_id ρ).pow 2).add_const (b ^ 2)
      have h2 := h1.sqrt hpos.ne'
      have h3 := (h2.inv hsq).const_mul (-b)
      convert h3 using 1
      · funext t; simp [G, div_eq_mul_inv]
      · field_simp [hsq]
    have hint : IntervalIntegrable
        (fun ρ : ℝ => b * ρ * ((Real.sqrt (ρ ^ 2 + b ^ 2)) ^ 3)⁻¹) volume 0 a :=
      ((continuous_const.mul continuous_id).mul
        (((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).pow 3).inv₀
          fun ρ => pow_ne_zero 3 (Real.sqrt_pos.mpr (hpos_all ρ)).ne')).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [G, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    ring
  rw [hrad]
  ring

private lemma integral_sqrt_linear {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ z in (-R)..R, Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) =
      ((R + r) ^ 3 - |R - r| ^ 3) / (3 * r) := by
  let G : ℝ → ℝ := fun z => -(1 / (3 * r)) * (R ^ 2 + r ^ 2 - 2 * r * z) *
    Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)
  have hpos : ∀ z ∈ Set.Ioo (-R) R, 0 < R ^ 2 + r ^ 2 - 2 * r * z := by
    intro z hz
    have h1 : R ^ 2 + r ^ 2 - 2 * r * R = (R - r) ^ 2 := by ring
    nlinarith [hz.2, sq_nonneg (R - r)]
  have hderiv : ∀ z ∈ Set.Ioo (-R) R,
      HasDerivAt G (Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) z := by
    intro z hz
    have hp := hpos z hz
    have hsq : Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hlin : HasDerivAt (fun t : ℝ => R ^ 2 + r ^ 2 - 2 * r * t) (-2 * r) z := by
      have h1 := (hasDerivAt_const z (R ^ 2 + r ^ 2)).sub ((hasDerivAt_id z).const_mul (2 * r))
      convert h1 using 1
      · funext t; simp
      · ring
    have hmul := (hlin.const_mul (-(1 / (3 * r)))).mul (hlin.sqrt hp.ne')
    convert hmul using 1
    set s := Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)
    have hs : s ≠ 0 := hsq
    have hs2 : s ^ 2 = R ^ 2 + r ^ 2 - 2 * r * z := Real.sq_sqrt hp.le
    field_simp [hr.ne', hs]
    nlinarith [hs2]
  have hcontG : ContinuousOn G (Set.Icc (-R) R) :=
    ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id)))
      ).continuousOn
  have hint : IntervalIntegrable (fun z : ℝ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z))
      volume (-R) R :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id))
      ).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcontG hderiv hint]
  simp only [G]
  have hplus : R ^ 2 + r ^ 2 - 2 * r * (-R) = (R + r) ^ 2 := by ring
  have hminus : R ^ 2 + r ^ 2 - 2 * r * R = (R - r) ^ 2 := by ring
  rw [hplus, hminus, Real.sqrt_sq (by linarith [hR, hr] : 0 ≤ R + r),
    Real.sqrt_sq_eq_abs, ← sq_abs (R - r)]
  field_simp [hr.ne']
  ring

private lemma integral_abs_sub {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ z in (-R)..R, |r - z| = if r ≤ R then R ^ 2 + r ^ 2 else 2 * r * R := by
  split_ifs with hrR
  · have h1 : ∫ z in (-R)..r, |r - z| = (R + r) ^ 2 / 2 := by
      have hcongr : Set.EqOn (fun z => |r - z|) (fun z => r - z) (Set.uIcc (-R) r) := by
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        exact abs_of_nonneg (by linarith [hz.2])
      rw [intervalIntegral.integral_congr hcongr]
      let G : ℝ → ℝ := fun z => -(r - z) ^ 2 / 2
      have hd : ∀ z ∈ Set.uIcc (-R) r, HasDerivAt G (r - z) z := by
        intro z _
        have hlin : HasDerivAt (fun t : ℝ => r - t) (-1) z := by
          convert (hasDerivAt_const z r).sub (hasDerivAt_id z) using 1
          · funext t; rfl
          · norm_num
        have hpow : HasDerivAt (fun t : ℝ => -(r - t) ^ 2 / 2)
            (-(2 * (r - z) ^ 1 * (-1)) / 2) z := ((hlin.pow 2).neg).div_const 2
        convert hpow using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      simp only [G]
      ring
    have h2 : ∫ z in r..R, |r - z| = (R - r) ^ 2 / 2 := by
      have hcongr : Set.EqOn (fun z => |r - z|) (fun z => z - r) (Set.uIcc r R) := by
        intro z hz
        rw [Set.uIcc_of_le hrR] at hz
        have hle : r - z ≤ 0 := by linarith [hz.1]
        dsimp only
        rw [abs_of_nonpos hle]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      let G : ℝ → ℝ := fun z => (z - r) ^ 2 / 2
      have hd : ∀ z ∈ Set.uIcc r R, HasDerivAt G (z - r) z := by
        intro z _
        have hlin : HasDerivAt (fun t : ℝ => t - r) 1 z := by
          convert (hasDerivAt_id z).sub (hasDerivAt_const z r) using 1
          · funext t; rfl
          · norm_num
        have hpow : HasDerivAt (fun t : ℝ => (t - r) ^ 2 / 2)
            (2 * (z - r) ^ 1 * 1 / 2) z := (hlin.pow 2).div_const 2
        convert hpow using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
      simp only [G]
      ring
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ => |r - z|) volume a b := fun a b =>
      (continuous_abs.comp (continuous_const.sub continuous_id)).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R) r) (hint r R), h1, h2]
    ring
  · have hcongr : Set.EqOn (fun z => |r - z|) (fun z => r - z) (Set.uIcc (-R) R) := by
      intro z hz
      rw [Set.uIcc_of_le (by linarith)] at hz
      exact abs_of_nonneg (by linarith [hz.2])
    rw [intervalIntegral.integral_congr hcongr]
    let G : ℝ → ℝ := fun z => -(r - z) ^ 2 / 2
    have hd : ∀ z ∈ Set.uIcc (-R) R, HasDerivAt G (r - z) z := by
      intro z _
      have hlin : HasDerivAt (fun t : ℝ => r - t) (-1) z := by
        convert (hasDerivAt_const z r).sub (hasDerivAt_id z) using 1
        · funext t; rfl
        · norm_num
      have hpow : HasDerivAt (fun t : ℝ => -(r - t) ^ 2 / 2)
          (-(2 * (r - z) ^ 1 * (-1)) / 2) z := ((hlin.pow 2).neg).div_const 2
      convert hpow using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    simp only [G]
    ring

private lemma integral_sub_div_sqrt_linear {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ z in (-R)..R, (r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) =
      if r ≤ R then 4 / 3 * r else 2 * R - 2 * R ^ 3 / (3 * r ^ 2) := by
  let G : ℝ → ℝ := fun z =>
    -(1 / (6 * r ^ 2)) * (R ^ 2 + r ^ 2 - 2 * r * z) * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) -
    (r ^ 2 - R ^ 2) / (2 * r ^ 2) * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)
  have hpos : ∀ z ∈ Set.Ioo (-R) R, 0 < R ^ 2 + r ^ 2 - 2 * r * z := by
    intro z hz
    have h1 : R ^ 2 + r ^ 2 - 2 * r * R = (R - r) ^ 2 := by ring
    nlinarith [hz.2, sq_nonneg (R - r)]
  have hderiv : ∀ z ∈ Set.Ioo (-R) R,
      HasDerivAt G ((r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) z := by
    intro z hz
    have hp := hpos z hz
    have hsq : Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hlin : HasDerivAt (fun t : ℝ => R ^ 2 + r ^ 2 - 2 * r * t) (-2 * r) z := by
      have h1 := (hasDerivAt_const z (R ^ 2 + r ^ 2)).sub ((hasDerivAt_id z).const_mul (2 * r))
      convert h1 using 1
      · funext t; simp
      · ring
    have hsqrt := hlin.sqrt hp.ne'
    have hterm1 := (hlin.const_mul (-(1 / (6 * r ^ 2)))).mul hsqrt
    have hterm2 := hsqrt.const_mul ((r ^ 2 - R ^ 2) / (2 * r ^ 2))
    convert hterm1.sub hterm2 using 1
    set s := Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)
    have hs : s ≠ 0 := hsq
    have hs2 : s ^ 2 = R ^ 2 + r ^ 2 - 2 * r * z := Real.sq_sqrt hp.le
    field_simp [hr.ne', hs]
    nlinarith [hs2]
  have hcontG : ContinuousOn G (Set.Icc (-R) R) := by
    have hlin : Continuous (fun z : ℝ => R ^ 2 + r ^ 2 - 2 * r * z) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    exact (((continuous_const.mul hlin).mul (Real.continuous_sqrt.comp hlin)).sub
      (continuous_const.mul (Real.continuous_sqrt.comp hlin))).continuousOn
  have hint : IntervalIntegrable
      (fun z : ℝ => (r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact ((continuous_const.sub continuous_id).measurable.div
        (Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with z hz
      rw [Set.uIoc_of_le (by linarith)] at hz
      have hge : (r - z) ^ 2 ≤ R ^ 2 + r ^ 2 - 2 * r * z := by
        have h1 : z ^ 2 ≤ R ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hR]; exact abs_le.mpr ⟨hz.1.le, hz.2⟩)
        linarith
      by_cases h0 : R ^ 2 + r ^ 2 - 2 * r * z = 0
      · simp [h0]
      · have hp : 0 < R ^ 2 + r ^ 2 - 2 * r * z :=
          lt_of_le_of_ne ((sq_nonneg _).trans hge) (Ne.symm h0)
        have hsq_pos : 0 < Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) := Real.sqrt_pos.mpr hp
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos]
        calc
          |r - z| = Real.sqrt ((r - z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) := Real.sqrt_le_sqrt hge
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcontG hderiv hint]
  simp only [G]
  have hplus : R ^ 2 + r ^ 2 - 2 * r * (-R) = (R + r) ^ 2 := by ring
  have hminus : R ^ 2 + r ^ 2 - 2 * r * R = (R - r) ^ 2 := by ring
  rw [hplus, hminus, Real.sqrt_sq (by linarith [hR, hr] : 0 ≤ R + r), Real.sqrt_sq_eq_abs]
  split_ifs with hrR
  · rw [abs_of_nonneg (by linarith [hrR] : 0 ≤ R - r)]
    field_simp [hr.ne']
    ring
  · rw [abs_of_neg (by linarith [hrR] : R - r < 0)]
    field_simp [hr.ne']
    ring

private lemma integral_sign_sub {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ z in (-R)..R, (r - z) / |r - z| = if r ≤ R then 2 * r else 2 * R := by
  split_ifs with hrR
  · have h1 : ∫ z in (-R)..r, (r - z) / |r - z| = r + R := by
      have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (-R) r → (r - z) / |r - z| = 1 := by
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := r))] with z hzr hz
        rw [Set.uIoc_of_le (by linarith)] at hz
        have hzr' : z ≠ r := hzr
        have hlt : 0 < r - z := sub_pos.mpr (lt_of_le_of_ne hz.2 hzr')
        rw [abs_of_pos hlt, div_self hlt.ne']
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have h2 : ∫ z in r..R, (r - z) / |r - z| = -(R - r) := by
      have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc r R → (r - z) / |r - z| = -1 := by
        filter_upwards with z hz
        rw [Set.uIoc_of_le hrR] at hz
        have hlt : r - z < 0 := sub_neg.mpr hz.1
        rw [abs_of_neg hlt, div_neg, div_self hlt.ne]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ => (r - z) / |r - z|) volume a b := by
      intro a b
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
      · exact ((continuous_const.sub continuous_id).measurable.div
          (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
          ).aestronglyMeasurable
      · filter_upwards with z
        by_cases hz : r - z = 0
        · simp [hz]
        · rw [Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_pos.mpr hz).ne']
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R) r) (hint r R), h1, h2]
    ring
  · have hcongr : Set.EqOn (fun z => (r - z) / |r - z|) (fun _ => (1 : ℝ)) (Set.uIcc (-R) R) := by
      intro z hz
      rw [Set.uIcc_of_le (by linarith : -R ≤ R)] at hz
      have hpos : 0 < r - z := by linarith [hz.2]
      dsimp only
      rw [abs_of_pos hpos, div_self hpos.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    ring

private lemma potential_integral_zAxis {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ y : ℝ³ in Metric.closedBall 0 R, (‖WithLp.toLp 2 ![0, 0, r] - y‖ : ℝ)⁻¹ =
      if r ≤ R then 2 * π * (R ^ 2 - r ^ 2 / 3) else 4 * π * R ^ 3 / (3 * r) := by
  let x : ℝ³ := WithLp.toLp 2 ![0, 0, r]
  have hint := (integrable_coulomb_on_ball hR x).2
  have hind : Integrable (fun y : ℝ³ => if ‖y‖ ≤ R then (‖x - y‖ : ℝ)⁻¹ else 0) volume := by
    have : (fun y : ℝ³ => if ‖y‖ ≤ R then (‖x - y‖ : ℝ)⁻¹ else 0) =
        Set.indicator (Metric.closedBall 0 R) (fun y => (‖x - y‖ : ℝ)⁻¹) := by
      funext y; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
    rw [this, integrable_indicator_iff measurableSet_closedBall]
    exact hint
  have h1 : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ : ℝ)⁻¹) =
      ∫ y : ℝ³, if ‖y‖ ≤ R then (‖x - y‖ : ℝ)⁻¹ else 0 := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext y; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  rw [h1, ← volume_preserving_cylEquiv.integral_comp cylEquiv.measurableEmbedding]
  have hint_prod : Integrable
      (fun p : ℝ × (ℝ × ℝ) => if ‖cylEquiv p‖ ≤ R then (‖x - cylEquiv p‖ : ℝ)⁻¹ else 0)
      (volume.prod volume) :=
    (volume_preserving_cylEquiv.integrable_comp_emb cylEquiv.measurableEmbedding).mpr hind
  rw [integral_prod _ hint_prod]
  have hslice : ∀ z : ℝ, z ∈ Set.Ioo (-R) R →
      (∫ p : ℝ × ℝ, if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0) =
        2 * π * (Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) - |r - z|) := by
    intro z hz
    have ha_sq : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    let a := Real.sqrt (R ^ 2 - z ^ 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr ha_sq
    have ha2 : a ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt ha_sq.le
    have hcongr : (fun p : ℝ × ℝ => if ‖cylEquiv (z, p)‖ ≤ R
          then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0) =
        (fun p : ℝ × ℝ => if p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2
          then (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (r - z) ^ 2))⁻¹ else 0) := by
      funext p
      have hnorm : ‖cylEquiv (z, p)‖ ≤ R ↔ p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2 := by
        have hsq := norm_cylEquiv_sq z p.1 p.2
        rw [ha2]
        constructor
        · intro h; nlinarith [norm_nonneg (cylEquiv (z, p))]
        · intro h; nlinarith [norm_nonneg (cylEquiv (z, p)), hR]
      have hdist : ‖x - cylEquiv (z, p)‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (r - z) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_zAxis_sub_cylEquiv_sq]
      simp only [hnorm, hdist]
    rw [hcongr, disk_integral_inv_sqrt ha_pos, ha2]
    congr 3
    ring
  have hout : ∀ z : ℝ, z ∉ Set.Icc (-R) R →
      (∫ p : ℝ × ℝ, if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0) = 0 := by
    intro z hz
    have hgt : R ^ 2 < z ^ 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hz
      rcases hz with h | h <;> nlinarith
    have hzero : ∀ p : ℝ × ℝ,
        (if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0) = 0 := by
      intro p
      have hnot : ¬ ‖cylEquiv (z, p)‖ ≤ R := by
        intro hle
        have hsq := norm_cylEquiv_sq z p.1 p.2
        nlinarith [sq_nonneg p.1, sq_nonneg p.2, norm_nonneg (cylEquiv (z, p))]
      simp [hnot]
    simp_rw [hzero, integral_zero]
  have hsplit_z : (∫ z : ℝ,
      ∫ p : ℝ × ℝ, if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0) =
      ∫ z in (-R)..R, 2 * π * (Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) - |r - z|) := by
    have hsupp : (∫ z : ℝ,
        ∫ p : ℝ × ℝ, if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0) =
        ∫ z in Set.Ioo (-R) R,
          ∫ p : ℝ × ℝ, if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ : ℝ)⁻¹ else 0 := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := -R)),
        compl_mem_ae_iff.mpr (Real.volume_singleton (a := R))] with z hzm hzp
      by_cases hz : z ∈ Set.Ioo (-R) R
      · simp [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have hzm' : z ≠ -R := hzm
        have hzp' : z ≠ R := hzp
        have hnot : z ∉ Set.Icc (-R) R := by
          intro hmem
          exact hz ⟨lt_of_le_of_ne hmem.1 hzm'.symm, lt_of_le_of_ne hmem.2 hzp'⟩
        exact hout z hnot
    rw [hsupp, setIntegral_congr_fun measurableSet_Ioo hslice,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hsplit_z, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun z : ℝ => Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z))
      volume (-R) R :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id))
      ).intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable (fun z : ℝ => |r - z|) volume (-R) R :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_sub hint1 hint2, integral_abs_sub hR hr]
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [ite_eq_left hR.le, ite_eq_left hR.le]
    simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, sub_zero,
      Real.sqrt_sq hR.le]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [integral_sqrt_linear hR hrpos]
    split_ifs with hrR
    · rw [abs_of_nonneg (by linarith)]
      field_simp [hrpos.ne']
      ring
    · rw [abs_of_neg (by linarith)]
      field_simp [hrpos.ne']
      ring

private lemma field_zComponent_zAxis {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ y : ℝ³ in Metric.closedBall 0 R,
      (‖WithLp.toLp 2 ![0, 0, r] - y‖ ^ 3)⁻¹ * (r - y 2) =
      if r ≤ R then 4 * π * r / 3 else 4 * π * R ^ 3 / (3 * r ^ 2) := by
  let x : ℝ³ := WithLp.toLp 2 ![0, 0, r]
  have hint_vec := (integrable_coulomb_on_ball hR x).1
  have hint_comp : IntegrableOn (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ * (r - y 2))
      (Metric.closedBall 0 R) := by
    have hproj : IntegrableOn (fun y : ℝ³ => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
        ((‖x - y‖ ^ 3)⁻¹ • (x - y))) (Metric.closedBall 0 R) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).integrable_comp hint_vec
    refine hproj.congr_fun (fun y _ => ?_) measurableSet_closedBall
    simp [x, smul_eq_mul]
  have hind : Integrable (fun y : ℝ³ => if ‖y‖ ≤ R then (‖x - y‖ ^ 3)⁻¹ * (r - y 2) else 0)
      volume := by
    have : (fun y : ℝ³ => if ‖y‖ ≤ R then (‖x - y‖ ^ 3)⁻¹ * (r - y 2) else 0) =
        Set.indicator (Metric.closedBall 0 R) (fun y => (‖x - y‖ ^ 3)⁻¹ * (r - y 2)) := by
      funext y; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
    rw [this, integrable_indicator_iff measurableSet_closedBall]
    exact hint_comp
  have h1 : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (r - y 2)) =
      ∫ y : ℝ³, if ‖y‖ ≤ R then (‖x - y‖ ^ 3)⁻¹ * (r - y 2) else 0 := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext y; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  rw [h1, ← volume_preserving_cylEquiv.integral_comp cylEquiv.measurableEmbedding]
  have hint_prod : Integrable
      (fun p : ℝ × (ℝ × ℝ) =>
        if ‖cylEquiv p‖ ≤ R then (‖x - cylEquiv p‖ ^ 3)⁻¹ * (r - cylEquiv p 2) else 0)
      (volume.prod volume) :=
    (volume_preserving_cylEquiv.integrable_comp_emb cylEquiv.measurableEmbedding).mpr hind
  rw [integral_prod _ hint_prod]
  have hslice : ∀ z : ℝ, z ∈ Set.Ioo (-R) R → z ≠ r →
      (∫ p : ℝ × ℝ,
        if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ ^ 3)⁻¹ * (r - cylEquiv (z, p) 2)
        else 0) =
        2 * π * ((r - z) / |r - z| - (r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) := by
    intro z hz hzr
    have ha_sq : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    let a := Real.sqrt (R ^ 2 - z ^ 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr ha_sq
    have ha2 : a ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt ha_sq.le
    have hcongr : (fun p : ℝ × ℝ =>
          if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ ^ 3)⁻¹ * (r - cylEquiv (z, p) 2)
          else 0) =
        (fun p : ℝ × ℝ =>
          if p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2
          then (r - z) * ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (r - z) ^ 2)) ^ 3)⁻¹ else 0) := by
      funext p
      have hnorm : ‖cylEquiv (z, p)‖ ≤ R ↔ p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2 := by
        have hsq := norm_cylEquiv_sq z p.1 p.2
        rw [ha2]
        constructor
        · intro h; nlinarith [norm_nonneg (cylEquiv (z, p))]
        · intro h; nlinarith [norm_nonneg (cylEquiv (z, p)), hR]
      have hdist : ‖x - cylEquiv (z, p)‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (r - z) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_zAxis_sub_cylEquiv_sq]
      have hz2 : cylEquiv (z, p) 2 = z := by rw [cylEquiv_apply]; simp
      simp only [hnorm, hdist, hz2]
      split_ifs <;> ring
    rw [hcongr, disk_integral_inv_cube ha_pos (sub_ne_zero.mpr hzr.symm), ha2]
    congr 2
    congr 2
    ring
  have hout : ∀ z : ℝ, z ∉ Set.Icc (-R) R →
      (∫ p : ℝ × ℝ,
        if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ ^ 3)⁻¹ * (r - cylEquiv (z, p) 2)
        else 0) = 0 := by
    intro z hz
    have hgt : R ^ 2 < z ^ 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hz
      rcases hz with h | h <;> nlinarith
    have hzero : ∀ p : ℝ × ℝ,
        (if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ ^ 3)⁻¹ * (r - cylEquiv (z, p) 2)
        else 0) = 0 := by
      intro p
      have hnot : ¬ ‖cylEquiv (z, p)‖ ≤ R := by
        intro hle
        have hsq := norm_cylEquiv_sq z p.1 p.2
        nlinarith [sq_nonneg p.1, sq_nonneg p.2, norm_nonneg (cylEquiv (z, p))]
      simp [hnot]
    simp_rw [hzero, integral_zero]
  have hsplit_z : (∫ z : ℝ, ∫ p : ℝ × ℝ,
        if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ ^ 3)⁻¹ * (r - cylEquiv (z, p) 2)
        else 0) =
      ∫ z in (-R)..R,
        2 * π * ((r - z) / |r - z| - (r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) := by
    have hsupp : (∫ z : ℝ, ∫ p : ℝ × ℝ,
          if ‖cylEquiv (z, p)‖ ≤ R then (‖x - cylEquiv (z, p)‖ ^ 3)⁻¹ * (r - cylEquiv (z, p) 2)
          else 0) =
        ∫ z in Set.Ioo (-R) R,
          2 * π * ((r - z) / |r - z| - (r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := -R)),
        compl_mem_ae_iff.mpr (Real.volume_singleton (a := R)),
        compl_mem_ae_iff.mpr (Real.volume_singleton (a := r))] with z hzm hzp hzr
      by_cases hz : z ∈ Set.Ioo (-R) R
      · rw [Set.indicator_of_mem hz]
        exact hslice z hz hzr
      · rw [Set.indicator_of_notMem hz]
        have hzm' : z ≠ -R := hzm
        have hzp' : z ≠ R := hzp
        have hnot : z ∉ Set.Icc (-R) R := by
          intro hmem
          exact hz ⟨lt_of_le_of_ne hmem.1 hzm'.symm, lt_of_le_of_ne hmem.2 hzp'⟩
        exact hout z hnot
    rw [hsupp, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hsplit_z, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun z : ℝ => (r - z) / |r - z|) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact ((continuous_const.sub continuous_id).measurable.div
        (continuous_abs.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    · filter_upwards with z
      by_cases hz : r - z = 0
      · simp [hz]
      · rw [Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_pos.mpr hz).ne']
  have hint2 : IntervalIntegrable
      (fun z : ℝ => (r - z) / Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z)) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact ((continuous_const.sub continuous_id).measurable.div
        (Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with z hz
      rw [Set.uIoc_of_le (by linarith)] at hz
      have hge : (r - z) ^ 2 ≤ R ^ 2 + r ^ 2 - 2 * r * z := by
        have h1 : z ^ 2 ≤ R ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hR]; exact abs_le.mpr ⟨hz.1.le, hz.2⟩)
        linarith
      by_cases h0 : R ^ 2 + r ^ 2 - 2 * r * z = 0
      · simp [h0]
      · have hp : 0 < R ^ 2 + r ^ 2 - 2 * r * z :=
          lt_of_le_of_ne ((sq_nonneg _).trans hge) (Ne.symm h0)
        have hsq_pos : 0 < Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) := Real.sqrt_pos.mpr hp
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos]
        calc
          |r - z| = Real.sqrt ((r - z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) := Real.sqrt_le_sqrt hge
  rw [intervalIntegral.integral_sub hint1 hint2, integral_sign_sub hR hr,
    integral_sub_div_sqrt_linear hR hr]
  split_ifs <;> ring

private lemma field_integral_zAxis {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ∫ y : ℝ³ in Metric.closedBall 0 R,
      (‖WithLp.toLp 2 ![0, 0, r] - y‖ ^ 3)⁻¹ • (WithLp.toLp 2 ![0, 0, r] - y) =
      (if r ≤ R then 4 * π / 3 else 4 * π * R ^ 3 / (3 * r ^ 3)) •
        WithLp.toLp 2 ![0, 0, r] := by
  let x : ℝ³ := WithLp.toLp 2 ![0, 0, r]
  have hint := (integrable_coulomb_on_ball hR x).1
  have hcomp : ∀ i : Fin 3,
      (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ • (x - y)) i =
        ∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x i - y i) := by
    intro i
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    simpa [smul_eq_mul] using this.symm
  ext i
  rw [hcomp i]
  fin_cases i <;> dsimp only
  · let S0 : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
      { toFun := fun v => WithLp.toLp 2 ![-v 0, v 1, v 2]
        invFun := fun v => WithLp.toLp 2 ![-v 0, v 1, v 2]
        left_inv := fun v => by ext j; fin_cases j <;> simp
        right_inv := fun v => by ext j; fin_cases j <;> simp
        map_add' := fun u v => by ext j; fin_cases j <;> simp [add_comm]
        map_smul' := fun c v => by ext j; fin_cases j <;> simp
        norm_map' := fun v => by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three, sq_abs] }
    have hS0x : S0 x = x := by ext j; fin_cases j <;> simp [S0, x]
    have hpre : S0 ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
      ext y; simp [Metric.mem_closedBall, dist_eq_norm]
    have hneg : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) =
        -(∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) := by
      have h := S0.measurePreserving.setIntegral_preimage_emb S0.toHomeomorph.measurableEmbedding
        (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) (Metric.closedBall 0 R)
      rw [hpre] at h
      calc
        (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0))
            = ∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - S0 y‖ ^ 3)⁻¹ * (x 0 - S0 y 0) := h.symm
        _ = ∫ y : ℝ³ in Metric.closedBall 0 R, -((‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) := by
              refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
              have hdist : ‖x - S0 y‖ = ‖x - y‖ := by
                calc
                  ‖x - S0 y‖ = ‖S0 (x - y)‖ := by rw [map_sub, hS0x]
                  _ = ‖x - y‖ := S0.norm_map _
              have hS0y : S0 y 0 = -y 0 := rfl
              have hx0 : x 0 = 0 := rfl
              rw [hdist, hS0y, hx0]
              ring
        _ = -(∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) := integral_neg _
    have hval : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) = 0 := by
      linarith
    change (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 0 - y 0)) =
      (if r ≤ R then 4 * π / 3 else 4 * π * R ^ 3 / (3 * r ^ 3)) * x 0
    rw [hval]
    simp [x]
  · let S1 : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
      { toFun := fun v => WithLp.toLp 2 ![v 0, -v 1, v 2]
        invFun := fun v => WithLp.toLp 2 ![v 0, -v 1, v 2]
        left_inv := fun v => by ext j; fin_cases j <;> simp
        right_inv := fun v => by ext j; fin_cases j <;> simp
        map_add' := fun u v => by ext j; fin_cases j <;> simp [add_comm]
        map_smul' := fun c v => by ext j; fin_cases j <;> simp
        norm_map' := fun v => by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three, sq_abs] }
    have hS1x : S1 x = x := by ext j; fin_cases j <;> simp [S1, x]
    have hpre : S1 ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
      ext y; simp [Metric.mem_closedBall, dist_eq_norm]
    have hneg : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) =
        -(∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) := by
      have h := S1.measurePreserving.setIntegral_preimage_emb S1.toHomeomorph.measurableEmbedding
        (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) (Metric.closedBall 0 R)
      rw [hpre] at h
      calc
        (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1))
            = ∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - S1 y‖ ^ 3)⁻¹ * (x 1 - S1 y 1) := h.symm
        _ = ∫ y : ℝ³ in Metric.closedBall 0 R, -((‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) := by
              refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
              have hdist : ‖x - S1 y‖ = ‖x - y‖ := by
                calc
                  ‖x - S1 y‖ = ‖S1 (x - y)‖ := by rw [map_sub, hS1x]
                  _ = ‖x - y‖ := S1.norm_map _
              have hS1y : S1 y 1 = -y 1 := rfl
              have hx1 : x 1 = 0 := rfl
              rw [hdist, hS1y, hx1]
              ring
        _ = -(∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) := integral_neg _
    have hval : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) = 0 := by
      linarith
    change (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 1 - y 1)) =
      (if r ≤ R then 4 * π / 3 else 4 * π * R ^ 3 / (3 * r ^ 3)) * x 1
    rw [hval]
    simp [x]
  · rcases hr.eq_or_lt with rfl | hrpos
    · let S2 : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := LinearIsometryEquiv.neg ℝ
      have hpre : S2 ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
        ext y; simp [Metric.mem_closedBall, dist_eq_norm]
      have hx0 : x = 0 := by ext j; fin_cases j <;> simp [x]
      have hneg : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) =
          -(∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) := by
        have h := S2.measurePreserving.setIntegral_preimage_emb S2.toHomeomorph.measurableEmbedding
          (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) (Metric.closedBall 0 R)
        rw [hpre] at h
        calc
          (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2))
              = ∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - S2 y‖ ^ 3)⁻¹ * (x 2 - S2 y 2) := h.symm
          _ = ∫ y : ℝ³ in Metric.closedBall 0 R, -((‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) := by
                refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
                have hS2 : S2 y = -y := rfl
                rw [hx0, hS2]
                simp only [zero_sub, neg_neg, norm_neg, PiLp.zero_apply, PiLp.neg_apply]
                ring
          _ = -(∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) := integral_neg _
      have hval : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) = 0 := by
        linarith
      change (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) =
        (if (0 : ℝ) ≤ R then 4 * π / 3 else 4 * π * R ^ 3 / (3 * (0 : ℝ) ^ 3)) * x 2
      rw [hval]
      simp [x]
    · have hz := field_zComponent_zAxis hR hrpos
      have hx2 : x 2 = r := rfl
      change (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ * (x 2 - y 2)) =
        (if r ≤ R then 4 * π / 3 else 4 * π * R ^ 3 / (3 * r ^ 3)) * x 2
      rw [hx2, hz]
      split_ifs
      · ring
      · field_simp [hrpos.ne']

private lemma contDiff_and_grad_ballPotential {R Q ε₀ : ℝ} (hR : 0 < R) (hε : 0 < ε₀)
    (φ : ℝ³ → ℝ) (E : ℝ³ → ℝ³)
    (hE_in : ∀ x, ‖x‖ ≤ R → E x = (Q / (4 * π * ε₀ * R ^ 3)) • x)
    (hE_out : ∀ x, R ≤ ‖x‖ → E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x)
    (hφ_in : ∀ x, ‖x‖ ≤ R → φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2))
    (hφ_out : ∀ x, R ≤ ‖x‖ → φ x = Q / (4 * π * ε₀ * ‖x‖)) :
    ContDiff ℝ 1 φ ∧ ∀ x, E x = -gradient φ x := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  let φ₁ : ℝ³ → ℝ := fun x => Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)
  let φ₂ : ℝ³ → ℝ := fun x => Q / (4 * π * ε₀ * ‖x‖)
  have hnsq : ∀ x : ℝ³, HasFDerivAt (fun y : ℝ³ => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    intro x
    have h1 := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
    convert h1 using 1
    · funext y; exact (real_inner_self_eq_norm_sq y).symm
    · ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq,
        real_inner_comm v x]
      ring
  have hderiv1 : ∀ x : ℝ³, HasGradientAt φ₁ (-((Q / (4 * π * ε₀ * R ^ 3)) • x)) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt φ₁
        ((-(Q / (8 * π * ε₀ * R) / R ^ 2)) • (2 • innerSL ℝ x)) x := by
      have hmul := (hnsq x).const_smul (-(Q / (8 * π * ε₀ * R) / R ^ 2))
      have hadd := hmul.const_add (Q / (8 * π * ε₀ * R) * 3)
      convert hadd using 1
      funext y
      simp only [φ₁, Pi.smul_apply, smul_eq_mul]
      ring
    convert h1 using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_neg_left, real_inner_smul_left, smul_eq_mul]
    field_simp [hpi, hε.ne', hR.ne']
    ring
  have hderiv2 : ∀ x : ℝ³, x ≠ 0 → HasGradientAt φ₂ (-((Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x)) x := by
    intro x hx
    rw [hasGradientAt_iff_hasFDerivAt]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinv_d : HasDerivAt (fun t : ℝ => Q / (4 * π * ε₀) * (Real.sqrt t)⁻¹)
        (-(Q / (8 * π * ε₀ * ‖x‖ ^ 3))) (‖x‖ ^ 2) := by
      have hsq := Real.hasDerivAt_sqrt (sq_pos_of_pos hxpos).ne'
      have hinv := hsq.inv (Real.sqrt_pos.mpr (sq_pos_of_pos hxpos)).ne'
      have hmul := hinv.const_mul (Q / (4 * π * ε₀))
      convert hmul using 1
      rw [Real.sqrt_sq hxpos.le]
      field_simp [hpi, hε.ne', hxpos.ne']
      ring
    have hcomp := hinv_d.comp_hasFDerivAt x (hnsq x)
    convert hcomp using 1
    · funext y
      simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg y), φ₂]
      field_simp [hpi, hε.ne']
    · ext v
      simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
        inner_neg_left, real_inner_smul_left, smul_eq_mul]
      field_simp [hpi, hε.ne', hxpos.ne']
      ring
  have hgrad : ∀ x : ℝ³, HasGradientAt φ (-E x) x := by
    intro x
    rcases lt_trichotomy ‖x‖ R with hlt | heq | hgt
    · have hxball : x ∈ Metric.ball (0 : ℝ³) R := by rwa [Metric.mem_ball, dist_zero_right]
      have hEq : φ =ᶠ[𝓝 x] φ₁ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact hφ_in y hy.le
      rw [hE_in x hlt.le]
      exact (hderiv1 x).congr_of_eventuallyEq hEq
    · have hxne : x ≠ 0 := norm_ne_zero_iff.mp (heq.symm ▸ hR.ne')
      have hd1 : HasFDerivAt φ₁ (innerSL ℝ (-E x)) x := by
        rw [hE_in x heq.le]
        exact hasGradientAt_iff_hasFDerivAt.mp (hderiv1 x)
      have hd2 : HasFDerivAt φ₂ (innerSL ℝ (-E x)) x := by
        rw [hE_out x heq.ge]
        exact hasGradientAt_iff_hasFDerivAt.mp (hderiv2 x hxne)
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO]
      rw [hasFDerivAt_iff_isLittleO] at hd1 hd2
      rw [Asymptotics.isLittleO_iff] at hd1 hd2 ⊢
      intro c hc
      filter_upwards [hd1 hc, hd2 hc] with y hy1 hy2
      have hφx1 : φ x = φ₁ x := hφ_in x heq.le
      have hφx2 : φ x = φ₂ x := hφ_out x heq.ge
      by_cases hy : ‖y‖ ≤ R
      · rw [hφ_in y hy, hφx1]
        exact hy1
      · rw [hφ_out y (le_of_not_ge hy), hφx2]
        exact hy2
    · have hxne : x ≠ 0 := norm_ne_zero_iff.mp (hR.trans hgt).ne'
      have hopen : IsOpen {y : ℝ³ | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hEq : φ =ᶠ[𝓝 x] φ₂ := by
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact hφ_out y (le_of_lt hy)
      rw [hE_out x hgt.le]
      exact (hderiv2 x hxne).congr_of_eventuallyEq hEq
  have hE_cont : Continuous E := by
    have hfun : E = fun x : ℝ³ =>
        (Q / (4 * π * ε₀ * (max R ‖x‖) ^ 3)) • x := by
      funext x
      by_cases hx : ‖x‖ ≤ R
      · rw [hE_in x hx, max_eq_left hx]
      · rw [hE_out x (le_of_not_ge hx), max_eq_right (le_of_not_ge hx)]
    rw [hfun]
    have hmax_pos : ∀ x : ℝ³, 0 < max R ‖x‖ := fun x => lt_of_lt_of_le hR (le_max_left R ‖x‖)
    exact (continuous_const.div
      (continuous_const.mul ((continuous_const.max continuous_norm).pow 3))
      (fun x => mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hε.ne')
        (pow_ne_zero 3 (hmax_pos x).ne'))).smul continuous_id
  have hC1 : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hasGradientAt_iff_hasFDerivAt.mp (hgrad x)).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ φ = fun x => innerSL ℝ (-E x) := by
      funext x
      exact (hasGradientAt_iff_hasFDerivAt.mp (hgrad x)).fderiv
    rw [hfderiv]
    exact (innerSL ℝ (E := ℝ³)).continuous.comp hE_cont.neg
  exact ⟨hC1, fun x => by rw [(hgrad x).gradient, neg_neg]⟩

/-- Let `R > 0`, `Q : ℝ` and `ε₀ > 0`, and work in `ℝ³` with the Euclidean structure and Lebesgue
measure. Let `ρ y = 3 * Q / (4 * π * R ^ 3)` if `‖y‖ ≤ R` and `ρ y = 0` otherwise. The Coulomb
field and potential of `ρ` are
`E x = (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)` and
`φ x = (1 / (4 * π * ε₀)) * ∫ y, ρ y / ‖x - y‖`. Both integrands are integrable for every `x`.
Then
`E x = (Q / (4 * π * ε₀ * R ^ 3)) • x` for `‖x‖ ≤ R`, `E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x` for
`‖x‖ ≥ R`, `φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)` for `‖x‖ ≤ R` and
`φ x = Q / (4 * π * ε₀ * ‖x‖)` for `‖x‖ ≥ R`; the two formulas agree on the sphere `‖x‖ = R`.
Moreover `φ` is continuously differentiable with `E x = -∇ φ x` everywhere.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 4-7, Eq. (4.39) (exterior field), and Section 5-7, Eq. (5.7)
(interior field). -/
public theorem uniformlyChargedBall_field {R Q ε₀ : ℝ} (hR : 0 < R) (hε : 0 < ε₀) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => if ‖y‖ ≤ R then 3 * Q / (4 * π * R ^ 3) else 0
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 / (4 * π * ε₀) * ∫ y, ρ y / ‖x - y‖
    (∀ x, Integrable (fun y => ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) ∧
      Integrable (fun y => ρ y / ‖x - y‖)) ∧
    (∀ x, ‖x‖ ≤ R → E x = (Q / (4 * π * ε₀ * R ^ 3)) • x) ∧
    (∀ x, R ≤ ‖x‖ → E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x) ∧
    (∀ x, ‖x‖ ≤ R → φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)) ∧
    (∀ x, R ≤ ‖x‖ → φ x = Q / (4 * π * ε₀ * ‖x‖)) ∧
    ContDiff ℝ 1 φ ∧ ∀ x, E x = -gradient φ x := by
  intro ρ E φ
  let c₀ : ℝ := 3 * Q / (4 * π * R ^ 3)
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hint : ∀ x : ℝ³,
      Integrable (fun y => ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) ∧
      Integrable (fun y => ρ y / ‖x - y‖) := by
    intro x
    obtain ⟨h1, h2⟩ := integrable_coulomb_on_ball hR x
    constructor
    · have hfun : (fun y : ℝ³ => ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) =
          Set.indicator (Metric.closedBall 0 R) (fun y => c₀ • (‖x - y‖ ^ 3)⁻¹ • (x - y)) := by
        funext y
        simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, sub_zero, ρ, c₀]
        split_ifs <;> simp
      rw [hfun, integrable_indicator_iff measurableSet_closedBall]
      exact h1.smul c₀
    · have hfun : (fun y : ℝ³ => ρ y / ‖x - y‖) =
          Set.indicator (Metric.closedBall 0 R) (fun y => c₀ * (‖x - y‖ : ℝ)⁻¹) := by
        funext y
        simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, sub_zero, ρ, c₀,
          div_eq_mul_inv]
        split_ifs <;> simp
      rw [hfun, integrable_indicator_iff measurableSet_closedBall]
      exact h2.const_mul c₀
  have hE_all : ∀ x : ℝ³,
      E x = (if ‖x‖ ≤ R then Q / (4 * π * ε₀ * R ^ 3) else Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x := by
    intro x
    obtain ⟨T, hTx⟩ := exists_rotation_to_zAxis x
    let x₀ : ℝ³ := WithLp.toLp 2 ![0, 0, ‖x‖]
    have hE_ind : (∫ y : ℝ³, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) =
        c₀ • ∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ • (x - y) := by
      have hfun : (fun y : ℝ³ => ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) =
          Set.indicator (Metric.closedBall 0 R) (fun y => c₀ • (‖x - y‖ ^ 3)⁻¹ • (x - y)) := by
        funext y
        simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, sub_zero, ρ, c₀]
        split_ifs <;> simp
      rw [hfun, integral_indicator measurableSet_closedBall, integral_smul]
    have hrot : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ ^ 3)⁻¹ • (x - y)) =
        T (∫ u : ℝ³ in Metric.closedBall 0 R, (‖x₀ - u‖ ^ 3)⁻¹ • (x₀ - u)) := by
      have hpre : T ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
        ext u; simp [Metric.mem_closedBall, dist_eq_norm]
      have h1 := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
        (fun y : ℝ³ => (‖x - y‖ ^ 3)⁻¹ • (x - y)) (Metric.closedBall 0 R)
      rw [hpre] at h1
      have hcomm : (∫ u : ℝ³ in Metric.closedBall 0 R, T ((‖x₀ - u‖ ^ 3)⁻¹ • (x₀ - u))) =
          T (∫ u : ℝ³ in Metric.closedBall 0 R, (‖x₀ - u‖ ^ 3)⁻¹ • (x₀ - u)) :=
        T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
          (integrable_coulomb_on_ball hR x₀).1
      rw [← h1, ← hcomm]
      refine setIntegral_congr_fun measurableSet_closedBall fun u _ => ?_
      have hsub : x - T u = T (x₀ - u) := by rw [map_sub, hTx]
      rw [hsub, T.norm_map]
      simp [map_smul]
    change (1 / (4 * π * ε₀)) • ∫ y : ℝ³, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y) = _
    rw [hE_ind, hrot, field_integral_zAxis hR (norm_nonneg x), map_smul, hTx, smul_smul, smul_smul]
    congr 1
    simp only [c₀]
    split_ifs with hxR
    · field_simp [hpi, hε.ne', hR.ne']
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (le_of_not_ge hxR)
      field_simp [hpi, hε.ne', hR.ne', hx_pos.ne']
  have hφ_all : ∀ x : ℝ³,
      φ x = if ‖x‖ ≤ R then Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)
        else Q / (4 * π * ε₀ * ‖x‖) := by
    intro x
    obtain ⟨T, hTx⟩ := exists_rotation_to_zAxis x
    let x₀ : ℝ³ := WithLp.toLp 2 ![0, 0, ‖x‖]
    have hφ_ind : (∫ y : ℝ³, ρ y / ‖x - y‖) =
        c₀ * ∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ : ℝ)⁻¹ := by
      have hfun : (fun y : ℝ³ => ρ y / ‖x - y‖) =
          Set.indicator (Metric.closedBall 0 R) (fun y => c₀ * (‖x - y‖ : ℝ)⁻¹) := by
        funext y
        simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, sub_zero, ρ, c₀,
          div_eq_mul_inv]
        split_ifs <;> simp
      rw [hfun, integral_indicator measurableSet_closedBall, integral_const_mul]
    have hrot : (∫ y : ℝ³ in Metric.closedBall 0 R, (‖x - y‖ : ℝ)⁻¹) =
        ∫ u : ℝ³ in Metric.closedBall 0 R, (‖x₀ - u‖ : ℝ)⁻¹ := by
      have hpre : T ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
        ext u; simp [Metric.mem_closedBall, dist_eq_norm]
      have h1 := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
        (fun y : ℝ³ => (‖x - y‖ : ℝ)⁻¹) (Metric.closedBall 0 R)
      rw [hpre] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_closedBall fun u _ => ?_
      have hsub : x - T u = T (x₀ - u) := by rw [map_sub, hTx]
      rw [hsub, T.norm_map]
    change 1 / (4 * π * ε₀) * ∫ y : ℝ³, ρ y / ‖x - y‖ = _
    rw [hφ_ind, hrot, potential_integral_zAxis hR (norm_nonneg x)]
    simp only [c₀]
    split_ifs with hxR
    · field_simp [hpi, hε.ne', hR.ne']
      ring
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (le_of_not_ge hxR)
      field_simp [hpi, hε.ne', hR.ne', hx_pos.ne']
  have hE_in : ∀ x, ‖x‖ ≤ R → E x = (Q / (4 * π * ε₀ * R ^ 3)) • x := fun x hx => by
    rw [hE_all x, ite_eq_left hx]
  have hE_out : ∀ x, R ≤ ‖x‖ → E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x := fun x hx => by
    rw [hE_all x]
    split_ifs with hx'
    · have heq : ‖x‖ = R := le_antisymm hx' hx
      rw [heq]
    · rfl
  have hφ_in : ∀ x, ‖x‖ ≤ R → φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2) := fun x hx => by
    rw [hφ_all x, ite_eq_left hx]
  have hφ_out : ∀ x, R ≤ ‖x‖ → φ x = Q / (4 * π * ε₀ * ‖x‖) := fun x hx => by
    rw [hφ_all x]
    split_ifs with hx'
    · have heq : ‖x‖ = R := le_antisymm hx' hx
      rw [heq]
      field_simp [hpi, hε.ne', hR.ne']
      ring
    · rfl
  have ⟨hC1, hE_grad⟩ := contDiff_and_grad_ballPotential hR hε φ E hE_in hE_out hφ_in hφ_out
  exact ⟨hint, hE_in, hE_out, hφ_in, hφ_out, hC1, hE_grad⟩

end WantedExt.Physics
