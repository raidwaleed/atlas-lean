/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.LinearControllability
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact

/-!
# The infinite-horizon linear-quadratic regulator

Proves the infinite-horizon continuous-time linear-quadratic regulator (LQR) theorem and
existence of the stabilizing solution of the algebraic Riccati equation (Kalman 1960;
Sontag, *Mathematical Control Theory*, 2nd ed., §8.4, Lemma 8.4.1 & Theorem 41).
-/

namespace WantedExt.Analysis.LinearQuadraticInfiniteHorizonWanted

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-! ### Section 1: Self-adjoint and positive-definite operator helpers -/

section LinAlgHelpers

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]

omit [FiniteDimensional ℝ E] in
private lemma inner_self_adjoint {M : E →L[ℝ] E} (hM : M.adjoint = M) (x y : E) :
    ⟪M x, y⟫ = ⟪x, M y⟫ := by
  have := ContinuousLinearMap.adjoint_inner_right M x y
  simpa [hM] using this.symm

omit [FiniteDimensional ℝ U] in
private lemma adjoint_inv_of_self_adjoint {R Rinv : U →L[ℝ] U}
    (hR : R.adjoint = R)
    (hL : Rinv.comp R = ContinuousLinearMap.id ℝ U) :
    Rinv.adjoint = Rinv := by
  have h1 : R.adjoint.comp Rinv.adjoint = ContinuousLinearMap.id ℝ U := by
    rw [← ContinuousLinearMap.adjoint_comp, hL, ContinuousLinearMap.adjoint_id]
  rw [hR] at h1
  calc
    Rinv.adjoint = (ContinuousLinearMap.id ℝ U).comp Rinv.adjoint := by simp
    _ = (Rinv.comp R).comp Rinv.adjoint := by rw [hL]
    _ = Rinv.comp (R.comp Rinv.adjoint) := by ext; simp
    _ = Rinv.comp (ContinuousLinearMap.id ℝ U) := by rw [h1]
    _ = Rinv := by simp

omit [FiniteDimensional ℝ U] [CompleteSpace U] in
private lemma inner_pos_of_nonneg {R : U →L[ℝ] U} (hRpos : ∀ u ≠ 0, 0 < ⟪u, R u⟫) (u : U) :
    0 ≤ ⟪u, R u⟫ := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (hRpos u hu).le

omit [FiniteDimensional ℝ U] [CompleteSpace U] in
private lemma eq_zero_of_inner_pos_eq_zero {R : U →L[ℝ] U}
    (hRpos : ∀ u ≠ 0, 0 < ⟪u, R u⟫) {u : U} (h0 : ⟪u, R u⟫ = 0) : u = 0 := by
  by_contra hu
  exact (hRpos u hu).ne' h0

omit [CompleteSpace E] in
private lemma exists_coercive_const {M : E →L[ℝ] E} (hMpos : ∀ x ≠ 0, 0 < ⟪x, M x⟫) :
    ∃ c > 0, ∀ x : E, c * ‖x‖ ^ 2 ≤ ⟪x, M x⟫ := by
  by_cases htriv : ∀ x : E, x = 0
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    simp [htriv x]
  · push Not at htriv
    obtain ⟨x₀, hx₀⟩ := htriv
    have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨‖x₀‖⁻¹ • x₀, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hcont : ContinuousOn (fun x : E => ⟪x, M x⟫) (Metric.sphere (0 : E) 1) :=
      (continuous_id.inner M.continuous).continuousOn
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := hcomp.exists_isMinOn hne hcont
    have hxmin_ne : xmin ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hxmin_mem
      norm_num at hxmin_mem
    refine ⟨⟪xmin, M xmin⟫, hMpos xmin hxmin_ne, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hmin_le : ⟪xmin, M xmin⟫ ≤ ⟪‖x‖⁻¹ • x, M (‖x‖⁻¹ • x)⟫ := hxmin hu_mem
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hmin_le
      have hmul := mul_le_mul_of_nonneg_left hmin_le (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, M x⟫)) = ⟪x, M x⟫ := by
        field_simp [hnorm_pos.ne']
      rw [hcancel] at hmul
      linarith

omit [FiniteDimensional ℝ E] in
private lemma opNorm_le_of_self_adjoint_psd {M : E →L[ℝ] E}
    (hM : M.adjoint = M) (hMnn : ∀ x, 0 ≤ ⟪x, M x⟫)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : E, ⟪x, M x⟫ ≤ C * ‖x‖ ^ 2) :
    ‖M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound M hC (fun x => ?_)
  by_cases hMx : M x = 0
  · rw [hMx, norm_zero]; positivity
  · have hpos : ∀ t : ℝ, 0 ≤ ⟪x + t • M x, M (x + t • M x)⟫ := fun t => hMnn _
    have hcs : ‖M x‖ ^ 2 ≤ Real.sqrt (⟪x, M x⟫) * Real.sqrt (⟪M x, M (M x)⟫) := by
      have hquad : ∀ t : ℝ, 0 ≤ ⟪x, M x⟫ + 2 * t * ‖M x‖ ^ 2 + t ^ 2 * ⟪M x, M (M x)⟫ := by
        intro t
        have h := hpos t
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          conj_trivial] at h
        have h1 : ⟪x, M (M x)⟫ = ‖M x‖ ^ 2 := by
          rw [← inner_self_adjoint hM x (M x), real_inner_self_eq_norm_sq]
        have h2 : ⟪M x, M x⟫ = ‖M x‖ ^ 2 := real_inner_self_eq_norm_sq _
        rw [h1, h2] at h
        linarith
      have hdisc : (‖M x‖ ^ 2) ^ 2 ≤ ⟪x, M x⟫ * ⟪M x, M (M x)⟫ := by
        by_cases h0 : ⟪M x, M (M x)⟫ = 0
        · have h1 := hquad (-((⟪x, M x⟫ + 1) / (2 * ‖M x‖ ^ 2)))
          have hMx2 : (0 : ℝ) < ‖M x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hMx)
          rw [h0, mul_zero, add_zero] at h1
          have hsimp : 2 * -((⟪x, M x⟫ + 1) / (2 * ‖M x‖ ^ 2)) * ‖M x‖ ^ 2 = -(⟪x, M x⟫ + 1) := by
            field_simp [hMx2.ne']
          linarith
        · have h0pos : 0 < ⟪M x, M (M x)⟫ := lt_of_le_of_ne (hMnn (M x)) (Ne.symm h0)
          have h1 := hquad (-(‖M x‖ ^ 2 / ⟪M x, M (M x)⟫))
          have h2 : ⟪x, M x⟫ + 2 * -(‖M x‖ ^ 2 / ⟪M x, M (M x)⟫) * ‖M x‖ ^ 2 +
              (-(‖M x‖ ^ 2 / ⟪M x, M (M x)⟫)) ^ 2 * ⟪M x, M (M x)⟫ =
              ⟪x, M x⟫ - (‖M x‖ ^ 2) ^ 2 / ⟪M x, M (M x)⟫ := by
            field_simp [h0pos.ne']; ring
          rw [h2] at h1
          have h3 : (‖M x‖ ^ 2) ^ 2 / ⟪M x, M (M x)⟫ ≤ ⟪x, M x⟫ := by linarith
          exact (div_le_iff₀ h0pos).mp h3
      have hsq := Real.sqrt_le_sqrt hdisc
      rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (hMnn x)] at hsq
      exact hsq
    have h1 : ⟪x, M x⟫ ≤ C * ‖x‖ ^ 2 := hbound x
    have h2 : ⟪M x, M (M x)⟫ ≤ C * ‖M x‖ ^ 2 := hbound (M x)
    have h3 : Real.sqrt (⟪x, M x⟫) ≤ Real.sqrt C * ‖x‖ := by
      calc Real.sqrt (⟪x, M x⟫) ≤ Real.sqrt (C * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt C * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul hC _
        _ = Real.sqrt C * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    have h4 : Real.sqrt (⟪M x, M (M x)⟫) ≤ Real.sqrt C * ‖M x‖ := by
      calc Real.sqrt (⟪M x, M (M x)⟫) ≤ Real.sqrt (C * ‖M x‖ ^ 2) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt C * Real.sqrt (‖M x‖ ^ 2) := Real.sqrt_mul hC _
        _ = Real.sqrt C * ‖M x‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    have h5 : ‖M x‖ ^ 2 ≤ C * ‖x‖ * ‖M x‖ := by
      calc ‖M x‖ ^ 2 ≤ Real.sqrt (⟪x, M x⟫) * Real.sqrt (⟪M x, M (M x)⟫) := hcs
        _ ≤ (Real.sqrt C * ‖x‖) * (Real.sqrt C * ‖M x‖) :=
            mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt C * Real.sqrt C) * ‖x‖ * ‖M x‖ := by ring
        _ = C * ‖x‖ * ‖M x‖ := by rw [Real.mul_self_sqrt hC]
    have hMx_pos : 0 < ‖M x‖ := norm_pos_iff.mpr hMx
    nlinarith

omit [FiniteDimensional ℝ E] in
private lemma quad_bound_from_basis {M : E →L[ℝ] E}
    (hM : M.adjoint = M) (hMnn : ∀ x, 0 ≤ ⟪x, M x⟫)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {c : Fin (Module.finrank ℝ E) → ℝ} (hc : ∀ i, ⟪b i, M (b i)⟫ ≤ c i)
    (hcnn : ∀ i, 0 ≤ c i) (x : E) :
    ⟪x, M x⟫ ≤ (∑ i, c i) * ‖x‖ ^ 2 := by
  have hx_repr : x = ∑ i, ⟪b i, x⟫ • b i := (b.sum_repr' x).symm
  have hsym_ij : ∀ i j, ⟪b j, M (b i)⟫ = ⟪b i, M (b j)⟫ := fun i j => by
    rw [← inner_self_adjoint hM (b j) (b i), real_inner_comm]
  have habs_off : ∀ i j, |⟪b i, M (b j)⟫| ≤ Real.sqrt (c i) * Real.sqrt (c j) := by
    intro i j
    have hquad : ∀ t : ℝ, 0 ≤ ⟪b i, M (b i)⟫ + 2 * t * ⟪b i, M (b j)⟫ + t ^ 2 * ⟪b j, M (b j)⟫ := by
      intro t
      have h := hMnn (b i + t • b j)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        conj_trivial, hsym_ij i j] at h
      linarith
    have hdisc : ⟪b i, M (b j)⟫ ^ 2 ≤ ⟪b i, M (b i)⟫ * ⟪b j, M (b j)⟫ := by
      by_cases h0 : ⟪b j, M (b j)⟫ = 0
      · by_contra hlt
        push Not at hlt
        rw [h0, mul_zero] at hlt
        have hne : ⟪b i, M (b j)⟫ ≠ 0 := fun h => by rw [h] at hlt; norm_num at hlt
        have h1 := hquad (-((⟪b i, M (b i)⟫ + 1) / (2 * ⟪b i, M (b j)⟫)))
        rw [h0, mul_zero, add_zero] at h1
        have hsimp : 2 * -((⟪b i, M (b i)⟫ + 1) / (2 * ⟪b i, M (b j)⟫)) * ⟪b i, M (b j)⟫ =
            -(⟪b i, M (b i)⟫ + 1) := by field_simp [hne]
        linarith
      · have h0pos : 0 < ⟪b j, M (b j)⟫ := lt_of_le_of_ne (hMnn (b j)) (Ne.symm h0)
        have h1 := hquad (-(⟪b i, M (b j)⟫ / ⟪b j, M (b j)⟫))
        have h2 : ⟪b i, M (b i)⟫ + 2 * -(⟪b i, M (b j)⟫ / ⟪b j, M (b j)⟫) * ⟪b i, M (b j)⟫ +
            (-(⟪b i, M (b j)⟫ / ⟪b j, M (b j)⟫)) ^ 2 * ⟪b j, M (b j)⟫ =
            ⟪b i, M (b i)⟫ - ⟪b i, M (b j)⟫ ^ 2 / ⟪b j, M (b j)⟫ := by
          field_simp [h0pos.ne']; ring
        rw [h2] at h1
        exact (div_le_iff₀ h0pos).mp (by linarith)
    have hle : ⟪b i, M (b j)⟫ ^ 2 ≤ c i * c j :=
      hdisc.trans (mul_le_mul (hc i) (hc j) (hMnn (b j)) (hcnn i))
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hcnn i)] at hsq
    exact hsq
  have hexp : ⟪x, M x⟫ = ∑ i, ∑ j, ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b i, M (b j)⟫ := by
    conv_lhs => rw [hx_repr]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have h1 : ∑ i, ∑ j, ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b i, M (b j)⟫ ≤
      ∑ i, ∑ j, |⟪b i, x⟫| * Real.sqrt (c i) * (|⟪b j, x⟫| * Real.sqrt (c j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b i, M (b j)⟫
        ≤ |⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b i, M (b j)⟫| := le_abs_self _
      _ = |⟪b i, x⟫| * |⟪b j, x⟫| * |⟪b i, M (b j)⟫| := by rw [abs_mul, abs_mul]
      _ ≤ |⟪b i, x⟫| * |⟪b j, x⟫| * (Real.sqrt (c i) * Real.sqrt (c j)) :=
          mul_le_mul_of_nonneg_left (habs_off i j) (by positivity)
      _ = |⟪b i, x⟫| * Real.sqrt (c i) * (|⟪b j, x⟫| * Real.sqrt (c j)) := by ring
  have h2 : ∑ i, ∑ j, |⟪b i, x⟫| * Real.sqrt (c i) * (|⟪b j, x⟫| * Real.sqrt (c j)) =
      (∑ i, |⟪b i, x⟫| * Real.sqrt (c i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have h3 : (∑ i, |⟪b i, x⟫| * Real.sqrt (c i)) ^ 2 ≤
      (∑ i, |⟪b i, x⟫| ^ 2) * (∑ i, (Real.sqrt (c i)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ i, |⟪b i, x⟫| ^ 2 = ‖x‖ ^ 2 := by
    have hp := b.sum_sq_norm_inner_right x
    simpa only [Real.norm_eq_abs] using hp
  have h5 : ∑ i, (Real.sqrt (c i)) ^ 2 = ∑ i, c i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hcnn i)
  calc
    ∑ i, ∑ j, ⟪b i, x⟫ * ⟪b j, x⟫ * ⟪b i, M (b j)⟫
        ≤ (∑ i, |⟪b i, x⟫| * Real.sqrt (c i)) ^ 2 := by linarith [h1, h2]
    _ ≤ (∑ i, |⟪b i, x⟫| ^ 2) * (∑ i, (Real.sqrt (c i)) ^ 2) := h3
    _ = ‖x‖ ^ 2 * (∑ i, c i) := by rw [h4, h5]
    _ = (∑ i, c i) * ‖x‖ ^ 2 := mul_comm _ _

omit [CompleteSpace E] in
private lemma tendsto_clm_of_basis_entries {f : ℝ → E →L[ℝ] E}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (hlim : ∀ i j, ∃ L : ℝ, Tendsto (fun t => ⟪b i, f t (b j)⟫) atTop (𝓝 L)) :
    ∃ P : E →L[ℝ] E, Tendsto f atTop (𝓝 P) := by
  choose L hL using hlim
  let P_lin : E →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, (∑ j, L i j * ⟪b j, x⟫) • b i
      map_add' := fun x y => by
        simp only [inner_add_right, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  let P : E →L[ℝ] E := P_lin.toContinuousLinearMap
  refine ⟨P, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let n := Module.finrank ℝ E
  by_cases hn : n = 0
  · refine eventually_atTop.2 ⟨0, fun t _ => ?_⟩
    rw [dist_eq_norm]
    have hzero : f t - P = 0 := by
      ext x
      have hrepr := b.sum_repr' x
      have : IsEmpty (Fin n) := by rw [hn]; infer_instance
      have hx : x = 0 := by simpa using hrepr.symm
      simp [hx]
    simpa [hzero] using hε
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hδ : 0 < ε / (2 * (n : ℝ) ^ 2) := by positivity
    have hev : ∀ i j, ∀ᶠ t in atTop, |⟪b i, f t (b j)⟫ - L i j| < ε / (2 * (n : ℝ) ^ 2) :=
      fun i j => by
        simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hL i j) _ hδ
    have hall : ∀ᶠ t in atTop, ∀ i j, |⟪b i, f t (b j)⟫ - L i j| < ε / (2 * (n : ℝ) ^ 2) :=
      eventually_all.2 fun i => eventually_all.2 fun j => hev i j
    filter_upwards [hall] with t ht
    rw [dist_eq_norm]
    have hbound : ‖f t - P‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have hrepr : (f t - P) x = ∑ i, (∑ j, (⟪b i, f t (b j)⟫ - L i j) * ⟪b j, x⟫) • b i := by
        have hfx : f t x = ∑ i, (∑ j, ⟪b i, f t (b j)⟫ * ⟪b j, x⟫) • b i := by
          conv_lhs => rw [← b.sum_repr' (f t x)]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          conv_lhs => rw [← b.sum_repr' x]
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hPx : P x = ∑ i, (∑ j, L i j * ⟪b j, x⟫) • b i := rfl
        rw [sub_apply, hfx, hPx, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrepr]
      calc
        ‖∑ i, (∑ j, (⟪b i, f t (b j)⟫ - L i j) * ⟪b j, x⟫) • b i‖
            ≤ ∑ i, ‖(∑ j, (⟪b i, f t (b j)⟫ - L i j) * ⟪b j, x⟫) • b i‖ := norm_sum_le _ _
        _ = ∑ i, |∑ j, (⟪b i, f t (b j)⟫ - L i j) * ⟪b j, x⟫| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
        _ ≤ ∑ i, ∑ j, |⟪b i, f t (b j)⟫ - L i j| * |⟪b j, x⟫| := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc |∑ j, (⟪b i, f t (b j)⟫ - L i j) * ⟪b j, x⟫|
                ≤ ∑ j, |(⟪b i, f t (b j)⟫ - L i j) * ⟪b j, x⟫| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j, |⟪b i, f t (b j)⟫ - L i j| * |⟪b j, x⟫| :=
                  Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (ε / (2 * (n : ℝ) ^ 2)) * ‖x‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hbj : |⟪b j, x⟫| ≤ ‖x‖ := by
              calc |⟪b j, x⟫| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm (b j) x
                _ = ‖x‖ := by rw [b.orthonormal.1 j, one_mul]
            exact mul_le_mul (ht i j).le hbj (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * ((n : ℝ) * (ε / (2 * (n : ℝ) ^ 2) * ‖x‖)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ε / 2 * ‖x‖ := by
            field_simp [hn_pos.ne']
    linarith

end LinAlgHelpers

/-! ### Section 2: Inner-product integration by parts for `L¹` trajectories -/

section InnerIBP

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

private lemma intervalIntegral_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hk : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
      have heq : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
      rw [heq]
      exact IntervalIntegrable.sum s hs
    simp_rw [Finset.sum_insert hks]
    rw [intervalIntegral.integral_add hk hsum, ih hs]

/-- Inner-product integration by parts on `[0, T]` for a `C¹` self-adjoint operator family `P`
and an integral trajectory `ξ t = x + ∫ s in 0..t, v s` with `IntervalIntegrable v volume 0 T`. -/
private lemma inner_quad_ibp
    {P P' : ℝ → E →L[ℝ] E} {v : ℝ → E} {ξ : ℝ → E} {x : E} {T : ℝ} (hT : 0 ≤ T)
    (hPadj : ∀ s ∈ Icc 0 T, (P s).adjoint = P s)
    (hPderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt P (P' s) (Icc 0 T) s)
    (hP'cont : ContinuousOn P' (Icc 0 T))
    (hv : IntervalIntegrable v volume 0 T)
    (hξ : ∀ t ∈ Icc 0 T, ξ t = x + ∫ s in (0 : ℝ)..t, v s) :
    ⟪ξ T, P T (ξ T)⟫ - ⟪x, P 0 x⟫ =
      ∫ s in (0 : ℝ)..T, (⟪ξ s, P' s (ξ s)⟫ + 2 * ⟪v s, P s (ξ s)⟫) := by
  let b := stdOrthonormalBasis ℝ E
  have hPcont : ContinuousOn P (Icc 0 T) := fun s hs => (hPderiv s hs).continuousWithinAt
  have hξcont : ContinuousOn ξ (Icc 0 T) := by
    have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, v s) (Icc 0 T) := by
      have hv_uIcc : IntegrableOn v (uIcc 0 T) volume := by
        rw [uIcc_of_le hT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hv
      have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) (f := v)
        (μ := volume) hv_uIcc
      simpa only [uIcc_of_le hT] using h
    exact (continuousOn_const.add hprim).congr hξ
  have hcoord_ξ : ∀ (i : Fin (Module.finrank ℝ E)) {t : ℝ}, t ∈ Icc 0 T →
      ⟪b i, ξ t⟫ = ⟪b i, x⟫ + ∫ s in (0 : ℝ)..t, ⟪b i, v s⟫ := by
    intro i t ht
    rw [hξ t ht, inner_add_right]
    congr 1
    have hv_t : IntervalIntegrable v volume 0 t :=
      hv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hlin := ((innerSL ℝ (b i)).intervalIntegral_comp_comm hv_t).symm
    simpa only [innerSL_apply_apply] using hlin
  have hcoord_P : ∀ (i j : Fin (Module.finrank ℝ E)) {t : ℝ}, t ∈ Icc 0 T →
      ⟪b i, P t (b j)⟫ = ⟪b i, P 0 (b j)⟫ + ∫ s in (0 : ℝ)..t, ⟪b i, P' s (b j)⟫ := by
    intro i j t ht
    let φ : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j))
    have hderiv : ∀ s ∈ Ioo 0 t,
        HasDerivWithinAt (fun r => φ (P r)) (φ (P' s)) (Ioi s) s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hd1 : HasDerivWithinAt (fun r => φ (P r)) (φ (P' s)) (Icc 0 T) s :=
        φ.hasFDerivAt.comp_hasDerivWithinAt s (hPderiv s hsT)
      have hnhds : Icc 0 T ∈ 𝓝[Ioi s] s :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT (hs.2.trans_le ht.2))
          fun r hr => ⟨hs.1.le.trans hr.1.le, hr.2.le⟩
      exact hd1.mono_of_mem_nhdsWithin hnhds
    have hcont_φ : ContinuousOn (fun r => φ (P r)) (Icc 0 t) :=
      φ.continuous.comp_continuousOn (hPcont.mono (Icc_subset_Icc_right ht.2))
    have hint : IntervalIntegrable (fun s => φ (P' s)) volume 0 t :=
      (φ.continuous.comp_continuousOn
        (hP'cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont_φ hderiv hint
    have hval : ∀ M : E →L[ℝ] E, φ M = ⟪b i, M (b j)⟫ := fun _ => rfl
    simp only [hval] at hftc
    linarith
  have hv_coord : ∀ j, IntervalIntegrable (fun s => ⟪b j, v s⟫) volume 0 T := fun j =>
    ⟨(innerSL ℝ (b j)).integrable_comp hv.1, (innerSL ℝ (b j)).integrable_comp hv.2⟩
  have hP'_coord : ∀ i j,
      IntervalIntegrable (fun s => ⟪b i, P' s (b j)⟫) volume 0 T := fun i j => by
    have hc : ContinuousOn (fun s => ⟪b i, P' s (b j)⟫) (Icc 0 T) :=
      continuousOn_const.inner
        ((ContinuousLinearMap.apply ℝ E (b j)).continuous.comp_continuousOn hP'cont)
    exact hc.intervalIntegrable_of_Icc hT
  -- Step 1: Integral formula for `⟪b i, P t (ξ t)⟫` for each basis vector `b i`.
  have hPξ_coord : ∀ (i : Fin (Module.finrank ℝ E)) {t : ℝ}, t ∈ Icc 0 T →
      ⟪b i, P t (ξ t)⟫ = ⟪b i, P 0 x⟫ +
        ∫ s in (0 : ℝ)..t, (⟪b i, P' s (ξ s)⟫ + ⟪b i, P s (v s)⟫) := by
    intro i t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hterm : ∀ j, ⟪b i, P t (b j)⟫ * ⟪b j, ξ t⟫ =
        ⟪b i, P 0 (b j)⟫ * ⟪b j, x⟫ +
          ∫ s in (0 : ℝ)..t,
            (⟪b i, P' s (b j)⟫ * ⟪b j, ξ s⟫ + ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫) := by
      intro j
      have hP'j := (hP'_coord i j).mono_set hsub
      have hvj := (hv_coord j).mono_set hsub
      have hmul := MathlibExt.Analysis.ODE.Caratheodory.add_integral_mul_add_integral
        (⟪b i, P 0 (b j)⟫) (⟪b j, x⟫) hP'j hvj
      rw [← hcoord_P i j ht, ← hcoord_ξ j ht] at hmul
      rw [hmul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hsI : s ∈ Icc 0 T := by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1, hs.2.trans ht.2⟩
      rw [← hcoord_ξ j hsI, ← hcoord_P i j hsI]
    have hsum_lhs : ⟪b i, P t (ξ t)⟫ = ∑ j, ⟪b i, P t (b j)⟫ * ⟪b j, ξ t⟫ := by
      conv_lhs => rw [← b.sum_repr' (ξ t)]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_0 : ⟪b i, P 0 x⟫ = ∑ j, ⟪b i, P 0 (b j)⟫ * ⟪b j, x⟫ := by
      conv_lhs => rw [← b.sum_repr' x]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hInt_j : ∀ j, IntervalIntegrable
        (fun s => ⟪b i, P' s (b j)⟫ * ⟪b j, ξ s⟫ + ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫) volume 0 t := by
      intro j
      have h1 : IntervalIntegrable (fun s => ⟪b i, P' s (b j)⟫ * ⟪b j, ξ s⟫) volume 0 t := by
        have hc1 : ContinuousOn (fun s => ⟪b i, P' s (b j)⟫) (Icc 0 t) :=
          continuousOn_const.inner
            ((ContinuousLinearMap.apply ℝ E (b j)).continuous.comp_continuousOn
              (hP'cont.mono (Icc_subset_Icc_right ht.2)))
        have hc2 : ContinuousOn (fun s => ⟪b j, ξ s⟫) (Icc 0 t) :=
          continuousOn_const.inner (hξcont.mono (Icc_subset_Icc_right ht.2))
        exact (hc1.mul hc2).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun s => ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫) volume 0 t := by
        have hc : ContinuousOn (fun s => ⟪b i, P s (b j)⟫) (uIcc 0 t) := by
          rw [uIcc_of_le ht.1]
          exact continuousOn_const.inner
            ((ContinuousLinearMap.apply ℝ E (b j)).continuous.comp_continuousOn
              (hPcont.mono (Icc_subset_Icc_right ht.2)))
        exact ((hv_coord j).mono_set hsub).continuousOn_mul hc
      exact h1.add h2
    rw [hsum_lhs, hsum_0]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← intervalIntegral_sum_real Finset.univ (fun j _ => hInt_j j)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [← b.sum_repr' (ξ s)]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    · conv_rhs => rw [← b.sum_repr' (v s)]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 2: Apply `add_integral_mul_add_integral` to `⟪b i, ξ t⟫` and `⟪b i, P t (ξ t)⟫` and sum.
  have hInt_Pξ : ∀ i, IntervalIntegrable
      (fun s => ⟪b i, P' s (ξ s)⟫ + ⟪b i, P s (v s)⟫) volume 0 T := by
    intro i
    have h1 : IntervalIntegrable (fun s => ⟪b i, P' s (ξ s)⟫) volume 0 T := by
      have hc : ContinuousOn (fun s => ⟪b i, P' s (ξ s)⟫) (Icc 0 T) :=
        continuousOn_const.inner (hP'cont.clm_apply hξcont)
      exact hc.intervalIntegrable_of_Icc hT
    have h2 : IntervalIntegrable (fun s => ⟪b i, P s (v s)⟫) volume 0 T := by
      have hrew : (fun s => ⟪b i, P s (v s)⟫) =
          (fun s => ∑ j, ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫) := by
        ext s
        conv_lhs => rw [← b.sum_repr' (v s)]
        simp only [map_sum, map_smul, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun j _ => by ring
      have heq : (fun s => ∑ j, ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫) =
          ∑ j, fun s => ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫ := by ext s; simp
      rw [hrew, heq]
      exact IntervalIntegrable.sum (s := Finset.univ)
        (f := fun j s => ⟪b i, P s (b j)⟫ * ⟪b j, v s⟫) fun j _ => by
          have hc : ContinuousOn (fun s => ⟪b i, P s (b j)⟫) (uIcc 0 T) := by
            rw [uIcc_of_le hT]
            exact continuousOn_const.inner
              ((ContinuousLinearMap.apply ℝ E (b j)).continuous.comp_continuousOn hPcont)
          exact (hv_coord j).continuousOn_mul hc
    exact h1.add h2
  have hterm2 : ∀ i, ⟪b i, ξ T⟫ * ⟪b i, P T (ξ T)⟫ =
      ⟪b i, x⟫ * ⟪b i, P 0 x⟫ +
        ∫ s in (0 : ℝ)..T,
          (⟪b i, v s⟫ * ⟪b i, P s (ξ s)⟫ +
            ⟪b i, ξ s⟫ * (⟪b i, P' s (ξ s)⟫ + ⟪b i, P s (v s)⟫)) := by
    intro i
    have hmul := MathlibExt.Analysis.ODE.Caratheodory.add_integral_mul_add_integral
      (⟪b i, x⟫) (⟪b i, P 0 x⟫) (hv_coord i) (hInt_Pξ i)
    rw [← hcoord_ξ i ⟨hT, le_rfl⟩, ← hPξ_coord i ⟨hT, le_rfl⟩] at hmul
    rw [hmul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    rw [← hcoord_ξ i hs, ← hPξ_coord i hs]
  have hInt_final : ∀ i, IntervalIntegrable
      (fun s => ⟪b i, v s⟫ * ⟪b i, P s (ξ s)⟫ +
        ⟪b i, ξ s⟫ * (⟪b i, P' s (ξ s)⟫ + ⟪b i, P s (v s)⟫)) volume 0 T := by
    intro i
    have h1 : IntervalIntegrable (fun s => ⟪b i, v s⟫ * ⟪b i, P s (ξ s)⟫) volume 0 T := by
      have hc : ContinuousOn (fun s => ⟪b i, P s (ξ s)⟫) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        exact continuousOn_const.inner (hPcont.clm_apply hξcont)
      exact (hv_coord i).mul_continuousOn hc
    have h2 : IntervalIntegrable
        (fun s => ⟪b i, ξ s⟫ * (⟪b i, P' s (ξ s)⟫ + ⟪b i, P s (v s)⟫)) volume 0 T := by
      have hc : ContinuousOn (fun s => ⟪b i, ξ s⟫) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        exact continuousOn_const.inner hξcont
      exact (hInt_Pξ i).continuousOn_mul hc
    exact h1.add h2
  have hinner_sum : ∀ u w : E, ⟪u, w⟫ = ∑ i, ⟪b i, u⟫ * ⟪b i, w⟫ := fun u w => by
    calc ⟪u, w⟫ = ⟪∑ i, ⟪b i, u⟫ • b i, w⟫ := by rw [b.sum_repr' u]
      _ = ∑ i, ⟪b i, u⟫ * ⟪b i, w⟫ := by simp only [sum_inner, real_inner_smul_left]
  rw [hinner_sum (ξ T) (P T (ξ T)), hinner_sum x (P 0 x)]
  simp_rw [hterm2]
  rw [Finset.sum_add_distrib, add_sub_cancel_left,
    ← intervalIntegral_sum_real Finset.univ (fun i _ => hInt_final i)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hT] at hs
  have hsum_v : ∑ i, ⟪b i, v s⟫ * ⟪b i, P s (ξ s)⟫ = ⟪v s, P s (ξ s)⟫ :=
    (hinner_sum (v s) (P s (ξ s))).symm
  have hsum_ξ1 : ∑ i, ⟪b i, ξ s⟫ * ⟪b i, P' s (ξ s)⟫ = ⟪ξ s, P' s (ξ s)⟫ :=
    (hinner_sum (ξ s) (P' s (ξ s))).symm
  have hsum_ξ2 : ∑ i, ⟪b i, ξ s⟫ * ⟪b i, P s (v s)⟫ = ⟪ξ s, P s (v s)⟫ :=
    (hinner_sum (ξ s) (P s (v s))).symm
  have hsym : ⟪ξ s, P s (v s)⟫ = ⟪v s, P s (ξ s)⟫ := by
    rw [← inner_self_adjoint (hPadj s hs), real_inner_comm]
  calc
    ∑ i, (⟪b i, v s⟫ * ⟪b i, P s (ξ s)⟫ +
        ⟪b i, ξ s⟫ * (⟪b i, P' s (ξ s)⟫ + ⟪b i, P s (v s)⟫))
        = (∑ i, ⟪b i, v s⟫ * ⟪b i, P s (ξ s)⟫) +
          (∑ i, ⟪b i, ξ s⟫ * ⟪b i, P' s (ξ s)⟫) +
          (∑ i, ⟪b i, ξ s⟫ * ⟪b i, P s (v s)⟫) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; ring
    _ = ⟪v s, P s (ξ s)⟫ + ⟪ξ s, P' s (ξ s)⟫ + ⟪ξ s, P s (v s)⟫ := by
          rw [hsum_v, hsum_ξ1, hsum_ξ2]
    _ = ⟪ξ s, P' s (ξ s)⟫ + 2 * ⟪v s, P s (ξ s)⟫ := by
          rw [hsym]; ring

end InnerIBP

/-! ### Section 3: Pointwise completion of the square for the Riccati equation -/

section CompletionOfSquare

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
/-- Pointwise completion of the square: if `P' = P B R⁻¹ B* P - P A - A* P - Q` and `P* = P`,
then `⟪u, R u⟫ + ⟪ξ, Q ξ⟫ + ⟪ξ, P' ξ⟫ + 2 ⟪A ξ + B u, P ξ⟫ = ⟪w, R w⟫` where
`w = u + R⁻¹ B* P ξ`. -/
private lemma riccati_complete_square
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (R Rinv : U →L[ℝ] U)
    (hR : R.adjoint = R)
    (hRright : R.comp Rinv = ContinuousLinearMap.id ℝ U)
    {P : E →L[ℝ] E} (hP : P.adjoint = P) (u : U) (ξ : E) :
    let P' : E →L[ℝ] E :=
      P.comp (B.comp (Rinv.comp (B.adjoint.comp P))) - P.comp A - A.adjoint.comp P - Q
    let w : U := u + Rinv (B.adjoint (P ξ))
    ⟪u, R u⟫ + ⟪ξ, Q ξ⟫ + ⟪ξ, P' ξ⟫ + 2 * ⟪A ξ + B u, P ξ⟫ = ⟪w, R w⟫ := by
  intro P' w
  have hRRinv : ∀ v : U, R (Rinv v) = v := fun v => by
    have := congrArg (fun L : U →L[ℝ] U => L v) hRright
    simpa using this
  have hP'_app : ⟪ξ, P' ξ⟫ =
      ⟪B.adjoint (P ξ), Rinv (B.adjoint (P ξ))⟫ - 2 * ⟪A ξ, P ξ⟫ - ⟪ξ, Q ξ⟫ := by
    have h1 : ⟪ξ, P (B (Rinv (B.adjoint (P ξ))))⟫ = ⟪B.adjoint (P ξ), Rinv (B.adjoint (P ξ))⟫ := by
      rw [← inner_self_adjoint hP, ← ContinuousLinearMap.adjoint_inner_left B]
    have h2 : ⟪ξ, P (A ξ)⟫ = ⟪A ξ, P ξ⟫ := by
      rw [← inner_self_adjoint hP, real_inner_comm]
    have h3 : ⟪ξ, A.adjoint (P ξ)⟫ = ⟪A ξ, P ξ⟫ :=
      ContinuousLinearMap.adjoint_inner_right A ξ (P ξ)
    simp only [P', sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
    rw [h1, h2, h3]
    ring
  have hBu : ⟪B u, P ξ⟫ = ⟪u, B.adjoint (P ξ)⟫ :=
    (ContinuousLinearMap.adjoint_inner_right B u (P ξ)).symm
  have hw_exp : ⟪w, R w⟫ =
      ⟪u, R u⟫ + 2 * ⟪u, B.adjoint (P ξ)⟫ + ⟪B.adjoint (P ξ), Rinv (B.adjoint (P ξ))⟫ := by
    simp only [w, map_add, inner_add_left, inner_add_right, hRRinv]
    have hcross : ⟪Rinv (B.adjoint (P ξ)), R u⟫ = ⟪u, B.adjoint (P ξ)⟫ := by
      rw [← inner_self_adjoint hR, hRRinv, real_inner_comm]
    have hself : ⟪Rinv (B.adjoint (P ξ)), B.adjoint (P ξ)⟫ =
        ⟪B.adjoint (P ξ), Rinv (B.adjoint (P ξ))⟫ := real_inner_comm _ _
    rw [hcross, hself]
    ring
  rw [hP'_app, hw_exp, inner_add_left, hBu]
  ring

end CompletionOfSquare

/-! ### Section 4: Riccati vector field properties and maximal flow -/

section RiccatiFlow

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
private lemma riccatiField_adjoint
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (R Rinv : U →L[ℝ] U)
    (hQ : Q.adjoint = Q) (hR : R.adjoint = R)
    (hRleft : Rinv.comp R = ContinuousLinearMap.id ℝ U) (P : E →L[ℝ] E) :
    (-(P.comp (B.comp (Rinv.comp (B.adjoint.comp P)))) + P.comp A + A.adjoint.comp P + Q).adjoint =
      -(P.adjoint.comp (B.comp (Rinv.comp (B.adjoint.comp P.adjoint)))) +
        P.adjoint.comp A + A.adjoint.comp P.adjoint + Q := by
  have hRinv : Rinv.adjoint = Rinv := adjoint_inv_of_self_adjoint hR hRleft
  simp only [map_add, map_neg, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hQ, hRinv]
  ext x
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
private lemma riccatiField_lipschitzOn_closedBall
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (Rinv : U →L[ℝ] U) (M : ℝ) (hM : 0 ≤ M) :
    let f : (E →L[ℝ] E) → (E →L[ℝ] E) := fun P =>
      -(P.comp (B.comp (Rinv.comp (B.adjoint.comp P)))) + P.comp A + A.adjoint.comp P + Q
    let S : E →L[ℝ] E := B.comp (Rinv.comp B.adjoint)
    let K : ℝ≥0 := ⟨2 * ‖S‖ * M + ‖A‖ + ‖A.adjoint‖, by positivity⟩
    LipschitzOnWith K f (Metric.closedBall 0 M) := by
  intro f S K
  refine LipschitzOnWith.of_dist_le_mul fun P hP P' hP' => ?_
  have hPn : ‖P‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hP
  have hP'n : ‖P'‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hP'
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : f P - f P' =
      -((P - P').comp (S.comp P)) - P'.comp (S.comp (P - P')) +
        (P - P').comp A + A.adjoint.comp (P - P') := by
    ext x
    simp only [f, S, sub_apply, add_apply,
      neg_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hdiff]
  have h1 : ‖-((P - P').comp (S.comp P))‖ ≤ ‖S‖ * M * ‖P - P'‖ := by
    rw [norm_neg]
    calc ‖(P - P').comp (S.comp P)‖
        ≤ ‖P - P'‖ * ‖S.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P - P'‖ * (‖S‖ * ‖P‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖P - P'‖ * (‖S‖ * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPn (norm_nonneg _)) (norm_nonneg _)
      _ = ‖S‖ * M * ‖P - P'‖ := by ring
  have h2 : ‖P'.comp (S.comp (P - P'))‖ ≤ ‖S‖ * M * ‖P - P'‖ := by
    calc ‖P'.comp (S.comp (P - P'))‖
        ≤ ‖P'‖ * ‖S.comp (P - P')‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P'‖ * (‖S‖ * ‖P - P'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ M * (‖S‖ * ‖P - P'‖) :=
          mul_le_mul_of_nonneg_right hP'n (by positivity)
      _ = ‖S‖ * M * ‖P - P'‖ := by ring
  have h3 : ‖(P - P').comp A‖ ≤ ‖A‖ * ‖P - P'‖ := by
    calc ‖(P - P').comp A‖ ≤ ‖P - P'‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖A‖ * ‖P - P'‖ := by ring
  have h4 : ‖A.adjoint.comp (P - P')‖ ≤ ‖A.adjoint‖ * ‖P - P'‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have htri : ‖-((P - P').comp (S.comp P)) - P'.comp (S.comp (P - P')) +
      (P - P').comp A + A.adjoint.comp (P - P')‖ ≤
      ‖-((P - P').comp (S.comp P))‖ + ‖P'.comp (S.comp (P - P'))‖ +
        ‖(P - P').comp A‖ + ‖A.adjoint.comp (P - P')‖ := by
    calc _ ≤ ‖-((P - P').comp (S.comp P)) - P'.comp (S.comp (P - P')) + (P - P').comp A‖ +
            ‖A.adjoint.comp (P - P')‖ := norm_add_le _ _
      _ ≤ ‖-((P - P').comp (S.comp P)) - P'.comp (S.comp (P - P'))‖ + ‖(P - P').comp A‖ +
            ‖A.adjoint.comp (P - P')‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  change _ ≤ (2 * ‖S‖ * M + ‖A‖ + ‖A.adjoint‖) * ‖P - P'‖
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
private lemma continuous_riccatiField
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (Rinv : U →L[ℝ] U) :
    Continuous fun P : E →L[ℝ] E =>
      -(P.comp (B.comp (Rinv.comp (B.adjoint.comp P)))) + P.comp A + A.adjoint.comp P + Q := by
  have h1 : Continuous fun P : E →L[ℝ] E =>
      -(P.comp (B.comp (Rinv.comp (B.adjoint.comp P)))) :=
    (continuous_id.clm_comp (continuous_const.clm_comp (continuous_const.clm_comp
      (continuous_const.clm_comp continuous_id)))).neg
  have h2 : Continuous fun P : E →L[ℝ] E => P.comp A := continuous_id.clm_comp continuous_const
  have h3 : Continuous fun P : E →L[ℝ] E => A.adjoint.comp P :=
    continuous_const.clm_comp continuous_id
  exact ((h1.add h2).add h3).add continuous_const

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
/-- Uniqueness of two solutions of the Riccati ODE on `[0, T]` starting at the same value. -/
private lemma riccati_unique_on_Icc
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (Rinv : U →L[ℝ] U)
    {f g : ℝ → E →L[ℝ] E} {T : ℝ}
    (hfcont : ContinuousOn f (Icc 0 T))
    (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f
      (-(f t).comp (B.comp (Rinv.comp (B.adjoint.comp (f t)))) +
        (f t).comp A + A.adjoint.comp (f t) + Q) (Ici t) t)
    (hgcont : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g
      (-(g t).comp (B.comp (Rinv.comp (B.adjoint.comp (g t)))) +
        (g t).comp A + A.adjoint.comp (g t) + Q) (Ici t) t)
    (h0 : f 0 = g 0) :
    EqOn f g (Icc 0 T) := by
  have hcomp : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := (hcomp.image_of_continuousOn hfcont).isBounded.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ := (hcomp.image_of_continuousOn hgcont).isBounded.subset_closedBall 0
  let M : ℝ := max (max M₁ M₂) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hlip := riccatiField_lipschitzOn_closedBall A B Q Rinv M hM
  refine ODE_solution_unique_of_mem_Icc_right (fun _ _ => hlip)
    hfcont hf' (fun t ht => ?_) hgcont hg' (fun t ht => ?_) h0
  · have hmem : f t ∈ Metric.closedBall 0 M₁ := hM₁ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    exact Metric.closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)) hmem
  · have hmem : g t ∈ Metric.closedBall 0 M₂ := hM₂ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    exact Metric.closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _)) hmem

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
/-- Existence of the closed-loop finite-horizon optimal trajectory on `[0, T]` for a continuous
operator curve `P_T : ℝ → E →L[ℝ] E`. -/
private lemma exists_finite_horizon_closed_loop
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Rinv : U →L[ℝ] U)
    {P_T : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T) (hPcont : ContinuousOn P_T (Icc 0 T)) (x : E) :
    ∃ ξ : ℝ → E, ξ 0 = x ∧ ContinuousOn ξ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt ξ ((A - B.comp (Rinv.comp (B.adjoint.comp (P_T t)))) (ξ t)) t := by
  let clamp : ℝ → ℝ := fun t => max 0 (min T t)
  have hclamp_mem : ∀ t, clamp t ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc 0 T, clamp t = t := fun t ht => by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let M : ℝ → E →L[ℝ] E := fun t =>
    A - B.comp (Rinv.comp (B.adjoint.comp (P_T (clamp t))))
  have hMcont : Continuous M := by
    have hPcl : Continuous (fun t => P_T (clamp t)) :=
      hPcont.comp_continuous hclamp_cont hclamp_mem
    exact continuous_const.sub (continuous_const.clm_comp (continuous_const.clm_comp
      (continuous_const.clm_comp hPcl)))
  have hcomp : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hcomp.image_of_continuousOn hMcont.continuousOn).isBounded.subset_closedBall 0
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hMbound : ∀ t, ‖M t‖ ≤ L := fun t => by
    have hcl_idem : clamp (clamp t) = clamp t := hclamp_eq (clamp t) (hclamp_mem t)
    have hmem : M t ∈ Metric.closedBall 0 C := by
      have hM_eq : M (clamp t) = M t := by simp only [M, hcl_idem]
      rw [← hM_eq]
      exact hC ⟨clamp t, hclamp_mem t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  let vf : ℝ → E → E := fun t y => M t y
  have hvf_cont : Continuous (Function.uncurry vf) :=
    (hMcont.comp continuous_fst).clm_apply continuous_snd
  have hvf_lip : ∀ t, LipschitzWith L (vf t) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((M t).le_opNorm (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right (hMbound t) (norm_nonneg _))
  obtain ⟨ξ, ⟨hξ0, hξderiv⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      vf 0 x L hvf_cont hvf_lip
  refine ⟨ξ, hξ0, (fun t _ => (hξderiv t).continuousAt.continuousWithinAt), fun t ht => ?_⟩
  have := hξderiv t
  simpa only [vf, M, hclamp_eq t ht] using this

end RiccatiFlow

/-- Asymptotic stability of the closed-loop system `ẋ = (A - B R⁻¹ B* P) x` when `Q > 0` and
`P > 0` solves the algebraic Riccati equation. -/
private lemma lqr_closed_loop_tendsto_zero
    {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (R Rinverse : U →L[ℝ] U)
    (P : E →L[ℝ] E)
    (hQpos : ∀ x ≠ 0, 0 < ⟪x, Q x⟫) (hQnonneg : ∀ x, 0 ≤ ⟪x, Q x⟫)
    (hR : R.adjoint = R) (hRnn : ∀ u, 0 ≤ ⟪u, R u⟫)
    (hRright : R.comp Rinverse = ContinuousLinearMap.id ℝ U)
    (hP_adj : P.adjoint = P) (hP_nonneg : ∀ x, 0 ≤ ⟪x, P x⟫) (hPpos : ∀ x ≠ 0, 0 < ⟪x, P x⟫)
    (hP_are : -(P.comp (B.comp (Rinverse.comp (B.adjoint.comp P)))) +
      P.comp A + A.adjoint.comp P + Q = 0)
    (ξ : ℝ → E)
    (hξderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt ξ ((A + B.comp (-(Rinverse.comp (B.adjoint.comp P)))) (ξ t)) (Ici 0) t) :
    Tendsto ξ atTop (𝓝 0) := by
  let F : E →L[ℝ] U := -(Rinverse.comp (B.adjoint.comp P))
  let closed : E →L[ℝ] E := A + B.comp F
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_coercive_const hPpos
  obtain ⟨cQ, hcQ_pos, hcQ⟩ := exists_coercive_const hQpos
  let V : ℝ → ℝ := fun t => ⟪ξ t, P (ξ t)⟫
  let g : ℝ → ℝ := fun t => ⟪F (ξ t), R (F (ξ t))⟫ + ⟪ξ t, Q (ξ t)⟫
  have hξcont : ContinuousOn ξ (Ici (0 : ℝ)) := fun t ht => (hξderiv t ht).continuousWithinAt
  have hVderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (-g t) (Ici 0) t := by
    intro t ht
    have h1 := (hξderiv t ht).inner ℝ (P.hasFDerivAt.comp_hasDerivWithinAt t (hξderiv t ht))
    have hval : ⟪ξ t, P (closed (ξ t))⟫ + ⟪closed (ξ t), P (ξ t)⟫ = -g t := by
      have hsym : ⟪ξ t, P (closed (ξ t))⟫ = ⟪closed (ξ t), P (ξ t)⟫ := by
        rw [← inner_self_adjoint hP_adj, real_inner_comm]
      have hsq := riccati_complete_square A B Q R Rinverse hR hRright hP_adj (F (ξ t)) (ξ t)
      dsimp only at hsq
      have hzero_are : P.comp (B.comp (Rinverse.comp (B.adjoint.comp P))) -
          P.comp A - A.adjoint.comp P - Q = 0 := by
        have := congrArg Neg.neg hP_are
        rw [neg_zero] at this
        rw [← this]
        ext y
        simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply]
        abel
      rw [hzero_are] at hsq
      have hFw : F (ξ t) + Rinverse (B.adjoint (P (ξ t))) = 0 := by simp [F]
      have hcl : A (ξ t) + B (F (ξ t)) = closed (ξ t) := rfl
      rw [hFw, hcl, map_zero, inner_zero_right, zero_apply, inner_zero_right, add_zero] at hsq
      simp only [g]
      linarith
    dsimp only [closed, F] at hval
    simpa only [V, Function.comp_apply, hval] using h1
  have hV_ftc : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, g s = V 0 - V t := by
    intro t ht
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((F.continuous.comp_continuousOn (hξcont.mono Icc_subset_Ici_self)).inner
        ((R.continuous.comp F.continuous).comp_continuousOn
          (hξcont.mono Icc_subset_Ici_self))).add
        ((hξcont.mono Icc_subset_Ici_self).inner
          (Q.continuous.comp_continuousOn (hξcont.mono Icc_subset_Ici_self)))
    have hV_cont : ContinuousOn V (Icc 0 t) :=
      (hξcont.mono Icc_subset_Ici_self).inner
        (P.continuous.comp_continuousOn (hξcont.mono Icc_subset_Ici_self))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hV_cont
      (fun s hs => (hVderiv s hs.1.le).mono (Ioi_subset_Ici hs.1.le))
      (hg_cont.neg.intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hV_anti : AntitoneOn V (Ici (0 : ℝ)) := by
    intro s hs t ht hst
    have h1 := hV_ftc s hs
    have h2 := hV_ftc t ht
    have hg_c : ContinuousOn g (Icc 0 t) :=
      ((F.continuous.comp_continuousOn (hξcont.mono Icc_subset_Ici_self)).inner
        ((R.continuous.comp F.continuous).comp_continuousOn
          (hξcont.mono Icc_subset_Ici_self))).add
        ((hξcont.mono Icc_subset_Ici_self).inner
          (Q.continuous.comp_continuousOn (hξcont.mono Icc_subset_Ici_self)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hg_c.mono (Icc_subset_Icc_right hst)).intervalIntegrable_of_Icc (μ := volume) hs)
      ((hg_c.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc (μ := volume) hst)
    have hnn_st : 0 ≤ ∫ r in s..t, g r :=
      intervalIntegral.integral_nonneg hst fun r _ => add_nonneg (hRnn _) (hQnonneg _)
    linarith
  have hV_bdd : BddBelow (V '' Ici (0 : ℝ)) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact hP_nonneg _⟩
  let L : ℝ := sInf (V '' Ici (0 : ℝ))
  have hV_lim : Tendsto V atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hne : (V '' Ici (0 : ℝ)).Nonempty := ⟨V 0, 0, le_rfl, rfl⟩
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine eventually_atTop.2 ⟨t₀, fun t ht => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : V t ≤ V t₀ := hV_anti ht₀ (ht₀.trans ht) ht
    have h2 : L ≤ V t := csInf_le hV_bdd ⟨t, ht₀.trans ht, rfl⟩
    constructor <;> linarith
  have hint_lim : Tendsto (fun t => ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 (V 0 - L)) :=
    (tendsto_const_nhds.sub hV_lim).congr'
      (eventually_atTop.2 ⟨0, fun t ht => (hV_ftc t ht).symm⟩)
  let Mξ : ℝ := Real.sqrt (V 0 / cP)
  have hξ_bound : ∀ t ∈ Ici (0 : ℝ), ‖ξ t‖ ≤ Mξ := by
    intro t ht
    have h1 : cP * ‖ξ t‖ ^ 2 ≤ V 0 := (hcP (ξ t)).trans (hV_anti le_rfl ht ht)
    have h2 : ‖ξ t‖ ^ 2 ≤ V 0 / cP := (le_div_iff₀ hcP_pos).mpr (by linarith)
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _)] at h3
  have hξ_lip : LipschitzOnWith ⟨‖closed‖ * Mξ, by positivity⟩ ξ (Ici (0 : ℝ)) := by
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => hξderiv t ht) (fun t ht => ?_)
    change ‖closed (ξ t)‖ ≤ ‖closed‖ * Mξ
    exact (closed.le_opNorm (ξ t)).trans
      (mul_le_mul_of_nonneg_left (hξ_bound t ht) (norm_nonneg _))
  have hg_uc : UniformContinuousOn g (Ici (0 : ℝ)) := by
    have hξ_uc : UniformContinuousOn ξ (Ici (0 : ℝ)) := hξ_lip.uniformContinuousOn
    let K_M : Set E := Metric.closedBall 0 Mξ
    have hK_comp : IsCompact K_M := isCompact_closedBall 0 Mξ
    let q : E → ℝ := fun y => ⟪F y, R (F y)⟫ + ⟪y, Q y⟫
    have hq_uc : UniformContinuousOn q K_M :=
      hK_comp.uniformContinuousOn_of_continuous
        (((F.continuous.inner (R.continuous.comp F.continuous)).add
          (continuous_id.inner Q.continuous)).continuousOn)
    exact hq_uc.comp hξ_uc (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hξ_bound t ht)
  have hg_zero : Tendsto g atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto hg_uc hint_lim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < cQ * ε ^ 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hg_zero (cQ * ε ^ 2) hε2] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (hRnn _) (hQnonneg _))] at ht
  rw [dist_zero_right]
  have h1 : cQ * ‖ξ t‖ ^ 2 < cQ * ε ^ 2 := by
    calc cQ * ‖ξ t‖ ^ 2 ≤ ⟪ξ t, Q (ξ t)⟫ := hcQ (ξ t)
      _ ≤ g t := le_add_of_nonneg_left (hRnn _)
      _ < cQ * ε ^ 2 := ht
  have h2 : ‖ξ t‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ hcQ_pos).mp h1
  nlinarith [norm_nonneg (ξ t)]

/-! ### Section 5: Main theorem `continuous_lqr_infinite_horizon` -/

/-- **The infinite-horizon linear-quadratic regulator.** For a controllable linear system
`ẋ = A x + B u` with self-adjoint cost operators `Q ≥ 0` and `R > 0`, the Riccati flow
from zero is globally defined on the nonnegative ray, increases in the quadratic-form
order, and converges to a self-adjoint positive semidefinite solution `P` of the algebraic
Riccati equation. From each initial state `x`, the least cost is `⟪x, P x⟫`. It is attained
by the feedback `u = -R⁻¹ B* P ξ`, where `ξ` is the corresponding state trajectory. Any
minimizing control agrees with the optimal control almost everywhere. If `Q > 0`, then
`P > 0` and every closed-loop trajectory tends to zero.

The cost is the nonnegative extended integral, so it may be infinite. Admissible states
are continuous and satisfy the integral equation with a locally integrable control.
The explicit two-sided inverse of `R` avoids a totalized inverse in the statement.

Source: Eduardo D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf),
2nd ed. (1998), §8.4, (8.53)–(8.55), pp. 380–381, Lemma 8.4.1, pp. 381–382, and
Theorem 41, p. 384. The admissible class here is locally integrable rather than locally
essentially bounded. For finite cost, positivity of `R` gives local square integrability,
allowing the finite-horizon lower bound to extend by truncation of the input. -/
public theorem continuous_lqr_infinite_horizon
    {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (Q : E →L[ℝ] E) (R Rinverse : U →L[ℝ] U)
    (hQ : Q.adjoint = Q) (hQnonneg : ∀ x, 0 ≤ ⟪x, Q x⟫)
    (hR : R.adjoint = R) (hRpos : ∀ u ≠ 0, 0 < ⟪u, R u⟫)
    (hRleft : Rinverse.comp R = ContinuousLinearMap.id ℝ U)
    (hRright : R.comp Rinverse = ContinuousLinearMap.id ℝ U)
    (hctrl : MathlibExt.Analysis.Control.IsControllableOn A B 1) :
    let riccatiField := fun P : E →L[ℝ] E =>
      -(P.comp (B.comp (Rinverse.comp (B.adjoint.comp P)))) + P.comp A + A.adjoint.comp P + Q
    let isRiccati := fun flow : ℝ → E →L[ℝ] E =>
      flow 0 = 0 ∧ ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt flow (riccatiField (flow t)) (Ici 0) t
    let admissible := fun (x : E) (u : ℝ → U) (ξ : ℝ → E) =>
      LocallyIntegrableOn u (Ici (0 : ℝ)) volume ∧ ContinuousOn ξ (Ici (0 : ℝ)) ∧
      ∀ t ∈ Ici (0 : ℝ), ξ t = x + ∫ s in (0 : ℝ)..t, A (ξ s) + B (u s)
    let cost := fun (u : ℝ → U) (ξ : ℝ → E) =>
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (⟪u t, R (u t)⟫ + ⟪ξ t, Q (ξ t)⟫) ∂volume
    ∃ (flow : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E),
      isRiccati flow ∧
      (∀ other, isRiccati other → EqOn other flow (Ici (0 : ℝ))) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ x, ⟪x, flow s x⟫ ≤ ⟪x, flow t x⟫) ∧
      Tendsto flow atTop (𝓝 P) ∧ P.adjoint = P ∧ (∀ x, 0 ≤ ⟪x, P x⟫) ∧
      riccatiField P = 0 ∧
      let F := -(Rinverse.comp (B.adjoint.comp P))
      let closed := A + B.comp F
      (∀ x, IsLeast {z : ℝ≥0∞ | ∃ u ξ, admissible x u ξ ∧ cost u ξ = z}
          (ENNReal.ofReal ⟪x, P x⟫) ∧
        ∃ ξopt : ℝ → E,
          admissible x (F ∘ ξopt) ξopt ∧ cost (F ∘ ξopt) ξopt = ENNReal.ofReal ⟪x, P x⟫ ∧
          (∀ u ξ, admissible x u ξ → cost u ξ = ENNReal.ofReal ⟪x, P x⟫ →
            ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t = F (ξopt t))) ∧
      ((∀ x ≠ 0, 0 < ⟪x, Q x⟫) →
        (∀ x ≠ 0, 0 < ⟪x, P x⟫) ∧
        ∀ ξ : ℝ → E, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ξ (closed (ξ t)) (Ici 0) t) →
          Tendsto ξ atTop (𝓝 0)) := by
  intro riccatiField isRiccati admissible cost
  have hRnn : ∀ u, 0 ≤ ⟪u, R u⟫ := inner_pos_of_nonneg hRpos
  -- Step 1: Maximal solution of the Riccati ODE from `(0, 0)` on an open interval `I ∋ 0`.
  have hcont_f : Continuous riccatiField := continuous_riccatiField A B Q Rinverse
  have hlocal_lip : ∀ p ∈ (Set.univ : Set (ℝ × (E →L[ℝ] E))), ∃ C : ℝ≥0, ∃ s ∈ 𝓝 p,
      ∀ t : ℝ, ∀ P₁ P₂ : E →L[ℝ] E, (t, P₁) ∈ s ∩ Set.univ → (t, P₂) ∈ s ∩ Set.univ →
        dist (riccatiField P₁) (riccatiField P₂) ≤ C * dist P₁ P₂ := by
    intro p _
    let M : ℝ := ‖p.2‖ + 1
    have hM : 0 ≤ M := by positivity
    let S : E →L[ℝ] E := B.comp (Rinverse.comp B.adjoint)
    let K : ℝ≥0 := ⟨2 * ‖S‖ * M + ‖A‖ + ‖A.adjoint‖, by positivity⟩
    have hlip : LipschitzOnWith K riccatiField (Metric.closedBall 0 M) :=
      riccatiField_lipschitzOn_closedBall A B Q Rinverse M hM
    refine ⟨K, Set.univ ×ˢ Metric.closedBall 0 M, ?_, fun t P₁ P₂ h₁ h₂ => ?_⟩
    · refine prod_mem_nhds univ_mem ?_
      exact Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right]; linarith)
    · exact hlip.dist_le_mul P₁ h₁.1.2 P₂ h₂.1.2
  obtain ⟨I, flow, hflow0, hIopen, h0I, hIconv, hflow_deriv, hflow_exit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      Set.univ (fun p => riccatiField p.2) 0 0 isOpen_univ trivial
      (hcont_f.comp continuous_snd).continuousOn hlocal_lip
  -- Step 2: Symmetry `flow(t)* = flow(t)` for all `t ∈ I` with `0 ≤ t`.
  have hflow_adj : ∀ t ∈ I, 0 ≤ t → (flow t).adjoint = flow t := by
    intro T hTI hT0
    have hIcc : Icc 0 T ⊆ I := hIconv 0 h0I T hTI
    have hcont : ContinuousOn flow (Icc 0 T) := fun s hs =>
      (hflow_deriv s (hIcc hs)).2.continuousAt.continuousWithinAt
    have hadj_cont : ContinuousOn (fun s => (flow s).adjoint) (Icc 0 T) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_continuousOn hcont
    have hadj_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun r => (flow r).adjoint)
        (riccatiField (flow s).adjoint) (Ici s) s := by
      intro s hs
      have hsI : s ∈ I := hIcc ⟨hs.1, hs.2.le⟩
      have hd :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).hasFDerivAt.comp_hasDerivAt
          s (hflow_deriv s hsI).2
      change HasDerivAt (fun r => (flow r).adjoint) ((riccatiField (flow s)).adjoint) s at hd
      dsimp only [riccatiField] at hd ⊢
      rw [riccatiField_adjoint A B Q R Rinverse hQ hR hRleft] at hd
      exact hd.hasDerivWithinAt
    have heq := riccati_unique_on_Icc A B Q Rinverse hadj_cont hadj_deriv hcont
      (fun s hs => (hflow_deriv s (hIcc ⟨hs.1, hs.2.le⟩)).2.hasDerivWithinAt)
      (by simp [hflow0])
    exact heq ⟨hT0, le_rfl⟩
  -- Step 3: Finite-horizon LQR completion-of-the-square identity on `[0, T]` for `T ∈ I, T ≥ 0`.
  have hfin_id : ∀ {T : ℝ}, T ∈ I → 0 ≤ T → ∀ {x : E} {u : ℝ → U} {ξ : ℝ → E},
      IntervalIntegrable u volume 0 T →
      IntervalIntegrable (fun s => ⟪u s, R (u s)⟫) volume 0 T →
      ContinuousOn ξ (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ξ t = x + ∫ s in (0 : ℝ)..t, A (ξ s) + B (u s)) →
      ∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) =
        ⟪x, flow T x⟫ + ∫ s in (0 : ℝ)..T,
          ⟪u s + Rinverse (B.adjoint (flow (T - s) (ξ s))),
            R (u s + Rinverse (B.adjoint (flow (T - s) (ξ s))))⟫ := by
    intro T hTI hT0 x u ξ hu huR hξcont hξ
    have hIcc : Icc 0 T ⊆ I := hIconv 0 h0I T hTI
    let P_T : ℝ → E →L[ℝ] E := fun s => flow (T - s)
    let P'_T : ℝ → E →L[ℝ] E := fun s => -riccatiField (flow (T - s))
    have hflow_c : ContinuousOn flow (Icc 0 T) := fun s hs =>
      (hflow_deriv s (hIcc hs)).2.continuousAt.continuousWithinAt
    have hsub_c : ContinuousOn (fun s => T - s) (Icc 0 T) :=
      (continuous_const.sub continuous_id).continuousOn
    have hmaps : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
      ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    have hPT_cont : ContinuousOn P_T (Icc 0 T) := hflow_c.comp hsub_c hmaps
    have hPT_adj : ∀ s ∈ Icc 0 T, (P_T s).adjoint = P_T s := fun s hs =>
      hflow_adj (T - s) (hIcc (hmaps hs)) (sub_nonneg.mpr hs.2)
    have hPT_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt P_T (P'_T s) (Icc 0 T) s := by
      intro s hs
      have hTs : T - s ∈ I := hIcc (hmaps hs)
      have hd := (hflow_deriv (T - s) hTs).2.scomp s ((hasDerivAt_id s).const_sub T)
      simpa only [P_T, P'_T, Function.comp_def, neg_smul, one_smul] using hd.hasDerivWithinAt
    have hP'T_cont : ContinuousOn P'_T (Icc 0 T) :=
      (hcont_f.neg).comp_continuousOn hPT_cont
    have hv_int : IntervalIntegrable (fun s => A (ξ s) + B (u s)) volume 0 T := by
      have h1 : IntervalIntegrable (fun s => A (ξ s)) volume 0 T :=
        (A.continuous.comp_continuousOn hξcont).intervalIntegrable_of_Icc hT0
      have h2 : IntervalIntegrable (fun s => B (u s)) volume 0 T :=
        ⟨B.integrable_comp hu.1, B.integrable_comp hu.2⟩
      exact h1.add h2
    have hibp := inner_quad_ibp hT0 hPT_adj hPT_deriv hP'T_cont hv_int hξ
    have hPT_T : P_T T = 0 := by simp [P_T, hflow0]
    have hPT_0 : P_T 0 = flow T := by simp [P_T]
    rw [hPT_T, hPT_0, zero_apply, inner_zero_right, zero_sub] at hibp
    have hcost_int : IntervalIntegrable (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) volume 0 T :=
      huR.add ((hξcont.inner (Q.continuous.comp_continuousOn hξcont)).intervalIntegrable_of_Icc hT0)
    have hibp_int : IntervalIntegrable
        (fun s => ⟪ξ s, P'_T s (ξ s)⟫ + 2 * ⟪A (ξ s) + B (u s), P_T s (ξ s)⟫) volume 0 T := by
      have h1 : IntervalIntegrable (fun s => ⟪ξ s, P'_T s (ξ s)⟫) volume 0 T :=
        (hξcont.inner (hP'T_cont.clm_apply hξcont)).intervalIntegrable_of_Icc hT0
      have h2 : IntervalIntegrable (fun s => ⟪A (ξ s) + B (u s), P_T s (ξ s)⟫) volume 0 T := by
        have hPξ_c : ContinuousOn (fun s => P_T s (ξ s)) (Icc 0 T) := hPT_cont.clm_apply hξcont
        have ha : IntervalIntegrable (fun s => ⟪A (ξ s), P_T s (ξ s)⟫) volume 0 T :=
          ((A.continuous.comp_continuousOn hξcont).inner hPξ_c).intervalIntegrable_of_Icc hT0
        have hb : IntervalIntegrable (fun s => ⟪B (u s), P_T s (ξ s)⟫) volume 0 T := by
          have hb_rew : ∀ s, ⟪B (u s), P_T s (ξ s)⟫ = ⟪u s, B.adjoint (P_T s (ξ s))⟫ :=
            fun s => (ContinuousLinearMap.adjoint_inner_right B (u s) _).symm
          simp_rw [hb_rew]
          let bU := stdOrthonormalBasis ℝ U
          have hrew : (fun s => ⟪u s, B.adjoint (P_T s (ξ s))⟫) =
              fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P_T s (ξ s))⟫ := by
            ext s
            conv_lhs => rw [← bU.sum_repr' (u s)]
            simp only [sum_inner, inner_smul_left, conj_trivial]
          have heq : (fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P_T s (ξ s))⟫) =
              ∑ i, fun s => ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P_T s (ξ s))⟫ := by ext s; simp
          rw [hrew, heq]
          exact IntervalIntegrable.sum (s := Finset.univ)
            (f := fun i s => ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P_T s (ξ s))⟫) fun i _ => by
              have hui : IntervalIntegrable (fun s => ⟪bU i, u s⟫) volume 0 T :=
                ⟨(innerSL ℝ (bU i)).integrable_comp hu.1, (innerSL ℝ (bU i)).integrable_comp hu.2⟩
              have hc : ContinuousOn (fun s => ⟪bU i, B.adjoint (P_T s (ξ s))⟫) (uIcc 0 T) := by
                rw [uIcc_of_le hT0]
                exact continuousOn_const.inner (B.adjoint.continuous.comp_continuousOn hPξ_c)
              exact hui.mul_continuousOn hc
        have hadd := ha.add hb
        simpa only [inner_add_left] using hadd
      exact h1.add (h2.const_mul 2)
    have hsum_int :
        (∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫)) + (-⟪x, flow T x⟫) =
          ∫ s in (0 : ℝ)..T,
            ⟪u s + Rinverse (B.adjoint (P_T s (ξ s))),
              R (u s + Rinverse (B.adjoint (P_T s (ξ s))))⟫ := by
      rw [hibp, ← intervalIntegral.integral_add hcost_int hibp_int]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hT0] at hs
      have hsq := riccati_complete_square A B Q R Rinverse hR hRright (hPT_adj s hs) (u s) (ξ s)
      have hP'eq : P'_T s = (P_T s).comp (B.comp (Rinverse.comp (B.adjoint.comp (P_T s)))) -
          (P_T s).comp A - A.adjoint.comp (P_T s) - Q := by
        ext y
        simp only [P'_T, P_T, riccatiField, sub_apply, add_apply,
          neg_apply, ContinuousLinearMap.comp_apply]
        abel
      rw [hP'eq]
      linarith [hsq]
    linarith
  -- Step 4: Finite-horizon optimality gives `0 ≤ ⟪x, flow T x⟫` and monotonicity on `I ∩ [0, ∞)`.
  have hfin_opt : ∀ {T : ℝ}, T ∈ I → 0 ≤ T → ∀ x : E,
      ∃ (u_T : ℝ → U) (ξ_T : ℝ → E),
        ContinuousOn u_T (Icc 0 T) ∧ ContinuousOn ξ_T (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ξ_T t = x + ∫ s in (0 : ℝ)..t, A (ξ_T s) + B (u_T s)) ∧
        ⟪x, flow T x⟫ = ∫ s in (0 : ℝ)..T, (⟪u_T s, R (u_T s)⟫ + ⟪ξ_T s, Q (ξ_T s)⟫) := by
    intro T hTI hT0 x
    have hIcc : Icc 0 T ⊆ I := hIconv 0 h0I T hTI
    let P_T : ℝ → E →L[ℝ] E := fun s => flow (T - s)
    have hPT_cont : ContinuousOn P_T (Icc 0 T) := by
      have hflow_c : ContinuousOn flow (Icc 0 T) := fun s hs =>
        (hflow_deriv s (hIcc hs)).2.continuousAt.continuousWithinAt
      exact hflow_c.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩)
    obtain ⟨ξ_T, hξ0, hξcont, hξderiv⟩ :=
      exists_finite_horizon_closed_loop A B Rinverse hT0 hPT_cont x
    let u_T : ℝ → U := fun s => -(Rinverse (B.adjoint (P_T s (ξ_T s))))
    have hu_cont : ContinuousOn u_T (Icc 0 T) :=
      ((Rinverse.continuous.comp B.adjoint.continuous).comp_continuousOn
        (hPT_cont.clm_apply hξcont)).neg
    have hξ_int : ∀ t ∈ Icc 0 T, ξ_T t = x + ∫ s in (0 : ℝ)..t, A (ξ_T s) + B (u_T s) := by
      intro t ht
      have hderiv_eq : ∀ s ∈ Icc 0 t, HasDerivAt ξ_T (A (ξ_T s) + B (u_T s)) s := fun s hs => by
        have hd := hξderiv s ⟨hs.1, hs.2.trans ht.2⟩
        have heq : (A - B.comp (Rinverse.comp (B.adjoint.comp (P_T s)))) (ξ_T s) =
            A (ξ_T s) + B (u_T s) := by
          simp [u_T, sub_eq_add_neg]
        rwa [heq] at hd
      have hint : IntervalIntegrable (fun s => A (ξ_T s) + B (u_T s)) volume 0 t :=
        ((A.continuous.comp_continuousOn (hξcont.mono (Icc_subset_Icc_right ht.2))).add
          (B.continuous.comp_continuousOn
            (hu_cont.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv_eq s (by rwa [uIcc_of_le ht.1] at hs)) hint
      rw [hξ0] at hftc
      rw [hftc]; abel
    have hu_int : IntervalIntegrable u_T volume 0 T := hu_cont.intervalIntegrable_of_Icc hT0
    have huR_int : IntervalIntegrable (fun s => ⟪u_T s, R (u_T s)⟫) volume 0 T :=
      (hu_cont.inner (R.continuous.comp_continuousOn hu_cont)).intervalIntegrable_of_Icc hT0
    have hid := hfin_id hTI hT0 hu_int huR_int hξcont hξ_int
    have hw_zero : ∀ s, u_T s + Rinverse (B.adjoint (flow (T - s) (ξ_T s))) = 0 := fun s => by
      simp [u_T, P_T]
    simp only [hw_zero, map_zero, inner_zero_right, intervalIntegral.integral_zero, add_zero] at hid
    exact ⟨u_T, ξ_T, hu_cont, hξcont, hξ_int, hid.symm⟩
  have hflow_nonneg : ∀ t ∈ I, 0 ≤ t → ∀ x, 0 ≤ ⟪x, flow t x⟫ := by
    intro T hTI hT0 x
    obtain ⟨u_T, ξ_T, _, _, _, hval⟩ := hfin_opt hTI hT0 x
    rw [hval]
    exact intervalIntegral.integral_nonneg hT0 fun s _ =>
      add_nonneg (hRnn (u_T s)) (hQnonneg (ξ_T s))
  have hflow_mono_I : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ∈ I → ∀ x, ⟪x, flow s x⟫ ≤ ⟪x, flow t x⟫ := by
    intro s t hs hst htI x
    have hsI : s ∈ I := hIconv 0 h0I t htI ⟨hs, hst⟩
    obtain ⟨u_t, ξ_t, hu_c, hξ_c, hξ_int, hval⟩ := hfin_opt htI (hs.trans hst) x
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hst
    have hid_s := hfin_id hsI hs ((hu_c.mono hsub).intervalIntegrable_of_Icc hs)
      (((hu_c.mono hsub).inner
        (R.continuous.comp_continuousOn (hu_c.mono hsub))).intervalIntegrable_of_Icc hs)
      (hξ_c.mono hsub) (fun r hr => hξ_int r (hsub hr))
    have hw_nn : 0 ≤ ∫ r in (0 : ℝ)..s,
        ⟪u_t r + Rinverse (B.adjoint (flow (s - r) (ξ_t r))),
          R (u_t r + Rinverse (B.adjoint (flow (s - r) (ξ_t r))))⟫ :=
      intervalIntegral.integral_nonneg hs fun r _ => hRnn _
    have hle_s : ⟪x, flow s x⟫ ≤ ∫ r in (0 : ℝ)..s, (⟪u_t r, R (u_t r)⟫ + ⟪ξ_t r, Q (ξ_t r)⟫) := by
      linarith
    have hcost_c : ContinuousOn (fun r => ⟪u_t r, R (u_t r)⟫ + ⟪ξ_t r, Q (ξ_t r)⟫) (Icc 0 t) :=
      (hu_c.inner (R.continuous.comp_continuousOn hu_c)).add
        (hξ_c.inner (Q.continuous.comp_continuousOn hξ_c))
    have hst_int : IntervalIntegrable (fun r => ⟪u_t r, R (u_t r)⟫ + ⟪ξ_t r, Q (ξ_t r)⟫)
        volume s t :=
      (hcost_c.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc hst
    have hs_int : IntervalIntegrable (fun r => ⟪u_t r, R (u_t r)⟫ + ⟪ξ_t r, Q (ξ_t r)⟫)
        volume 0 s :=
      (hcost_c.mono hsub).intervalIntegrable_of_Icc hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hs_int hst_int
    have htail_nn : 0 ≤ ∫ r in s..t, (⟪u_t r, R (u_t r)⟫ + ⟪ξ_t r, Q (ξ_t r)⟫) :=
      intervalIntegral.integral_nonneg hst fun r _ => add_nonneg (hRnn _) (hQnonneg _)
    linarith
  -- Step 5: Controllability gives a uniform upper bound `⟪x, flow T x⟫ ≤ C x` on `I ∩ [0, ∞)`.
  have hctrl_bound : ∀ x : E, ∃ C ≥ 0, ∀ T ∈ I, 0 ≤ T → ⟪x, flow T x⟫ ≤ C := by
    intro x
    obtain ⟨u_c, hu_c, ξ_c, hξ0, hξderiv, hξ1⟩ := hctrl x 0
    let uExt : ℝ → U := fun s => if s ≤ 1 then u_c s else 0
    let ξExt : ℝ → E := fun s => if s ≤ 1 then ξ_c s else 0
    let C : ℝ := ∫ s in (0 : ℝ)..1, (⟪u_c s, R (u_c s)⟫ + ⟪ξ_c s, Q (ξ_c s)⟫)
    have hξc_cont : Continuous ξ_c :=
      continuous_iff_continuousAt.mpr fun s => (hξderiv s).continuousAt
    have hC_nn : 0 ≤ C :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ => add_nonneg (hRnn _) (hQnonneg _)
    refine ⟨C, hC_nn, fun T hTI hT0 => ?_⟩
    have hξExt_cont : ContinuousOn ξExt (Icc 0 T) := by
      have hc : Continuous ξExt := by
        refine continuous_iff_continuousAt.mpr fun t => ?_
        by_cases ht : t < 1
        · have hev : ξExt =ᶠ[𝓝 t] ξ_c := by
            filter_upwards [Iio_mem_nhds ht] with s hs
            simp [ξExt, hs.le]
          exact hξc_cont.continuousAt.congr hev.symm
        · by_cases ht1 : t > 1
          · have hev : ξExt =ᶠ[𝓝 t] 0 := by
              filter_upwards [Ioi_mem_nhds ht1] with s hs
              simp [ξExt, not_le.mpr hs]
            exact continuousAt_const.congr hev.symm
          · have hteq : t = 1 := le_antisymm (not_lt.mp ht1) (not_lt.mp ht)
            subst hteq
            rw [Metric.continuousAt_iff]
            intro ε hε
            obtain ⟨δ, hδ, hδball⟩ :=
              Metric.continuousAt_iff.mp (hξc_cont.continuousAt (x := 1)) ε hε
            refine ⟨δ, hδ, fun s hs => ?_⟩
            by_cases hs1 : s ≤ 1
            · simpa [ξExt, hs1, hξ1] using hδball hs
            · simpa [ξExt, hs1, hξ1] using hε
      exact hc.continuousOn
    have huExt_int : IntervalIntegrable uExt volume 0 T := by
      have h1 : IntervalIntegrable u_c volume 0 (min T 1) :=
        hu_c.intervalIntegrable 0 (min T 1)
      have h_eq1 : EqOn uExt u_c (Ioc 0 (min T 1)) := fun s hs => by
        simp [uExt, hs.2.trans (min_le_right T 1)]
      have hint1 : IntervalIntegrable uExt volume 0 (min T 1) := by
        refine h1.congr ?_
        rw [uIoc_of_le (le_min hT0 zero_le_one)]
        exact fun s hs => (h_eq1 hs).symm
      have hint2 : IntervalIntegrable uExt volume (min T 1) T := by
        refine (intervalIntegrable_const (c := (0 : U))).congr ?_
        rw [uIoc_of_le (min_le_left T 1)]
        intro s hs
        have hs1 : ¬ s ≤ 1 := by
          have hlt : min T 1 < T := lt_of_lt_of_le hs.1 hs.2
          have h1T : 1 < T := by
            rcases le_total T 1 with h | h
            · rw [min_eq_left h] at hlt; exact absurd hlt (lt_irrefl T)
            · rwa [min_eq_right h] at hlt
          have hm : min T 1 = 1 := min_eq_right h1T.le
          linarith [hs.1]
        simp [uExt, hs1]
      exact hint1.trans hint2
    have huExtR_int : IntervalIntegrable (fun s => ⟪uExt s, R (uExt s)⟫) volume 0 T := by
      have h1 : IntervalIntegrable (fun s => ⟪u_c s, R (u_c s)⟫) volume 0 (min T 1) :=
        (hu_c.inner (R.continuous.comp hu_c)).intervalIntegrable 0 (min T 1)
      have hint1 : IntervalIntegrable (fun s => ⟪uExt s, R (uExt s)⟫) volume 0 (min T 1) := by
        refine h1.congr ?_
        rw [uIoc_of_le (le_min hT0 zero_le_one)]
        intro s hs
        simp [uExt, hs.2.trans (min_le_right T 1)]
      have hint2 : IntervalIntegrable (fun s => ⟪uExt s, R (uExt s)⟫) volume (min T 1) T := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
        rw [uIoc_of_le (min_le_left T 1)]
        intro s hs
        have hs1 : ¬ s ≤ 1 := by
          have hlt : min T 1 < T := lt_of_lt_of_le hs.1 hs.2
          have h1T : 1 < T := by
            rcases le_total T 1 with h | h
            · rw [min_eq_left h] at hlt; exact absurd hlt (lt_irrefl T)
            · rwa [min_eq_right h] at hlt
          have hm : min T 1 = 1 := min_eq_right h1T.le
          linarith [hs.1]
        simp [uExt, hs1]
      exact hint1.trans hint2
    have hξExt_int : ∀ t ∈ Icc 0 T, ξExt t = x + ∫ s in (0 : ℝ)..t, A (ξExt s) + B (uExt s) := by
      intro t ht
      by_cases ht1 : t ≤ 1
      · have hcongr : ∫ s in (0 : ℝ)..t, (A (ξExt s) + B (uExt s)) =
            ∫ s in (0 : ℝ)..t, (A (ξ_c s) + B (u_c s)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ht.1] at hs
          simp [ξExt, uExt, hs.2.trans ht1]
        rw [hcongr]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hξderiv s)
          (((A.continuous.comp hξc_cont).add (B.continuous.comp hu_c)).intervalIntegrable 0 t)
        simp [ξExt, ht1, hftc, hξ0]
      · push Not at ht1
        have h1 : IntervalIntegrable (fun s => A (ξExt s) + B (uExt s)) volume 0 1 := by
          have := ((A.continuous.comp hξc_cont).add (B.continuous.comp hu_c)).intervalIntegrable
            (μ := volume) 0 1
          refine this.congr ?_
          rw [uIoc_of_le zero_le_one]
          intro s hs; simp [ξExt, uExt, hs.2]
        have h2 : IntervalIntegrable (fun s => A (ξExt s) + B (uExt s)) volume 1 t := by
          refine (intervalIntegrable_const (μ := volume) (c := (0 : E))).congr ?_
          rw [uIoc_of_le ht1.le]
          intro s hs; simp [ξExt, uExt, not_le.mpr hs.1]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hi1 : ∫ s in (0 : ℝ)..1, (A (ξExt s) + B (uExt s)) =
            ∫ s in (0 : ℝ)..1, (A (ξ_c s) + B (u_c s)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le zero_le_one] at hs
          simp [ξExt, uExt, hs.2]
        have hi2 : ∫ s in (1 : ℝ)..t, (A (ξExt s) + B (uExt s)) = 0 := by
          rw [intervalIntegral.integral_of_le ht1.le]
          have hzero : ∀ s ∈ Ioc 1 t, A (ξExt s) + B (uExt s) = 0 := fun s hs => by
            simp [ξExt, uExt, not_le.mpr hs.1]
          rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hξderiv s)
          (((A.continuous.comp hξc_cont).add (B.continuous.comp hu_c)).intervalIntegrable 0 1)
        rw [hi1, hi2, add_zero, hftc, hξ1, hξ0]
        simp [ξExt, not_le.mpr ht1]
    have hid := hfin_id hTI hT0 huExt_int huExtR_int hξExt_cont hξExt_int
    have hw_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
        ⟪uExt s + Rinverse (B.adjoint (flow (T - s) (ξExt s))),
          R (uExt s + Rinverse (B.adjoint (flow (T - s) (ξExt s))))⟫ :=
      intervalIntegral.integral_nonneg hT0 fun s _ => hRnn _
    have hle_T : ⟪x, flow T x⟫ ≤
        ∫ s in (0 : ℝ)..T, (⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) := by
      linarith
    have hT_le_C : ∫ s in (0 : ℝ)..T, (⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) ≤ C := by
      by_cases hT1 : T ≤ 1
      · have hcongr : ∫ s in (0 : ℝ)..T, (⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) =
            ∫ s in (0 : ℝ)..T, (⟪u_c s, R (u_c s)⟫ + ⟪ξ_c s, Q (ξ_c s)⟫) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hT0] at hs
          simp [uExt, ξExt, hs.2.trans hT1]
        rw [hcongr]
        have hcont_c : Continuous fun s => ⟪u_c s, R (u_c s)⟫ + ⟪ξ_c s, Q (ξ_c s)⟫ :=
          (hu_c.inner (R.continuous.comp hu_c)).add (hξc_cont.inner (Q.continuous.comp hξc_cont))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont_c.intervalIntegrable (μ := volume) 0 T)
          (hcont_c.intervalIntegrable (μ := volume) T 1)
        have htail : 0 ≤ ∫ s in T..1, (⟪u_c s, R (u_c s)⟫ + ⟪ξ_c s, Q (ξ_c s)⟫) :=
          intervalIntegral.integral_nonneg hT1 fun s _ => add_nonneg (hRnn _) (hQnonneg _)
        linarith
      · push Not at hT1
        have h1 : IntervalIntegrable
            (fun s => ⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) volume 0 1 := by
          have hc : Continuous fun s => ⟪u_c s, R (u_c s)⟫ + ⟪ξ_c s, Q (ξ_c s)⟫ :=
            (hu_c.inner (R.continuous.comp hu_c)).add (hξc_cont.inner (Q.continuous.comp hξc_cont))
          refine (hc.intervalIntegrable 0 1).congr ?_
          rw [uIoc_of_le zero_le_one]
          intro s hs; simp [uExt, ξExt, hs.2]
        have h2 : IntervalIntegrable
            (fun s => ⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) volume 1 T := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
          rw [uIoc_of_le hT1.le]
          intro s hs; simp [uExt, ξExt, not_le.mpr hs.1]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hi1 : ∫ s in (0 : ℝ)..1, (⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) = C := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le zero_le_one] at hs
          simp [uExt, ξExt, hs.2]
        have hi2 : ∫ s in (1 : ℝ)..T, (⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫) = 0 := by
          rw [intervalIntegral.integral_of_le hT1.le]
          have hzero : ∀ s ∈ Ioc 1 T,
              ⟪uExt s, R (uExt s)⟫ + ⟪ξExt s, Q (ξExt s)⟫ = 0 := fun s hs => by
            simp [uExt, ξExt, not_le.mpr hs.1]
          rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
        linarith
    exact hle_T.trans hT_le_C
  -- Step 6: Uniform operator-norm bound `‖flow T‖ ≤ M` ⇒ global existence `[0, ∞) ⊆ I`.
  let bE := stdOrthonormalBasis ℝ E
  choose Cbasis hCbasis_nn hCbasis using fun i => hctrl_bound (bE i)
  let M_op : ℝ := ∑ i, Cbasis i
  have hM_op_nn : 0 ≤ M_op := Finset.sum_nonneg fun i _ => hCbasis_nn i
  have hflow_norm : ∀ T ∈ I, 0 ≤ T → ‖flow T‖ ≤ M_op := fun T hTI hT0 =>
    opNorm_le_of_self_adjoint_psd (hflow_adj T hTI hT0) (hflow_nonneg T hTI hT0) hM_op_nn
      (fun x => quad_bound_from_basis (hflow_adj T hTI hT0) (hflow_nonneg T hTI hT0) bE
        (fun i => hCbasis i T hTI hT0) hCbasis_nn x)
  have hIci_sub : Ici (0 : ℝ) ⊆ I := by
    intro T₀ hT₀
    by_contra hnot
    have hI_le : ∀ t ∈ I, t ≤ T₀ := by
      intro t ht
      by_contra hgt
      push Not at hgt
      exact hnot (hIconv 0 h0I t ht ⟨hT₀, hgt.le⟩)
    let K : Set (ℝ × (E →L[ℝ] E)) := Icc 0 T₀ ×ˢ Metric.closedBall 0 M_op
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 M_op)
    obtain ⟨c, hcI, hcexit⟩ := (hflow_exit K hK_comp (subset_univ K)).1
    let t₁ : ℝ := max c 0
    have ht₁I : t₁ ∈ I := by
      rcases le_total c 0 with hc0 | h0c
      · simpa [t₁, max_eq_right hc0] using h0I
      · simpa [t₁, max_eq_left h0c] using hcI
    have ht₁_mem : (t₁, flow t₁) ∈ K :=
      ⟨⟨le_max_right c 0, hI_le t₁ ht₁I⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hflow_norm t₁ ht₁I (le_max_right c 0)⟩
    exact hcexit t₁ ht₁I (le_max_left c 0) ht₁_mem
  -- Now `flow` is globally defined on `[0, ∞)`!
  have hisRiccati_flow : isRiccati flow :=
    ⟨hflow0, fun t ht => (hflow_deriv t (hIci_sub ht)).2.hasDerivWithinAt⟩
  have hflow_unique : ∀ other, isRiccati other → EqOn other flow (Ici (0 : ℝ)) := by
    intro other hother T hT
    have hcont_o : ContinuousOn other (Icc 0 T) := fun s hs =>
      (hother.2 s hs.1).continuousWithinAt.mono (fun r hr => hr.1)
    have hcont_f' : ContinuousOn flow (Icc 0 T) := fun s hs =>
      (hflow_deriv s (hIci_sub hs.1)).2.continuousAt.continuousWithinAt
    have heq := riccati_unique_on_Icc A B Q Rinverse hcont_o
      (fun s hs => (hother.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      hcont_f'
      (fun s hs => (hflow_deriv s (hIci_sub hs.1)).2.hasDerivWithinAt)
      (hother.1.trans hflow0.symm)
    exact heq ⟨hT, le_rfl⟩
  have hflow_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ x, ⟪x, flow s x⟫ ≤ ⟪x, flow t x⟫ :=
    fun s t hs hst x => hflow_mono_I s t hs hst (hIci_sub (hs.trans hst)) x
  -- Step 7: Convergence `flow t → P` as `t → ∞`, `P* = P`, `P ≥ 0`, `riccatiField P = 0`.
  have hquad_tendsto : ∀ x : E, ∃ L : ℝ, Tendsto (fun t => ⟪x, flow t x⟫) atTop (𝓝 L) := by
    intro x
    obtain ⟨C, _, hC⟩ := hctrl_bound x
    have hmono : MonotoneOn (fun t => ⟪x, flow t x⟫) (Ici (0 : ℝ)) :=
      fun s hs t ht hst => hflow_mono s t hs hst x
    have hbdd : BddAbove ((fun t => ⟪x, flow t x⟫) '' Ici (0 : ℝ)) :=
      ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hC t (hIci_sub ht) ht⟩
    let L : ℝ := sSup ((fun t => ⟪x, flow t x⟫) '' Ici (0 : ℝ))
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hne : ((fun t => ⟪x, flow t x⟫) '' Ici (0 : ℝ)).Nonempty :=
      ⟨⟪x, flow 0 x⟫, 0, le_rfl, rfl⟩
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
    refine eventually_atTop.2 ⟨t₀, fun t ht => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : ⟪x, flow t₀ x⟫ ≤ ⟪x, flow t x⟫ := hflow_mono t₀ t ht₀ ht x
    have h2 : ⟪x, flow t x⟫ ≤ L := le_csSup hbdd ⟨t, ht₀.trans ht, rfl⟩
    constructor <;> linarith
  have hentry_tendsto : ∀ i j, ∃ L : ℝ, Tendsto (fun t => ⟪bE i, flow t (bE j)⟫) atTop (𝓝 L) := by
    intro i j
    obtain ⟨L₁, hL₁⟩ := hquad_tendsto (bE i + bE j)
    obtain ⟨L₂, hL₂⟩ := hquad_tendsto (bE i - bE j)
    refine ⟨(L₁ - L₂) / 4, ?_⟩
    have hpol : ∀ᶠ t in atTop,
        ⟪bE i, flow t (bE j)⟫ =
          (⟪bE i + bE j, flow t (bE i + bE j)⟫ - ⟪bE i - bE j, flow t (bE i - bE j)⟫) / 4 := by
      refine eventually_atTop.2 ⟨0, fun t ht => ?_⟩
      have hsym : ⟪bE j, flow t (bE i)⟫ = ⟪bE i, flow t (bE j)⟫ := by
        rw [← inner_self_adjoint (hflow_adj t (hIci_sub ht) ht) (bE j) (bE i), real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        hsym]
      ring
    exact ((hL₁.sub hL₂).div_const 4).congr' (hpol.mono fun _ h => h.symm)
  obtain ⟨P, hP_tendsto⟩ := tendsto_clm_of_basis_entries bE hentry_tendsto
  have hP_adj : P.adjoint = P := by
    have h1 : Tendsto (fun t => (flow t).adjoint) atTop (𝓝 P.adjoint) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.continuousAt.tendsto.comp
        hP_tendsto
    have h2 : Tendsto (fun t => (flow t).adjoint) atTop (𝓝 P) :=
      hP_tendsto.congr' (eventually_atTop.2 ⟨0, fun t ht => (hflow_adj t (hIci_sub ht) ht).symm⟩)
    exact tendsto_nhds_unique h1 h2
  have hP_nonneg : ∀ x, 0 ≤ ⟪x, P x⟫ := by
    intro x
    have hlim : Tendsto (fun t => ⟪x, flow t x⟫) atTop (𝓝 ⟪x, P x⟫) :=
      (continuous_const.inner
        ((ContinuousLinearMap.apply ℝ E x).continuous)).continuousAt.tendsto.comp hP_tendsto
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht => hflow_nonneg t (hIci_sub ht) ht x⟩)
  have hP_are : riccatiField P = 0 := by
    have hderiv_lim : Tendsto (fun t => riccatiField (flow t)) atTop (𝓝 (riccatiField P)) :=
      hcont_f.continuousAt.tendsto.comp hP_tendsto
    have hdiff_lim : Tendsto (fun t : ℝ => flow (t + 1) - flow t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => flow (t + 1)) atTop (𝓝 P) :=
        hP_tendsto.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa only [sub_self] using h1.sub hP_tendsto
    have hint_lim : Tendsto (fun t : ℝ => flow (t + 1) - flow t) atTop (𝓝 (riccatiField P)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨T, hT⟩ :=
        eventually_atTop.1 (Metric.tendsto_nhds.mp hderiv_lim (ε / 2) (by positivity))
      refine eventually_atTop.2 ⟨max T 0, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
      have htT : T ≤ t := (le_max_left T 0).trans ht
      have hftc : flow (t + 1) - flow t = ∫ s in t..(t + 1), riccatiField (flow s) := by
        have hcont_s : ContinuousOn (fun s => riccatiField (flow s)) (Icc t (t + 1)) :=
          hcont_f.comp_continuousOn fun s hs =>
            (hflow_deriv s (hIci_sub (ht0.trans hs.1))).2.continuousAt.continuousWithinAt
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => by
            rw [uIcc_of_le (by linarith : t ≤ t + 1)] at hs
            exact (hflow_deriv s (hIci_sub (ht0.trans hs.1))).2)
          (hcont_s.intervalIntegrable_of_Icc (by linarith))).symm
      rw [dist_eq_norm, hftc]
      have hconst : riccatiField P = ∫ _s in t..(t + 1), riccatiField P := by
        simp [intervalIntegral.integral_const]
      conv_lhs => rw [hconst]
      have hInt_f : IntervalIntegrable (fun s => riccatiField (flow s)) volume t (t + 1) := by
        have hc : ContinuousOn (fun s => riccatiField (flow s)) (Icc t (t + 1)) :=
          hcont_f.comp_continuousOn fun s (hs : s ∈ Icc t (t + 1)) =>
            (hflow_deriv s (hIci_sub (ht0.trans hs.1))).2.continuousAt.continuousWithinAt
        exact hc.intervalIntegrable_of_Icc (by linarith)
      rw [← intervalIntegral.integral_sub hInt_f intervalIntegrable_const]
      have hbound : ‖∫ s in t..(t + 1), (riccatiField (flow s) - riccatiField P)‖ ≤
          (ε / 2) * |(t + 1) - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [uIoc_of_le (by linarith : t ≤ t + 1)] at hs
        have := hT s (htT.trans hs.1.le)
        rw [dist_eq_norm] at this
        exact this.le
      have h1 : |(t + 1) - t| = 1 := by norm_num
      rw [h1, mul_one] at hbound
      linarith
    exact tendsto_nhds_unique hint_lim hdiff_lim
  -- Step 8: Infinite-horizon optimality, attainment, and a.e. uniqueness.
  let F : E →L[ℝ] U := -(Rinverse.comp (B.adjoint.comp P))
  let closed : E →L[ℝ] E := A + B.comp F
  -- Lower bound for any admissible `(u, ξ)` from `x`.
  have hlower : ∀ x u ξ, admissible x u ξ → ENNReal.ofReal ⟪x, P x⟫ ≤ cost u ξ := by
    intro x u ξ ⟨hu_loc, hξ_cont, hξ_int⟩
    by_cases htop : cost u ξ = ⊤
    · rw [htop]; exact le_top
    · have hcost_lt : cost u ξ < ⊤ := lt_top_iff_ne_top.mpr htop
      have hnn : ∀ s, 0 ≤ ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫ := fun s =>
        add_nonneg (hRnn _) (hQnonneg _)
      have hle_T : ∀ T : ℝ, 0 ≤ T → ⟪x, flow T x⟫ ≤ (cost u ξ).toReal := by
        intro T hT
        have hu_T : IntervalIntegrable u volume 0 T := by
          have hint : IntegrableOn u (Icc 0 T) volume :=
            hu_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint
        have hcost_Icc_lt : ∫⁻ s in Icc 0 T,
            ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume < ⊤ :=
          lt_of_le_of_lt (lintegral_mono_set Icc_subset_Ici_self) hcost_lt
        have hcost_aesm : AEStronglyMeasurable
            (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) (volume.restrict (Icc 0 T)) := by
          have hu_aesm : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
            (hu_loc.integrableOn_compact_subset
              Icc_subset_Ici_self isCompact_Icc).aestronglyMeasurable
          have hξ_aesm : AEStronglyMeasurable ξ (volume.restrict (Icc 0 T)) :=
            (hξ_cont.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc
          exact (continuous_inner.comp_aestronglyMeasurable
            (hu_aesm.prodMk (R.continuous.comp_aestronglyMeasurable hu_aesm))).add
            (continuous_inner.comp_aestronglyMeasurable
              (hξ_aesm.prodMk (Q.continuous.comp_aestronglyMeasurable hξ_aesm)))
        have hcost_int_Icc : IntegrableOn
            (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) (Icc 0 T) volume := by
          refine ⟨hcost_aesm, ?_⟩
          have heq : ∫⁻ s in Icc 0 T, ‖⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫‖ₑ ∂volume =
              ∫⁻ s in Icc 0 T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume := by
            refine lintegral_congr fun s => ?_
            rw [Real.eNorm_eq_ofReal (hnn s)]
          rw [HasFiniteIntegral, heq]
          exact hcost_Icc_lt
        have hQ_int_Icc : IntegrableOn (fun s => ⟪ξ s, Q (ξ s)⟫) (Icc 0 T) volume :=
          ((hξ_cont.mono Icc_subset_Ici_self).inner
            (Q.continuous.comp_continuousOn (hξ_cont.mono Icc_subset_Ici_self))).integrableOn_Icc
        have huR_int : IntervalIntegrable (fun s => ⟪u s, R (u s)⟫) volume 0 T := by
          have hsub : IntegrableOn (fun s => ⟪u s, R (u s)⟫) (Icc 0 T) volume := by
            have heq : (fun s => ⟪u s, R (u s)⟫) =
                (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) - (fun s => ⟪ξ s, Q (ξ s)⟫) := by
              ext s; simp
            rw [heq]
            exact hcost_int_Icc.sub hQ_int_Icc
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hsub
        have hid := hfin_id (hIci_sub hT) hT hu_T huR_int (hξ_cont.mono Icc_subset_Ici_self)
          (fun t ht => hξ_int t ht.1)
        have hw_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
            ⟪u s + Rinverse (B.adjoint (flow (T - s) (ξ s))),
              R (u s + Rinverse (B.adjoint (flow (T - s) (ξ s))))⟫ :=
          intervalIntegral.integral_nonneg hT fun s _ => hRnn _
        have h1 : ⟪x, flow T x⟫ ≤ ∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) := by
          linarith
        have h2 : ∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ≤ (cost u ξ).toReal := by
          rw [intervalIntegral.integral_of_le hT,
            ← integral_Icc_eq_integral_Ioc,
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hcost_aesm]
          exact ENNReal.toReal_mono htop (lintegral_mono_set (fun s hs => hs.1))
        exact h1.trans h2
      have hlim : Tendsto (fun t => ⟪x, flow t x⟫) atTop (𝓝 ⟪x, P x⟫) :=
        (continuous_const.inner
          ((ContinuousLinearMap.apply ℝ E x).continuous)).continuousAt.tendsto.comp hP_tendsto
      have hPx_le : ⟪x, P x⟫ ≤ (cost u ξ).toReal :=
        le_of_tendsto hlim (eventually_atTop.2 ⟨0, hle_T⟩)
      calc
        ENNReal.ofReal ⟪x, P x⟫ ≤ ENNReal.ofReal (cost u ξ).toReal :=
          ENNReal.ofReal_le_ofReal hPx_le
        _ = cost u ξ := ENNReal.ofReal_toReal htop
  -- Constant-`P` completion-of-the-square identity on `[0, T]` for finite-cost admissible `(u, ξ)`.
  have hP_id : ∀ {T : ℝ}, 0 ≤ T → ∀ {x : E} {u : ℝ → U} {ξ : ℝ → E},
      IntervalIntegrable u volume 0 T →
      IntervalIntegrable (fun s => ⟪u s, R (u s)⟫) volume 0 T →
      ContinuousOn ξ (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ξ t = x + ∫ s in (0 : ℝ)..t, A (ξ s) + B (u s)) →
      (∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫)) + ⟪ξ T, P (ξ T)⟫ =
        ⟪x, P x⟫ + ∫ s in (0 : ℝ)..T, ⟪u s - F (ξ s), R (u s - F (ξ s))⟫ := by
    intro T hT x u ξ hu huR hξcont hξ
    have hv_int : IntervalIntegrable (fun s => A (ξ s) + B (u s)) volume 0 T :=
      ((A.continuous.comp_continuousOn hξcont).intervalIntegrable_of_Icc hT).add
        ⟨B.integrable_comp hu.1, B.integrable_comp hu.2⟩
    have hibp := inner_quad_ibp (P := fun _ => P) (P' := fun _ => 0) hT
      (fun _ _ => hP_adj) (fun s _ => hasDerivWithinAt_const s _ P) continuousOn_const hv_int hξ
    have hcost_int : IntervalIntegrable (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) volume 0 T :=
      huR.add ((hξcont.inner (Q.continuous.comp_continuousOn hξcont)).intervalIntegrable_of_Icc hT)
    have hibp_int : IntervalIntegrable
        (fun s => ⟪ξ s, (0 : E →L[ℝ] E) (ξ s)⟫ + 2 * ⟪A (ξ s) + B (u s), P (ξ s)⟫) volume 0 T := by
      have h1 : IntervalIntegrable (fun s => ⟪ξ s, (0 : E →L[ℝ] E) (ξ s)⟫) volume 0 T := by
        simp only [zero_apply, inner_zero_right]
        exact intervalIntegrable_const
      have h2 : IntervalIntegrable (fun s => ⟪A (ξ s) + B (u s), P (ξ s)⟫) volume 0 T := by
        have hPξ_c : ContinuousOn (fun s => P (ξ s)) (Icc 0 T) :=
          P.continuous.comp_continuousOn hξcont
        have ha : IntervalIntegrable (fun s => ⟪A (ξ s), P (ξ s)⟫) volume 0 T :=
          ((A.continuous.comp_continuousOn hξcont).inner hPξ_c).intervalIntegrable_of_Icc hT
        have hb : IntervalIntegrable (fun s => ⟪B (u s), P (ξ s)⟫) volume 0 T := by
          have hb_rew : ∀ s, ⟪B (u s), P (ξ s)⟫ = ⟪u s, B.adjoint (P (ξ s))⟫ :=
            fun s => (ContinuousLinearMap.adjoint_inner_right B (u s) _).symm
          simp_rw [hb_rew]
          let bU := stdOrthonormalBasis ℝ U
          have hrew : (fun s => ⟪u s, B.adjoint (P (ξ s))⟫) =
              fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P (ξ s))⟫ := by
            ext s
            conv_lhs => rw [← bU.sum_repr' (u s)]
            simp only [sum_inner, inner_smul_left, conj_trivial]
          have heq : (fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P (ξ s))⟫) =
              ∑ i, fun s => ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P (ξ s))⟫ := by ext s; simp
          rw [hrew, heq]
          exact IntervalIntegrable.sum (s := Finset.univ)
            (f := fun i s => ⟪bU i, u s⟫ * ⟪bU i, B.adjoint (P (ξ s))⟫) fun i _ => by
              have hui : IntervalIntegrable (fun s => ⟪bU i, u s⟫) volume 0 T :=
                ⟨(innerSL ℝ (bU i)).integrable_comp hu.1, (innerSL ℝ (bU i)).integrable_comp hu.2⟩
              have hc : ContinuousOn (fun s => ⟪bU i, B.adjoint (P (ξ s))⟫) (uIcc 0 T) := by
                rw [uIcc_of_le hT]
                exact continuousOn_const.inner (B.adjoint.continuous.comp_continuousOn hPξ_c)
              exact hui.mul_continuousOn hc
        simpa only [inner_add_left] using ha.add hb
      exact h1.add (h2.const_mul 2)
    have hzero_are : P.comp (B.comp (Rinverse.comp (B.adjoint.comp P))) -
        P.comp A - A.adjoint.comp P - Q = 0 := by
      have := congrArg Neg.neg hP_are
      rw [neg_zero] at this
      rw [← this]
      ext y
      simp only [riccatiField, sub_apply, add_apply,
        neg_apply, ContinuousLinearMap.comp_apply]
      abel
    have hsum :
        (∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫)) + (⟪ξ T, P (ξ T)⟫ - ⟪x, P x⟫) =
          ∫ s in (0 : ℝ)..T, ⟪u s - F (ξ s), R (u s - F (ξ s))⟫ := by
      rw [hibp, ← intervalIntegral.integral_add hcost_int hibp_int]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hsq := riccati_complete_square A B Q R Rinverse hR hRright hP_adj (u s) (ξ s)
      dsimp only at hsq
      rw [hzero_are] at hsq
      have hF : u s - F (ξ s) = u s + Rinverse (B.adjoint (P (ξ s))) := by
        simp [F, sub_eq_add_neg]
      rw [hF]
      simp only [zero_apply, inner_zero_right, add_zero] at hsq ⊢
      linarith [hsq]
    linarith
  -- Closed-loop optimal trajectory `ξopt t = exp(t • closed) x` attains `ENNReal.ofReal ⟪x, P x⟫`.
  have hmain_opt : ∀ x,
      IsLeast {z : ℝ≥0∞ | ∃ u ξ, admissible x u ξ ∧ cost u ξ = z} (ENNReal.ofReal ⟪x, P x⟫) ∧
      ∃ ξopt : ℝ → E,
        admissible x (F ∘ ξopt) ξopt ∧ cost (F ∘ ξopt) ξopt = ENNReal.ofReal ⟪x, P x⟫ ∧
        (∀ u ξ, admissible x u ξ → cost u ξ = ENNReal.ofReal ⟪x, P x⟫ →
          ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t = F (ξopt t)) := by
    intro x
    let ξopt : ℝ → E := fun t => NormedSpace.exp (t • closed) x
    have hξopt_0 : ξopt 0 = x := by simp [ξopt]
    have hξopt_deriv : ∀ t, HasDerivAt ξopt (closed (ξopt t)) t := by
      intro t
      have hd := hasDerivAt_exp_smul_const closed t
      have happ := (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t hd
      have hcomm : NormedSpace.exp (t • closed) * closed = closed * NormedSpace.exp (t • closed) :=
        ((Commute.refl closed).smul_left t).exp_left
      have hcomm_x : (NormedSpace.exp (t • closed) * closed) x =
          closed ((NormedSpace.exp (t • closed)) x) :=
        congrArg (fun L : E →L[ℝ] E => L x) hcomm
      simpa only [ξopt, Function.comp_def, ContinuousLinearMap.apply_apply, hcomm_x] using happ
    have hξopt_cont : Continuous ξopt := continuous_iff_continuousAt.mpr fun t =>
      (hξopt_deriv t).continuousAt
    have huopt_cont : Continuous (F ∘ ξopt) := F.continuous.comp hξopt_cont
    have hadm_opt : admissible x (F ∘ ξopt) ξopt := by
      refine ⟨huopt_cont.locallyIntegrable.locallyIntegrableOn _, hξopt_cont.continuousOn, ?_⟩
      intro t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hξopt_deriv s)
        ((closed.continuous.comp hξopt_cont).intervalIntegrable 0 t)
      have heq : ∀ s, closed (ξopt s) = A (ξopt s) + B ((F ∘ ξopt) s) := fun s => by
        simp [closed]
      simp_rw [← heq]
      rw [hftc, hξopt_0]
      abel
    have hcost_opt_le : cost (F ∘ ξopt) ξopt ≤ ENNReal.ofReal ⟪x, P x⟫ := by
      let g : ℝ → ℝ≥0∞ := fun t =>
        ENNReal.ofReal (⟪(F ∘ ξopt) t, R ((F ∘ ξopt) t)⟫ + ⟪ξopt t, Q (ξopt t)⟫)
      have hg_cont : Continuous fun t => ⟪(F ∘ ξopt) t, R ((F ∘ ξopt) t)⟫ + ⟪ξopt t, Q (ξopt t)⟫ :=
        (huopt_cont.inner (R.continuous.comp huopt_cont)).add
          (hξopt_cont.inner (Q.continuous.comp hξopt_cont))
      have hIci_union : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ) := by
        ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
        exact ⟨fun ht => ⟨⌈t⌉₊, ht, Nat.le_ceil t⟩, fun ⟨_, ht, _⟩ => ht⟩
      have hmono_set : Monotone (fun n : ℕ => Icc (0 : ℝ) (n : ℝ)) :=
        fun m n hmn => Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
      have hlim_n : Tendsto (fun n : ℕ => ∫⁻ t in Icc (0 : ℝ) (n : ℝ), g t ∂volume)
          atTop (𝓝 (cost (F ∘ ξopt) ξopt)) := by
        change Tendsto (fun n : ℕ => ∫⁻ t in Icc (0 : ℝ) (n : ℝ), g t ∂volume)
          atTop (𝓝 (∫⁻ t in Ici (0 : ℝ), g t ∂volume))
        have hrew_n : ∀ n : ℕ, ∫⁻ t in Icc (0 : ℝ) (n : ℝ), g t ∂volume =
            ∫⁻ t, (Icc (0 : ℝ) (n : ℝ)).indicator g t ∂volume := fun n =>
          (lintegral_indicator measurableSet_Icc g).symm
        have hrew_lim : ∫⁻ t in Ici (0 : ℝ), g t ∂volume =
            ∫⁻ t, (Ici (0 : ℝ)).indicator g t ∂volume :=
          (lintegral_indicator measurableSet_Ici g).symm
        simp_rw [hrew_n, hrew_lim]
        refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
        · intro n
          exact ((hg_cont.aemeasurable.ennreal_ofReal).indicator measurableSet_Icc)
        · refine Eventually.of_forall fun t m n hmn => ?_
          exact Set.indicator_le_indicator_of_subset (hmono_set hmn) (fun _ => bot_le) t
        · refine Eventually.of_forall fun t => ?_
          by_cases ht : t ∈ Ici (0 : ℝ)
          · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨⌈t⌉₊, fun n hn => ?_⟩)
            have hmem : t ∈ Icc (0 : ℝ) (n : ℝ) := ⟨ht, (Nat.le_ceil t).trans (Nat.cast_le.mpr hn)⟩
            simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            have hnot : t ∉ Icc (0 : ℝ) (n : ℝ) := fun h => ht h.1
            simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
      refine le_of_tendsto hlim_n (Eventually.of_forall fun n => ?_)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hid := hP_id hn0 (huopt_cont.intervalIntegrable 0 n)
        ((huopt_cont.inner (R.continuous.comp huopt_cont)).intervalIntegrable 0 n)
        hξopt_cont.continuousOn (fun t ht => hadm_opt.2.2 t ht.1)
      have hzero_rhs : ∫ s in (0 : ℝ)..(n : ℝ),
          ⟪(F ∘ ξopt) s - F (ξopt s), R ((F ∘ ξopt) s - F (ξopt s))⟫ = 0 := by
        simp [Function.comp_apply]
      rw [hzero_rhs, add_zero] at hid
      have hle_real : ∫ s in (0 : ℝ)..(n : ℝ),
          (⟪(F ∘ ξopt) s, R ((F ∘ ξopt) s)⟫ + ⟪ξopt s, Q (ξopt s)⟫) ≤ ⟪x, P x⟫ := by
        linarith [hP_nonneg (ξopt n)]
      have hl_eq : ∫⁻ t in Icc (0 : ℝ) (n : ℝ), g t ∂volume =
          ENNReal.ofReal (∫ s in (0 : ℝ)..(n : ℝ),
            (⟪(F ∘ ξopt) s, R ((F ∘ ξopt) s)⟫ + ⟪ξopt s, Q (ξopt s)⟫)) := by
        rw [intervalIntegral.integral_of_le hn0, ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal
            (hg_cont.integrableOn_Icc)
            (Eventually.of_forall fun s => add_nonneg (hRnn _) (hQnonneg _))]
      rw [hl_eq]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hcost_opt : cost (F ∘ ξopt) ξopt = ENNReal.ofReal ⟪x, P x⟫ :=
      le_antisymm hcost_opt_le (hlower x (F ∘ ξopt) ξopt hadm_opt)
    refine ⟨⟨⟨F ∘ ξopt, ξopt, hadm_opt, hcost_opt⟩, ?_⟩, ξopt, hadm_opt, hcost_opt, ?_⟩
    · rintro z ⟨u, ξ, hadm, rfl⟩
      exact hlower x u ξ hadm
    · -- A.e. uniqueness of minimizing control via constant-`P` identity + Bellman tail inequality.
      intro u ξ hadm hcost_eq
      have htop : cost u ξ ≠ ⊤ := by rw [hcost_eq]; exact ENNReal.ofReal_ne_top
      have hcost_toReal : (cost u ξ).toReal = ⟪x, P x⟫ := by
        rw [hcost_eq, ENNReal.toReal_ofReal (hP_nonneg x)]
      have hnn : ∀ s, 0 ≤ ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫ := fun s =>
        add_nonneg (hRnn _) (hQnonneg _)
      have hae_T : ∀ T : ℝ, 0 ≤ T →
          ∀ᵐ s ∂volume.restrict (Icc 0 T), u s = F (ξ s) := by
        intro T hT
        have hu_T : IntervalIntegrable u volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            (hadm.1.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
        have hcost_Icc_lt : ∫⁻ s in Icc 0 T,
            ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume < ⊤ :=
          lt_of_le_of_lt (lintegral_mono_set Icc_subset_Ici_self) (lt_top_iff_ne_top.mpr htop)
        have hcost_aesm : AEStronglyMeasurable
            (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) (volume.restrict (Icc 0 T)) := by
          have hu_aesm : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
            (hadm.1.integrableOn_compact_subset
              Icc_subset_Ici_self isCompact_Icc).aestronglyMeasurable
          have hξ_aesm : AEStronglyMeasurable ξ (volume.restrict (Icc 0 T)) :=
            (hadm.2.1.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc
          exact (continuous_inner.comp_aestronglyMeasurable
            (hu_aesm.prodMk (R.continuous.comp_aestronglyMeasurable hu_aesm))).add
            (continuous_inner.comp_aestronglyMeasurable
              (hξ_aesm.prodMk (Q.continuous.comp_aestronglyMeasurable hξ_aesm)))
        have hcost_int_Icc : IntegrableOn
            (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) (Icc 0 T) volume := by
          refine ⟨hcost_aesm, ?_⟩
          have heq : ∫⁻ s in Icc 0 T, ‖⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫‖ₑ ∂volume =
              ∫⁻ s in Icc 0 T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume :=
            lintegral_congr fun s => Real.eNorm_eq_ofReal (hnn s)
          rw [HasFiniteIntegral, heq]; exact hcost_Icc_lt
        have hQ_int_Icc : IntegrableOn (fun s => ⟪ξ s, Q (ξ s)⟫) (Icc 0 T) volume :=
          ((hadm.2.1.mono Icc_subset_Ici_self).inner
            (Q.continuous.comp_continuousOn (hadm.2.1.mono Icc_subset_Ici_self))).integrableOn_Icc
        have huR_int : IntervalIntegrable (fun s => ⟪u s, R (u s)⟫) volume 0 T := by
          have hsub : IntegrableOn (fun s => ⟪u s, R (u s)⟫) (Icc 0 T) volume := by
            have heq : (fun s => ⟪u s, R (u s)⟫) =
                (fun s => ⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) - (fun s => ⟪ξ s, Q (ξ s)⟫) := by
              ext s; simp
            rw [heq]
            exact hcost_int_Icc.sub hQ_int_Icc
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hsub
        -- Bellman tail inequality: shifted `(u(T+·), ξ(T+·))` is admissible from `ξ T`.
        have hadm_shift : admissible (ξ T) (fun s => u (T + s)) (fun s => ξ (T + s)) := by
          refine ⟨?_, ?_, ?_⟩
          · intro s hs
            have hmem : T + s ∈ Ici (0 : ℝ) := add_nonneg hT hs
            obtain ⟨U₀, hU₀, hInt⟩ := hadm.1 (T + s) hmem
            have hcont_add : ContinuousWithinAt (fun r => T + r) (Ici 0) s :=
              (continuous_const.add continuous_id).continuousWithinAt
            refine ⟨(fun r => T + r) ⁻¹' U₀,
              hcont_add.tendsto_nhdsWithin (fun r hr => add_nonneg hT hr) hU₀, ?_⟩
            have hcomp :=
              (MeasureTheory.measurePreserving_add_left volume T).integrableOn_comp_preimage
              (measurableEmbedding_addLeft T) (f := u) (s := U₀)
            exact hcomp.mpr hInt
          · exact hadm.2.1.comp (continuous_const.add continuous_id).continuousOn
              (fun s hs => add_nonneg hT hs)
          · intro t ht
            have hT_eq := hadm.2.2 T hT
            have hTt_eq := hadm.2.2 (T + t) (add_nonneg hT ht)
            have hu_int_Tt : IntervalIntegrable u volume 0 (T + t) :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le (add_nonneg hT ht)).mpr
                (hadm.1.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
            have hv_int_Tt : IntervalIntegrable (fun s => A (ξ s) + B (u s)) volume 0 (T + t) :=
              ((A.continuous.comp_continuousOn
                (hadm.2.1.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc
                  (add_nonneg hT ht)).add
                ⟨B.integrable_comp hu_int_Tt.1, B.integrable_comp hu_int_Tt.2⟩
            have hv_0T : IntervalIntegrable (fun s => A (ξ s) + B (u s)) volume 0 T :=
              hv_int_Tt.mono_set (by
                rw [uIcc_of_le hT, uIcc_of_le (add_nonneg hT ht)]
                exact Icc_subset_Icc_right (le_add_of_nonneg_right ht))
            have hv_Tt : IntervalIntegrable (fun s => A (ξ s) + B (u s)) volume T (T + t) :=
              hv_int_Tt.mono_set (by
                rw [uIcc_of_le (le_add_of_nonneg_right ht), uIcc_of_le (add_nonneg hT ht)]
                exact Icc_subset_Icc_left hT)
            have hsplit := intervalIntegral.integral_add_adjacent_intervals hv_0T hv_Tt
            have hshift : ∫ s in (0 : ℝ)..t, (A (ξ (T + s)) + B (u (T + s))) =
                ∫ s in T..(T + t), (A (ξ s) + B (u s)) := by
              simpa only [add_zero] using
                (intervalIntegral.integral_comp_add_left
                  (fun s => A (ξ s) + B (u s)) T (a := 0) (b := t))
            dsimp only
            rw [hshift, hTt_eq, hT_eq, ← hsplit]
            abel
        have htail_le : ENNReal.ofReal ⟪ξ T, P (ξ T)⟫ ≤
            ∫⁻ s in Ioi T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume := by
          have h1 := hlower (ξ T) (fun s => u (T + s)) (fun s => ξ (T + s)) hadm_shift
          have h2 : cost (fun s => u (T + s)) (fun s => ξ (T + s)) =
              ∫⁻ s in Ici T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume := by
            change ∫⁻ s in Ici (0 : ℝ), _ ∂volume = _
            have hmp := MeasureTheory.measurePreserving_add_left volume T
            have hpre : (fun s => T + s) ⁻¹' Ici T = Ici (0 : ℝ) := by
              ext s; simp
            rw [← hpre]
            exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft T)
              (fun b => ENNReal.ofReal (⟪u b, R (u b)⟫ + ⟪ξ b, Q (ξ b)⟫)) (Ici T)
          have h3 : ∫⁻ s in Ici T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume =
              ∫⁻ s in Ioi T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume :=
            setLIntegral_congr Ioi_ae_eq_Ici.symm
          exact h1.trans (h2.trans h3).le
        -- Combine `[0, T]` and `(T, ∞)` to bound the `[0, T]` cost plus `⟪ξ T, P (ξ T)⟫`.
        have hdisj : Ici (0 : ℝ) = Icc 0 T ∪ Ioi T := by
          ext s; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
          exact ⟨fun hs => (le_or_gt s T).elim (fun h => Or.inl ⟨hs, h⟩) Or.inr,
            fun h => h.elim (fun h1 => h1.1) (fun h2 => hT.trans h2.le)⟩
        have hcost_split : cost u ξ =
            (∫⁻ s in Icc 0 T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume) +
            (∫⁻ s in Ioi T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume) := by
          change ∫⁻ s in Ici (0 : ℝ), _ ∂volume = _
          rw [hdisj, lintegral_union measurableSet_Ioi
            (Set.disjoint_iff.mpr fun s ⟨h1, h2⟩ => not_lt.mpr h1.2 h2)]
        have hIcc_eq : ENNReal.ofReal (∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫)) =
            ∫⁻ s in Icc 0 T, ENNReal.ofReal (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫) ∂volume := by
          rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
            ofReal_integral_eq_lintegral_ofReal hcost_int_Icc (Eventually.of_forall hnn)]
        have hsum_enn : ENNReal.ofReal ((∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫)) +
            ⟪ξ T, P (ξ T)⟫) ≤ ENNReal.ofReal ⟪x, P x⟫ := by
          rw [ENNReal.ofReal_add (intervalIntegral.integral_nonneg hT fun s _ => hnn s)
            (hP_nonneg (ξ T)), hIcc_eq, ← hcost_eq, hcost_split]
          gcongr
        have hsum_real : (∫ s in (0 : ℝ)..T, (⟪u s, R (u s)⟫ + ⟪ξ s, Q (ξ s)⟫)) + ⟪ξ T, P (ξ T)⟫ ≤
            ⟪x, P x⟫ :=
          (ENNReal.ofReal_le_ofReal_iff (hP_nonneg x)).mp hsum_enn
        have hid := hP_id hT hu_T huR_int (hadm.2.1.mono Icc_subset_Ici_self)
          (fun t ht => hadm.2.2 t ht.1)
        have hdiff_le : ∫ s in (0 : ℝ)..T, ⟪u s - F (ξ s), R (u s - F (ξ s))⟫ ≤ 0 := by linarith
        have hdiff_int : IntegrableOn
            (fun s => ⟪u s - F (ξ s), R (u s - F (ξ s))⟫) (Icc 0 T) volume := by
          have hrew : (fun s => ⟪u s - F (ξ s), R (u s - F (ξ s))⟫) =
              fun s => ⟪u s, R (u s)⟫ - 2 * ⟪u s, R (F (ξ s))⟫ + ⟪F (ξ s), R (F (ξ s))⟫ := by
            ext s
            simp only [map_sub, inner_sub_left, inner_sub_right]
            have hsym : ⟪F (ξ s), R (u s)⟫ = ⟪u s, R (F (ξ s))⟫ := by
              rw [← inner_self_adjoint hR, real_inner_comm]
            linarith
          rw [hrew]
          have h1 : IntegrableOn (fun s => ⟪u s, R (u s)⟫) (Icc 0 T) volume :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp huR_int
          have h2 : IntegrableOn (fun s => ⟪u s, R (F (ξ s))⟫) (Icc 0 T) volume := by
            let bU := stdOrthonormalBasis ℝ U
            have hrew2 : (fun s => ⟪u s, R (F (ξ s))⟫) =
                fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, R (F (ξ s))⟫ := by
              ext s
              conv_lhs => rw [← bU.sum_repr' (u s)]
              simp only [sum_inner, real_inner_smul_left]
            rw [hrew2]
            have hsum_int : IntervalIntegrable (fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, R (F (ξ s))⟫)
                volume 0 T := by
              have heq : (fun s => ∑ i, ⟪bU i, u s⟫ * ⟪bU i, R (F (ξ s))⟫) =
                  ∑ i, fun s => ⟪bU i, u s⟫ * ⟪bU i, R (F (ξ s))⟫ := by ext s; simp
              rw [heq]
              exact IntervalIntegrable.sum Finset.univ fun i _ => by
                have hui : IntervalIntegrable (fun s => ⟪bU i, u s⟫) volume 0 T :=
                  ⟨(innerSL ℝ (bU i)).integrable_comp hu_T.1,
                    (innerSL ℝ (bU i)).integrable_comp hu_T.2⟩
                have hc : ContinuousOn (fun s => ⟪bU i, R (F (ξ s))⟫) (uIcc 0 T) := by
                  rw [uIcc_of_le hT]
                  exact continuousOn_const.inner
                    ((R.continuous.comp F.continuous).comp_continuousOn
                      (hadm.2.1.mono Icc_subset_Ici_self))
                exact hui.mul_continuousOn hc
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hsum_int
          have h3 : IntegrableOn (fun s => ⟪F (ξ s), R (F (ξ s))⟫) (Icc 0 T) volume :=
            ((F.continuous.comp_continuousOn (hadm.2.1.mono Icc_subset_Ici_self)).inner
              ((R.continuous.comp F.continuous).comp_continuousOn
                (hadm.2.1.mono Icc_subset_Ici_self))).integrableOn_Icc
          exact (h1.sub (h2.const_mul 2)).add h3
        have hdiff_zero : ∫ s in Icc 0 T, ⟪u s - F (ξ s), R (u s - F (ξ s))⟫ ∂volume = 0 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
          exact le_antisymm hdiff_le (intervalIntegral.integral_nonneg hT fun s _ => hRnn _)
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun s => hRnn (u s - F (ξ s))) hdiff_int).mp hdiff_zero
        filter_upwards [hae0] with s hs
        exact sub_eq_zero.mp (eq_zero_of_inner_pos_eq_zero hRpos hs)
      -- Since `u =ᵐ F ∘ ξ` on `[0, T]`, `ξ` solves `ξ' = closed (ξ t)` on `[0, T]`, so `ξ = ξopt`!
      have hξ_eq : ∀ t ∈ Ici (0 : ℝ), ξ t = ξopt t := by
        intro T hT
        have hξ_closed : ∀ t ∈ Icc 0 T, ξ t = x + ∫ s in (0 : ℝ)..t, closed (ξ s) := by
          intro t ht
          rw [hadm.2.2 t ht.1]
          congr 1
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_ae measurableSet_Icc ?_
          have hae_sub : ∀ᵐ s ∂volume.restrict (Icc 0 t), u s = F (ξ s) :=
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) (hae_T T hT)
          filter_upwards [ae_imp_of_ae_restrict hae_sub] with s hs hmem
          simp [closed, hs hmem]
        have hξ_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt ξ (closed (ξ t)) (Ici t) t := by
          intro t ht
          let gExt : ℝ → E := fun s => closed (ξ (max 0 s))
          have hgExt_cont : Continuous gExt :=
            (closed.continuous.comp_continuousOn hadm.2.1).comp_continuous
              (continuous_const.max continuous_id) (fun s => le_max_left 0 s)
          have h1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, gExt s) (gExt t) t :=
            intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
              (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt
          have hgt : gExt t = closed (ξ t) := by simp [gExt, max_eq_right ht.1]
          rw [hgt] at h1
          have hnhds : Icc 0 T ∈ 𝓝[Ici t] t :=
            Filter.mem_of_superset (Ico_mem_nhdsGE ht.2)
              fun r hr => ⟨ht.1.trans hr.1, hr.2.le⟩
          have heq_on : EqOn ξ (fun r => x + ∫ s in (0 : ℝ)..r, gExt s) (Icc 0 T) := by
            intro r hr
            rw [hξ_closed r hr]
            congr 1
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le hr.1] at hs
            simp [gExt, max_eq_right hs.1]
          exact (h1.const_add x).hasDerivWithinAt.congr_of_eventuallyEq
            (Filter.mem_of_superset hnhds heq_on) (heq_on ⟨ht.1, ht.2.le⟩)
        have hlip : LipschitzWith ‖closed‖₊ closed := closed.lipschitzWith
        have heq := ODE_solution_unique (v := fun _ y => closed y) (fun _ => hlip)
          (hadm.2.1.mono Icc_subset_Ici_self) hξ_deriv hξopt_cont.continuousOn
          (fun t _ => (hξopt_deriv t).hasDerivWithinAt)
          (by rw [hadm.2.2 0 le_rfl, hξopt_0]; simp)
        exact heq ⟨hT, le_rfl⟩
      -- Finally, cover `Ici 0 = ⋃ n : ℕ, Icc 0 n` to conclude `u =ᵐ F ∘ ξopt` on `Ici 0`.
      have hIci_union : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ) := by
        ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
        exact ⟨fun ht => ⟨⌈t⌉₊, ht, Nat.le_ceil t⟩, fun ⟨_, ht, _⟩ => ht⟩
      rw [hIci_union, ae_restrict_iUnion_iff]
      intro n
      filter_upwards [hae_T n (Nat.cast_nonneg n), ae_restrict_mem measurableSet_Icc] with t ht hmem
      rw [ht, hξ_eq t hmem.1]
  -- Step 9: When `Q > 0`, prove `P > 0` and asymptotic stability `ξ t → 0`.
  have hQpos_imp : (∀ x ≠ 0, 0 < ⟪x, Q x⟫) →
      (∀ x ≠ 0, 0 < ⟪x, P x⟫) ∧
      ∀ ξ : ℝ → E, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ξ (closed (ξ t)) (Ici 0) t) →
        Tendsto ξ atTop (𝓝 0) := by
    intro hQpos
    have hPpos : ∀ x ≠ 0, 0 < ⟪x, P x⟫ := by
      intro x hx
      obtain ⟨_, ξopt, hadm_opt, hcost_opt, _⟩ := hmain_opt x
      have hQx : 0 < ⟪x, Q x⟫ := hQpos x hx
      have hcont_Q : ContinuousWithinAt (fun t => ⟪ξopt t, Q (ξopt t)⟫) (Ici 0) 0 :=
        (hadm_opt.2.1 0 le_rfl).inner
          (Q.continuous.continuousAt.comp_continuousWithinAt (hadm_opt.2.1 0 le_rfl))
      have hξopt0 : ξopt 0 = x := by rw [hadm_opt.2.2 0 le_rfl]; simp
      have hmem : {t | ⟪x, Q x⟫ / 2 < ⟪ξopt t, Q (ξopt t)⟫} ∈ 𝓝[Ici (0 : ℝ)] 0 :=
        hcont_Q (Ioi_mem_nhds (by dsimp only; rw [hξopt0]; linarith))
      obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hmem
      have hδ_pos : 0 < δ := hδ
      have hpos_int : ENNReal.ofReal ((⟪x, Q x⟫ / 2) * δ) ≤ cost (F ∘ ξopt) ξopt := by
        calc
          ENNReal.ofReal ((⟪x, Q x⟫ / 2) * δ)
              = ∫⁻ _t in Ico 0 δ, ENNReal.ofReal (⟪x, Q x⟫ / 2) ∂volume := by
                rw [setLIntegral_const, Real.volume_Ico, sub_zero,
                  ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ∫⁻ t in Ico 0 δ, ENNReal.ofReal
                (⟪(F ∘ ξopt) t, R ((F ∘ ξopt) t)⟫ + ⟪ξopt t, Q (ξopt t)⟫) ∂volume := by
                refine setLIntegral_mono' measurableSet_Ico fun t ht => ENNReal.ofReal_le_ofReal ?_
                have hlt : ⟪x, Q x⟫ / 2 < ⟪ξopt t, Q (ξopt t)⟫ := hδsub ht
                linarith [hlt, hRnn ((F ∘ ξopt) t)]
          _ ≤ cost (F ∘ ξopt) ξopt := lintegral_mono_set (fun t ht => ht.1)
      rw [hcost_opt] at hpos_int
      have hle := (ENNReal.ofReal_le_ofReal_iff (hP_nonneg x)).mp hpos_int
      have hprod : 0 < (⟪x, Q x⟫ / 2) * δ := by positivity
      linarith
    exact ⟨hPpos, fun ξ hξderiv =>
      lqr_closed_loop_tendsto_zero A B Q R Rinverse P hQpos hQnonneg hR hRnn hRright
        hP_adj hP_nonneg hPpos hP_are ξ hξderiv⟩
  exact ⟨flow, P, hisRiccati_flow, hflow_unique, hflow_mono, hP_tendsto, hP_adj, hP_nonneg,
    hP_are, hmain_opt, hQpos_imp⟩

end WantedExt.Analysis.LinearQuadraticInfiniteHorizonWanted
