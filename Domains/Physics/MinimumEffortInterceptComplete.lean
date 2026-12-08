/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Minimum-effort interception and proportional navigation

Proves the weighted minimum-effort optimal guidance theorem (`N > 0`) and its unweighted
proportional navigation specialization (`N = 3`) from S. He and C.-H. Lee (2018),
*Journal of Guidance, Control, and Dynamics* 41(7), 1624–1633, Section IV.A.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Physics

/-- Relative transverse displacement with initial state `(y₀, v₀)` at time `t₀`, constant target
acceleration `aT`, and interceptor acceleration command `u`, in integral form:
`y(t) = y₀ + v₀ (t - t₀) + (1 / 2) aT (t - t₀)² - ∫_{[t₀, t]} (t - τ) u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `y'' = aT - u` with `y(t₀) = y₀` and `y'(t₀) = v₀`. -/
public noncomputable def interceptDisplacement (t₀ y₀ v₀ aT : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ + v₀ * (t - t₀) + 1 / 2 * aT * (t - t₀) ^ 2 -
    ∫ τ in Icc t₀ t, (t - τ) * u τ

/-- Relative transverse velocity before interception, in integral form, for initial velocity `v₀`
at time `t₀`, constant target acceleration `aT`, and interceptor acceleration command `u`:
`v(t) = v₀ + aT (t - t₀) - ∫_{[t₀, t]} u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `v' = aT - u` with `v(t₀) = v₀`. -/
public noncomputable def interceptVelocity (t₀ v₀ aT : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  v₀ + aT * (t - t₀) - ∫ τ in Icc t₀ t, u τ

/-- The miss if the interceptor applies no further acceleration from time `t`. -/
public noncomputable def interceptZeroEffortMiss (t₀ tf y₀ v₀ aT : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  interceptDisplacement t₀ y₀ v₀ aT u t +
    interceptVelocity t₀ v₀ aT u t * (tf - t) + 1 / 2 * aT * (tf - t) ^ 2

/-- Acceleration effort with terminal weight `1 / (tf - t) ^ (N - 3)` over the interval
`[t₀, tf]`: `(1 / 2) ∫_{[t₀, tf]} u(t)² / (tf - t) ^ (N - 3) dt`. -/
public noncomputable def interceptEffort (t₀ tf N : ℝ) (u : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2 / (tf - t) ^ (N - 3)

/-- Measurable commands of finite weighted effort, with integrable terminal miss
and locally integrable acceleration before interception. -/
public def InterceptAdmissible (t₀ tf N : ℝ) (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc t₀ tf)) ∧
    IntegrableOn (fun t => u t ^ 2 / (tf - t) ^ (N - 3)) (Icc t₀ tf) ∧
    IntegrableOn (fun t => (tf - t) * u t) (Icc t₀ tf) ∧
    ∀ t ∈ Ico t₀ tf, IntegrableOn u (Icc t₀ t)

section Helpers

private lemma ae_mem_Ico_of_Icc {t₀ tf : ℝ} :
    ∀ᵐ t ∂(volume.restrict (Icc t₀ tf)), t ∈ Ico t₀ tf := by
  have hmem : ∀ᵐ t ∂(volume.restrict (Icc t₀ tf)), t ∈ Icc t₀ tf :=
    ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ t ∂(volume.restrict (Icc t₀ tf)), t ≠ tf := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ t ≠ tf} = {tf} := by ext t; simp
    rw [hsub, Measure.restrict_apply (measurableSet_singleton tf)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  filter_upwards [hmem, hne] with t ht hnt
  exact ⟨ht.1, lt_of_le_of_ne ht.2 hnt⟩

private lemma integrableOn_sub_rpow_pred {t₀ tf N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun t => (tf - t) ^ (N - 1)) (Icc t₀ tf) := by
  by_cases hle : t₀ ≤ tf
  · have h1 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1)) volume 0 (tf - t₀) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < N - 1)
    have h2 : IntervalIntegrable (fun t : ℝ => (tf - t) ^ (N - 1)) volume t₀ tf := by
      have := h1.comp_sub_left tf
      simpa only [sub_sub_cancel, sub_zero] using this.symm
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp h2
  · rw [Icc_eq_empty hle]
    exact integrableOn_empty

private lemma integral_Icc_sub_rpow_pred {t₀ tf t N : ℝ}
    (ht₀ : t₀ ≤ t) (hN : 0 < N) :
    ∫ τ in Icc t₀ t, (tf - τ) ^ (N - 1) =
      ((tf - t₀) ^ N - (tf - t) ^ N) / N := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₀]
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (N - 1)) tf]
  rw [integral_rpow (Or.inl (by linarith : -1 < N - 1))]
  have hN1 : N - 1 + 1 = N := by ring
  rw [hN1]

private lemma continuousOn_uN_Icc {t₀ tf t z₀ N : ℝ} (htf : t < tf) :
    ContinuousOn (fun τ => N * z₀ * (tf - τ) ^ (N - 2) / (tf - t₀) ^ N) (Icc t₀ t) := by
  have hpos : ∀ τ ∈ Icc t₀ t, tf - τ ≠ 0 := fun τ hτ => by linarith [hτ.2]
  exact (continuousOn_const.mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ =>
      Or.inl (hpos τ hτ))).div_const _

private lemma interceptZeroEffortMiss_eq_sub {t₀ tf y₀ v₀ aT : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : IntegrableOn u (Icc t₀ t)) :
    interceptZeroEffortMiss t₀ tf y₀ v₀ aT u t =
      (y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2) -
        ∫ τ in Icc t₀ t, (tf - τ) * u τ := by
  unfold interceptZeroEffortMiss interceptDisplacement interceptVelocity
  have hint_t : IntegrableOn (fun τ => (t - τ) * u τ) (Icc t₀ t) := by
    have hcont : ContinuousOn (fun τ => t - τ) (Icc t₀ t) := continuousOn_const.sub continuousOn_id
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact hu.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  have hint_const : IntegrableOn (fun τ => (tf - t) * u τ) (Icc t₀ t) := hu.const_mul (tf - t)
  have hsum :
      (∫ τ in Icc t₀ t, (t - τ) * u τ) + (∫ τ in Icc t₀ t, u τ) * (tf - t) =
        ∫ τ in Icc t₀ t, (tf - τ) * u τ := by
    rw [mul_comm (∫ τ in Icc t₀ t, u τ) (tf - t), ← integral_const_mul,
      ← integral_add hint_t hint_const]
    congr 1
    ext τ
    ring
  linarith

private lemma tendsto_sub_rpow_nhdsLT {tf p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => (tf - t) ^ p) (𝓝[<] tf) (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ => tf - t) (𝓝[<] tf) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => tf - t) tf := continuousAt_const.sub continuousAt_id
    have h1 : Tendsto (fun t : ℝ => tf - t) (𝓝[<] tf) (𝓝 (tf - tf)) :=
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tf))
    simpa only [sub_self] using h1
  have hrpow : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr (le_of_lt hp))
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (ne_of_gt hp)
  rw [← h0]
  exact hrpow.tendsto.comp hsub

end Helpers

/-- In a planar engagement linearized about the initial line of sight, with constant target
acceleration and fixed nondegenerate horizon `t₀ < tf`, the minimum-effort zero-miss command
is proportional navigation with ratio three. Its unique representative up to almost-everywhere
equality is `3 * z₀ * (tf - t) / (tf - t₀) ^ 3`; before interception its feedback form is
`3 * z(t) / (tf - t) ^ 2`, the ratio `z(t) / (tf - t) ^ 3` is constant, and both miss and
command tend to zero, with bounded command.

More generally, every `N > 0` gives the unique minimum of the weighted effort
`(1 / 2) * ∫ u(t)^2 / (tf - t)^(N - 3)` among zero-miss admissible commands. Its feedback
law is `N * z(t) / (tf - t)^2`, its error dynamics are `z' + N * z / (tf - t) = 0`, and
`z(t)` is proportional to `(tf - t)^N`. For `N > 3`, the terminal weight diverges and the
command tends to zero. The `N = 3` specialization is exactly the ordinary square-integrable
admissible class and unweighted effort.

Integral trajectories accommodate measurable commands. Weighted admissibility requires finite
weighted square integral, integrable terminal miss, and local integrability before `tf`;
it does not impose ordinary square integrability for arbitrary positive `N`. Uniqueness is
almost everywhere, and feedback and differential equations are asserted only before `tf`.

Source: S. He and C.-H. Lee, "Optimality of error dynamics in missile guidance problems",
Journal of Guidance, Control, and Dynamics 41(7), 1624–1633 (2018), Section IV.A,
equations (35)–(39). -/
public theorem minimumEffort_intercept_proportionalNavigation
    (t₀ tf y₀ v₀ aT N : ℝ) (horizon : t₀ < tf) (hN : 0 < N) :
    let z₀ := y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2
    let uN : ℝ → ℝ := fun t => N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N
    let y : (ℝ → ℝ) → ℝ → ℝ := interceptDisplacement t₀ y₀ v₀ aT
    let v : ℝ → ℝ := interceptVelocity t₀ v₀ aT uN
    let z : ℝ → ℝ := interceptZeroEffortMiss t₀ tf y₀ v₀ aT uN
    let J : (ℝ → ℝ) → ℝ := interceptEffort t₀ tf N
    InterceptAdmissible t₀ tf N uN ∧
    y uN tf = 0 ∧
    (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u →
      (y u tf = 0 ↔ ∫ t in Icc t₀ tf, (tf - t) * u t = z₀)) ∧
    (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u → y u tf = 0 →
      J uN ≤ J u ∧ (J u = J uN ↔ u =ᵐ[volume.restrict (Icc t₀ tf)] uN)) ∧
    (∀ t ∈ Ioo t₀ tf,
      HasDerivAt (y uN) (v t) t ∧ HasDerivAt v (aT - uN t) t ∧
        HasDerivAt z (-(tf - t) * uN t) t ∧
        HasDerivAt z (-N * z t / (tf - t)) t) ∧
    (∀ t ∈ Ico t₀ tf,
      uN t = N * z t / (tf - t) ^ (2 : ℕ) ∧
        z t = z₀ * ((tf - t) / (tf - t₀)) ^ N ∧
        z t / (tf - t) ^ N = z₀ / (tf - t₀) ^ N) ∧
    Tendsto z (𝓝[<] tf) (𝓝 0) ∧
    (N = 3 →
      (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u ↔
        MemLp u 2 (volume.restrict (Icc t₀ tf))) ∧
      (∀ u : ℝ → ℝ, J u = 1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2) ∧
      (∀ t ∈ Icc t₀ tf, uN t = 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ)) ∧
      (∀ t ∈ Ico t₀ tf,
        uN t = 3 * z t / (tf - t) ^ (2 : ℕ) ∧
          z t / (tf - t) ^ (3 : ℕ) = z₀ / (tf - t₀) ^ (3 : ℕ)) ∧
      (∃ B : ℝ, ∀ t ∈ Icc t₀ tf, |uN t| ≤ B) ∧
      Tendsto uN (𝓝[<] tf) (𝓝 0)) ∧
    (3 < N →
      Tendsto (fun t : ℝ => 1 / (tf - t) ^ (N - 3)) (𝓝[<] tf) atTop ∧
        Tendsto uN (𝓝[<] tf) (𝓝 0)) := by
  intro z₀ uN y v z J
  have hT_pos : 0 < tf - t₀ := sub_pos.mpr horizon
  have hTN_pos : 0 < (tf - t₀) ^ N := Real.rpow_pos_of_pos hT_pos N
  have hTN_ne : (tf - t₀) ^ N ≠ 0 := ne_of_gt hTN_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN
  -- Key pointwise identities on Ico t₀ tf
  let c : ℝ := N * z₀ / (tf - t₀) ^ N
  have huN_eq : ∀ t, uN t = c * (tf - t) ^ (N - 2) := fun t => by
    simp only [uN, c]
    ring
  have htuN_eq : ∀ t ∈ Ico t₀ tf, (tf - t) * uN t = c * (tf - t) ^ (N - 1) := by
    intro t ht
    have hpos : 0 < tf - t := sub_pos.mpr ht.2
    rw [huN_eq, ← mul_assoc, mul_comm (tf - t) c, mul_assoc]
    congr 1
    nth_rw 1 [← Real.rpow_one (tf - t)]
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have huN_sq_div : ∀ t ∈ Ico t₀ tf,
      uN t ^ 2 / (tf - t) ^ (N - 3) = c ^ 2 * (tf - t) ^ (N - 1) := by
    intro t ht
    have hpos : 0 < tf - t := sub_pos.mpr ht.2
    rw [huN_eq, mul_pow, mul_div_assoc]
    congr 1
    rw [← Real.rpow_natCast ((tf - t) ^ (N - 2)) 2, ← Real.rpow_mul (le_of_lt hpos),
      ← Real.rpow_sub hpos]
    congr 1
    push_cast
    ring
  have huN_div_w : ∀ t ∈ Ico t₀ tf,
      uN t / (tf - t) ^ (N - 3) = c * (tf - t) := by
    intro t ht
    have hpos : 0 < tf - t := sub_pos.mpr ht.2
    rw [huN_eq, mul_div_assoc, ← Real.rpow_sub hpos]
    have hexp : N - 2 - (N - 3) = 1 := by ring
    rw [hexp, Real.rpow_one]
  -- Basic integrability of (tf - t)^(N - 1)
  have hint_rpow : IntegrableOn (fun t => (tf - t) ^ (N - 1)) (Icc t₀ tf) :=
    integrableOn_sub_rpow_pred hN
  -- 1. Admissibility of uN
  have huN_meas : AEStronglyMeasurable uN (volume.restrict (Icc t₀ tf)) := by
    have hm : Measurable uN := by
      unfold uN
      fun_prop
    exact hm.aestronglyMeasurable
  have huN_int_sq : IntegrableOn (fun t => uN t ^ 2 / (tf - t) ^ (N - 3)) (Icc t₀ tf) := by
    refine Integrable.congr (hint_rpow.const_mul (c ^ 2)) ?_
    filter_upwards [ae_mem_Ico_of_Icc] with t ht
    exact (huN_sq_div t ht).symm
  have huN_int_miss : IntegrableOn (fun t => (tf - t) * uN t) (Icc t₀ tf) := by
    refine Integrable.congr (hint_rpow.const_mul c) ?_
    filter_upwards [ae_mem_Ico_of_Icc] with t ht
    exact (htuN_eq t ht).symm
  have huN_loc_int : ∀ t ∈ Ico t₀ tf, IntegrableOn uN (Icc t₀ t) := fun t ht =>
    (continuousOn_uN_Icc ht.2).integrableOn_Icc
  have huN_adm : InterceptAdmissible t₀ tf N uN :=
    ⟨huN_meas, huN_int_sq, huN_int_miss, huN_loc_int⟩
  -- Integral of (tf - τ) * uN τ on [t₀, t] for t ∈ [t₀, tf]
  have hint_uN_miss_t : ∀ t ∈ Icc t₀ tf,
      ∫ τ in Icc t₀ t, (tf - τ) * uN τ =
        z₀ * (1 - ((tf - t) / (tf - t₀)) ^ N) := by
    intro t ht
    have hcongr :
        ∫ τ in Icc t₀ t, (tf - τ) * uN τ =
          ∫ τ in Icc t₀ t, c * (tf - τ) ^ (N - 1) := by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ tf := by
        rw [ae_iff]
        have hsub : {τ : ℝ | ¬ τ ≠ tf} = {tf} := by ext τ; simp
        rw [hsub]
        exact Real.volume_singleton
      filter_upwards [hne] with τ hntf hτ
      exact htuN_eq τ ⟨hτ.1, lt_of_le_of_ne (le_trans hτ.2 ht.2) hntf⟩
    rw [hcongr, integral_const_mul, integral_Icc_sub_rpow_pred ht.1 hN]
    rw [Real.div_rpow (sub_nonneg.mpr ht.2) (le_of_lt hT_pos)]
    simp only [c]
    field_simp [hN_ne, hTN_ne]
  -- 2. y uN tf = 0
  have hy_uN_tf : y uN tf = 0 := by
    have h1 := hint_uN_miss_t tf ⟨le_of_lt horizon, le_refl tf⟩
    rw [sub_self, zero_div, Real.zero_rpow hN_ne, sub_zero, mul_one] at h1
    unfold y interceptDisplacement
    dsimp only [z₀] at h1 ⊢
    linarith
  -- 3. Zero-miss characterization
  have hy_iff : ∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u →
      (y u tf = 0 ↔ ∫ t in Icc t₀ tf, (tf - t) * u t = z₀) := by
    intro u _
    unfold y interceptDisplacement
    dsimp only [z₀]
    constructor <;> intro h <;> linarith
  -- 4. Optimality & a.e. uniqueness
  have hopt : ∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u → y u tf = 0 →
      J uN ≤ J u ∧ (J u = J uN ↔ u =ᵐ[volume.restrict (Icc t₀ tf)] uN) := by
    intro u hu hyu
    have hint_u : ∫ t in Icc t₀ tf, (tf - t) * u t = z₀ := (hy_iff u hu).mp hyu
    have hint_uN : ∫ t in Icc t₀ tf, (tf - t) * uN t = z₀ := (hy_iff uN huN_adm).mp hy_uN_tf
    have hcross_ae :
        (fun t => 2 * uN t * (u t - uN t) / (tf - t) ^ (N - 3)) =ᵐ[volume.restrict (Icc t₀ tf)]
          fun t => (2 * c) * ((tf - t) * u t - (tf - t) * uN t) := by
      filter_upwards [ae_mem_Ico_of_Icc] with t ht
      have h1 := huN_div_w t ht
      calc 2 * uN t * (u t - uN t) / (tf - t) ^ (N - 3)
          = 2 * (uN t / (tf - t) ^ (N - 3)) * (u t - uN t) := by ring
        _ = 2 * (c * (tf - t)) * (u t - uN t) := by rw [h1]
        _ = (2 * c) * ((tf - t) * u t - (tf - t) * uN t) := by ring
    have hcross_int :
        IntegrableOn (fun t => 2 * uN t * (u t - uN t) / (tf - t) ^ (N - 3)) (Icc t₀ tf) := by
      have hsub_int : Integrable (fun t => (tf - t) * u t - (tf - t) * uN t)
          (volume.restrict (Icc t₀ tf)) := hu.2.2.1.sub huN_adm.2.2.1
      refine Integrable.congr (hsub_int.const_mul (2 * c)) ?_
      filter_upwards [hcross_ae] with t ht
      exact ht.symm
    have hcross_zero :
        ∫ t in Icc t₀ tf, 2 * uN t * (u t - uN t) / (tf - t) ^ (N - 3) = 0 := by
      rw [integral_congr_ae hcross_ae, integral_const_mul,
        integral_sub hu.2.2.1 huN_adm.2.2.1, hint_u, hint_uN, sub_self, mul_zero]
    have hdiff_ae :
        (fun t => (u t - uN t) ^ 2 / (tf - t) ^ (N - 3)) =ᵐ[volume.restrict (Icc t₀ tf)]
          fun t => (u t ^ 2 / (tf - t) ^ (N - 3) - uN t ^ 2 / (tf - t) ^ (N - 3)) -
            2 * uN t * (u t - uN t) / (tf - t) ^ (N - 3) := by
      filter_upwards with t
      ring
    have hsub_sq_int :
        Integrable (fun t => u t ^ 2 / (tf - t) ^ (N - 3) - uN t ^ 2 / (tf - t) ^ (N - 3))
          (volume.restrict (Icc t₀ tf)) := hu.2.1.sub huN_adm.2.1
    have hdiff_int :
        IntegrableOn (fun t => (u t - uN t) ^ 2 / (tf - t) ^ (N - 3)) (Icc t₀ tf) :=
      Integrable.congr (hsub_sq_int.sub hcross_int) hdiff_ae.symm
    have hdiff_nonneg :
        0 ≤ᵐ[volume.restrict (Icc t₀ tf)]
          fun t => (u t - uN t) ^ 2 / (tf - t) ^ (N - 3) := by
      filter_upwards [ae_mem_Ico_of_Icc] with t ht
      exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt ht.2)) _)
    have hJ_diff :
        J u - J uN = 1 / 2 * ∫ t in Icc t₀ tf, (u t - uN t) ^ 2 / (tf - t) ^ (N - 3) := by
      unfold J interceptEffort
      rw [integral_congr_ae hdiff_ae,
        integral_sub hsub_sq_int hcross_int,
        integral_sub hu.2.1 huN_adm.2.1, hcross_zero, sub_zero]
      ring
    have hnonneg_int :
        0 ≤ ∫ t in Icc t₀ tf, (u t - uN t) ^ 2 / (tf - t) ^ (N - 3) :=
      integral_nonneg_of_ae hdiff_nonneg
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hEq
      have hzero : ∫ t in Icc t₀ tf, (u t - uN t) ^ 2 / (tf - t) ^ (N - 3) = 0 := by
        linarith
      have hae0 :
          (fun t => (u t - uN t) ^ 2 / (tf - t) ^ (N - 3)) =ᵐ[volume.restrict (Icc t₀ tf)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hzero
      filter_upwards [hae0, ae_mem_Ico_of_Icc] with t ht hIco
      have hw_pos : 0 < (tf - t) ^ (N - 3) :=
        Real.rpow_pos_of_pos (sub_pos.mpr hIco.2) (N - 3)
      have hsq : (u t - uN t) ^ 2 = 0 := (div_eq_zero_iff.mp ht).resolve_right (ne_of_gt hw_pos)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hae
      have hzero_ae :
          (fun t => (u t - uN t) ^ 2 / (tf - t) ^ (N - 3)) =ᵐ[volume.restrict (Icc t₀ tf)]
            fun _ => (0 : ℝ) := by
        filter_upwards [hae] with t ht
        simp [ht]
      have hsub0 : J u - J uN = 0 := by
        rw [hJ_diff, integral_congr_ae hzero_ae, integral_zero, mul_zero]
      exact sub_eq_zero.mp hsub0
  -- 6. Explicit formula for z, feedback law, and constant ratio on Ico t₀ tf
  have hz_formula : ∀ t ∈ Ico t₀ tf,
      uN t = N * z t / (tf - t) ^ (2 : ℕ) ∧
        z t = z₀ * ((tf - t) / (tf - t₀)) ^ N ∧
        z t / (tf - t) ^ N = z₀ / (tf - t₀) ^ N := by
    intro t ht
    have hpos : 0 < tf - t := sub_pos.mpr ht.2
    have hne : tf - t ≠ 0 := ne_of_gt hpos
    have hz_eq : z t = z₀ * ((tf - t) / (tf - t₀)) ^ N := by
      have h1 := interceptZeroEffortMiss_eq_sub (t₀ := t₀) (tf := tf) (y₀ := y₀) (v₀ := v₀)
        (aT := aT) (huN_loc_int t ht)
      have h2 := hint_uN_miss_t t ⟨ht.1, le_of_lt ht.2⟩
      change z t = z₀ - ∫ τ in Icc t₀ t, (tf - τ) * uN τ at h1
      rw [h1, h2]
      ring
    have hratio : z t / (tf - t) ^ N = z₀ / (tf - t₀) ^ N := by
      rw [hz_eq, Real.div_rpow (le_of_lt hpos) (le_of_lt hT_pos)]
      have hr_ne : (tf - t) ^ N ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos N)
      field_simp [hr_ne, hTN_ne]
    have hfb : uN t = N * z t / (tf - t) ^ (2 : ℕ) := by
      rw [hz_eq, Real.div_rpow (le_of_lt hpos) (le_of_lt hT_pos)]
      unfold uN
      have hsub : (tf - t) ^ N / (tf - t) ^ (2 : ℕ) = (tf - t) ^ (N - 2) := by
        rw [← Real.rpow_natCast (tf - t) 2, ← Real.rpow_sub hpos]
        norm_num
      calc N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N
          = N * z₀ * ((tf - t) ^ N / (tf - t) ^ (2 : ℕ)) / (tf - t₀) ^ N := by rw [hsub]
        _ = N * (z₀ * ((tf - t) ^ N / (tf - t₀) ^ N)) / (tf - t) ^ (2 : ℕ) := by ring
    exact ⟨hfb, hz_eq, hratio⟩
  -- 5. Derivatives on Ioo t₀ tf
  have hderivs : ∀ t ∈ Ioo t₀ tf,
      HasDerivAt (y uN) (v t) t ∧ HasDerivAt v (aT - uN t) t ∧
        HasDerivAt z (-(tf - t) * uN t) t ∧
        HasDerivAt z (-N * z t / (tf - t)) t := by
    intro t ht
    have hIoo_mem : Ioo t₀ tf ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hcont_uN_Ioo : ContinuousOn uN (Ioo t₀ tf) := by
      have hpos : ∀ τ ∈ Ioo t₀ tf, tf - τ ≠ 0 := fun τ hτ => by linarith [hτ.2]
      exact (continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ =>
          Or.inl (hpos τ hτ))).div_const _
    have hcontAt_uN : ContinuousAt uN t := hcont_uN_Ioo.continuousAt hIoo_mem
    have hInt_uN_nhds : ∀ s ∈ Ioo t₀ tf, IntervalIntegrable uN volume t₀ s := fun s hs =>
      (continuousOn_uN_Icc hs.2).intervalIntegrable_of_Icc (le_of_lt hs.1)
    have hsm_uN : StronglyMeasurableAtFilter uN (𝓝 t) volume := by
      have h1 := hcont_uN_Ioo.stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
        measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr hIoo_mem] at h1
    have hFTC_uN : HasDerivAt (fun s => ∫ τ in t₀..s, uN τ) (uN t) t :=
      intervalIntegral.integral_hasDerivAt_right (hInt_uN_nhds t ht) hsm_uN hcontAt_uN
    have hv_eq_ev : v =ᶠ[𝓝 t] fun s => v₀ + aT * (s - t₀) - ∫ τ in t₀..s, uN τ := by
      filter_upwards [hIoo_mem] with s hs
      unfold v interceptVelocity
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hs.1)]
    have hdv : HasDerivAt v (aT - uN t) t := by
      have hlin : HasDerivAt (fun s => v₀ + aT * (s - t₀)) aT t := by
        have h1 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
        have h2 : HasDerivAt (fun s => aT * (s - t₀)) aT t := by
          simpa using h1.const_mul aT
        exact h2.const_add v₀
      exact (hlin.sub hFTC_uN).congr_of_eventuallyEq hv_eq_ev
    -- Derivative of y uN
    have hcont_tau_uN_Ioo : ContinuousOn (fun τ => τ * uN τ) (Ioo t₀ tf) :=
      continuousOn_id.mul hcont_uN_Ioo
    have hInt_tau_uN : IntervalIntegrable (fun τ => τ * uN τ) volume t₀ t :=
      (continuousOn_id.mul (continuousOn_uN_Icc ht.2)).intervalIntegrable_of_Icc (le_of_lt ht.1)
    have hsm_tau_uN : StronglyMeasurableAtFilter (fun τ => τ * uN τ) (𝓝 t) volume := by
      have h1 := hcont_tau_uN_Ioo.stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
        measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr hIoo_mem] at h1
    have hFTC_tau_uN : HasDerivAt (fun s => ∫ τ in t₀..s, τ * uN τ) (t * uN t) t :=
      intervalIntegral.integral_hasDerivAt_right hInt_tau_uN hsm_tau_uN
        (continuousAt_id.mul hcontAt_uN)
    have hy_eq_ev : y uN =ᶠ[𝓝 t] fun s =>
        y₀ + v₀ * (s - t₀) + 1 / 2 * aT * (s - t₀) ^ 2 -
          (s * (∫ τ in t₀..s, uN τ) - ∫ τ in t₀..s, τ * uN τ) := by
      filter_upwards [hIoo_mem] with s hs
      unfold y interceptDisplacement
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hs.1)]
      have h1 : IntervalIntegrable (fun τ => s * uN τ) volume t₀ s :=
        (hInt_uN_nhds s hs).const_mul s
      have h2 : IntervalIntegrable (fun τ => τ * uN τ) volume t₀ s :=
        (continuousOn_id.mul (continuousOn_uN_Icc hs.2)).intervalIntegrable_of_Icc (le_of_lt hs.1)
      have hsub : (fun τ => (s - τ) * uN τ) = fun τ => s * uN τ - τ * uN τ := by ext τ; ring
      rw [hsub, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    have hdy : HasDerivAt (y uN) (v t) t := by
      have hpoly : HasDerivAt (fun s => y₀ + v₀ * (s - t₀) + 1 / 2 * aT * (s - t₀) ^ 2)
          (v₀ + aT * (t - t₀)) t := by
        have h1 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
        have h2 : HasDerivAt (fun s => v₀ * (s - t₀)) v₀ t := by
          simpa using h1.const_mul v₀
        have h3 : HasDerivAt (fun s => (s - t₀) ^ 2) (2 * (t - t₀)) t := by
          have hp := h1.pow 2
          convert hp using 1
          ring
        have h4 : HasDerivAt (fun s => 1 / 2 * aT * (s - t₀) ^ 2) (aT * (t - t₀)) t := by
          have := h3.const_mul (1 / 2 * aT)
          convert this using 1
          ring
        exact (h2.const_add y₀).add h4
      have hprod : HasDerivAt (fun s => s * (∫ τ in t₀..s, uN τ) - ∫ τ in t₀..s, τ * uN τ)
          (∫ τ in t₀..t, uN τ) t := by
        have hp := (hasDerivAt_id' t).mul hFTC_uN
        have hsub := hp.sub hFTC_tau_uN
        convert hsub using 1
        ring
      have hvt : v t = v₀ + aT * (t - t₀) - ∫ τ in t₀..t, uN τ := by
        unfold v interceptVelocity
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt ht.1)]
      rw [hvt]
      exact (hpoly.sub hprod).congr_of_eventuallyEq hy_eq_ev
    -- Derivative of z
    have hcont_miss_Ioo : ContinuousOn (fun τ => (tf - τ) * uN τ) (Ioo t₀ tf) :=
      (continuousOn_const.sub continuousOn_id).mul hcont_uN_Ioo
    have hInt_miss : IntervalIntegrable (fun τ => (tf - τ) * uN τ) volume t₀ t :=
      ((continuousOn_const.sub continuousOn_id).mul
        (continuousOn_uN_Icc ht.2)).intervalIntegrable_of_Icc (le_of_lt ht.1)
    have hsm_miss : StronglyMeasurableAtFilter (fun τ => (tf - τ) * uN τ) (𝓝 t) volume := by
      have h1 := hcont_miss_Ioo.stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
        measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr hIoo_mem] at h1
    have hFTC_miss : HasDerivAt (fun s => ∫ τ in t₀..s, (tf - τ) * uN τ)
        ((tf - t) * uN t) t :=
      intervalIntegral.integral_hasDerivAt_right hInt_miss hsm_miss
        ((continuousAt_const.sub continuousAt_id).mul hcontAt_uN)
    have hz_eq_ev : z =ᶠ[𝓝 t] fun s => z₀ - ∫ τ in t₀..s, (tf - τ) * uN τ := by
      filter_upwards [hIoo_mem] with s hs
      have h1 := interceptZeroEffortMiss_eq_sub (t₀ := t₀) (tf := tf) (y₀ := y₀) (v₀ := v₀)
        (aT := aT) (huN_loc_int s ⟨le_of_lt hs.1, hs.2⟩)
      change z s = z₀ - ∫ τ in Icc t₀ s, (tf - τ) * uN τ at h1
      rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hs.1)]
    have hdz1 : HasDerivAt z (-(tf - t) * uN t) t := by
      have hsub := (hasDerivAt_const t z₀).sub hFTC_miss
      have hsub' : HasDerivAt (fun s => z₀ - ∫ τ in t₀..s, (tf - τ) * uN τ)
          (-(tf - t) * uN t) t := by
        convert hsub using 1
        ring
      exact hsub'.congr_of_eventuallyEq hz_eq_ev
    have hdz2 : HasDerivAt z (-N * z t / (tf - t)) t := by
      have hfb := (hz_formula t ⟨le_of_lt ht.1, ht.2⟩).1
      have hne : tf - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
      convert hdz1 using 1
      rw [hfb]
      field_simp [hne]
    exact ⟨hdy, hdv, hdz1, hdz2⟩
  -- 7. Tendsto z (𝓝[<] tf) (𝓝 0)
  have hz_tendsto : Tendsto z (𝓝[<] tf) (𝓝 0) := by
    have hev : z =ᶠ[𝓝[<] tf] fun t => (z₀ / (tf - t₀) ^ N) * (tf - t) ^ N := by
      have hmem : Ioo t₀ tf ∈ 𝓝[<] tf := Ioo_mem_nhdsLT horizon
      filter_upwards [hmem] with t ht
      rw [(hz_formula t ⟨le_of_lt ht.1, ht.2⟩).2.1,
        Real.div_rpow (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt hT_pos)]
      ring
    have hlim : Tendsto (fun t => (z₀ / (tf - t₀) ^ N) * (tf - t) ^ N) (𝓝[<] tf) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_sub_rpow_nhdsLT hN).const_mul (z₀ / (tf - t₀) ^ N)
    exact hlim.congr' hev.symm
  -- 8. N = 3 specialization
  have hN3 : N = 3 →
      (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u ↔
        MemLp u 2 (volume.restrict (Icc t₀ tf))) ∧
      (∀ u : ℝ → ℝ, J u = 1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2) ∧
      (∀ t ∈ Icc t₀ tf, uN t = 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ)) ∧
      (∀ t ∈ Ico t₀ tf,
        uN t = 3 * z t / (tf - t) ^ (2 : ℕ) ∧
          z t / (tf - t) ^ (3 : ℕ) = z₀ / (tf - t₀) ^ (3 : ℕ)) ∧
      (∃ B : ℝ, ∀ t ∈ Icc t₀ tf, |uN t| ≤ B) ∧
      Tendsto uN (𝓝[<] tf) (𝓝 0) := by
    intro h3
    have hsub3 : N - 3 = 0 := by linarith
    have hsub2 : N - 2 = 1 := by linarith
    have hmem_iff : ∀ u : ℝ → ℝ,
        InterceptAdmissible t₀ tf N u ↔ MemLp u 2 (volume.restrict (Icc t₀ tf)) := by
      intro u
      constructor
      · intro hu
        have hsq : Integrable (fun t => u t ^ 2) (volume.restrict (Icc t₀ tf)) := by
          have h1 : IntegrableOn (fun t => u t ^ 2) (Icc t₀ tf) := by
            simpa only [hsub3, Real.rpow_zero, div_one] using hu.2.1
          exact h1
        exact (memLp_two_iff_integrable_sq hu.1).mpr hsq
      · intro hlp
        have hm : AEStronglyMeasurable u (volume.restrict (Icc t₀ tf)) := hlp.aestronglyMeasurable
        have hsq : IntegrableOn (fun t => u t ^ 2 / (tf - t) ^ (N - 3)) (Icc t₀ tf) := by
          have h1 : IntegrableOn (fun t => u t ^ 2) (Icc t₀ tf) :=
            (memLp_two_iff_integrable_sq hm).mp hlp
          simpa only [hsub3, Real.rpow_zero, div_one] using h1
        have hint_u : IntegrableOn u (Icc t₀ tf) :=
          hlp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
        have hint_miss : IntegrableOn (fun t => (tf - t) * u t) (Icc t₀ tf) := by
          have hcont : ContinuousOn (fun t => tf - t) (Icc t₀ tf) :=
            continuousOn_const.sub continuousOn_id
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
          exact hint_u.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc hC)
        have hloc : ∀ t ∈ Ico t₀ tf, IntegrableOn u (Icc t₀ t) := fun t ht =>
          hint_u.mono_set (Icc_subset_Icc_right (le_of_lt ht.2))
        exact ⟨hm, hsq, hint_miss, hloc⟩
    have hJ3 : ∀ u : ℝ → ℝ, J u = 1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2 := fun u => by
      simp only [J, interceptEffort, hsub3, Real.rpow_zero, div_one]
    have huN3 : ∀ t ∈ Icc t₀ tf, uN t = 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ) := by
      intro t _
      change N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N = 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ)
      rw [hsub2, Real.rpow_one, h3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hfb3 : ∀ t ∈ Ico t₀ tf,
        uN t = 3 * z t / (tf - t) ^ (2 : ℕ) ∧
          z t / (tf - t) ^ (3 : ℕ) = z₀ / (tf - t₀) ^ (3 : ℕ) := by
      intro t ht
      have h := hz_formula t ht
      refine ⟨by simpa [h3] using h.1, ?_⟩
      have h3r := h.2.2
      rw [h3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at h3r
      exact h3r
    have hbdd : ∃ B : ℝ, ∀ t ∈ Icc t₀ tf, |uN t| ≤ B := by
      refine ⟨|3 * z₀ / (tf - t₀) ^ (3 : ℕ)| * (tf - t₀), fun t ht => ?_⟩
      rw [huN3 t ht, show 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ) =
        (3 * z₀ / (tf - t₀) ^ (3 : ℕ)) * (tf - t) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg _)
    have htend3 : Tendsto uN (𝓝[<] tf) (𝓝 0) := by
      have hfun : uN = fun t => c * (tf - t) ^ (1 : ℝ) := by
        ext t; rw [huN_eq, hsub2]
      rw [hfun]
      simpa only [mul_zero] using (tendsto_sub_rpow_nhdsLT zero_lt_one).const_mul c
    exact ⟨hmem_iff, hJ3, huN3, hfb3, hbdd, htend3⟩
  -- 9. 3 < N specialization
  have hNgt3 : 3 < N →
      Tendsto (fun t : ℝ => 1 / (tf - t) ^ (N - 3)) (𝓝[<] tf) atTop ∧
        Tendsto uN (𝓝[<] tf) (𝓝 0) := by
    intro hgt
    have hp3 : 0 < N - 3 := by linarith
    have hp2 : 0 < N - 2 := by linarith
    have hw_tend : Tendsto (fun t : ℝ => (tf - t) ^ (N - 3)) (𝓝[<] tf) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_sub_rpow_nhdsLT hp3, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht) (N - 3)
    have hdiv_tend : Tendsto (fun t : ℝ => 1 / (tf - t) ^ (N - 3)) (𝓝[<] tf) atTop := by
      convert Tendsto.inv_tendsto_nhdsGT_zero hw_tend using 1
      ext t
      rw [one_div]
      rfl
    have huN_tend : Tendsto uN (𝓝[<] tf) (𝓝 0) := by
      have hfun : uN = fun t => c * (tf - t) ^ (N - 2) := funext huN_eq
      rw [hfun]
      simpa only [mul_zero] using (tendsto_sub_rpow_nhdsLT hp2).const_mul c
    exact ⟨hdiv_tend, huN_tend⟩
  exact ⟨huN_adm, hy_uN_tf, hy_iff, hopt, hderivs, hz_formula, hz_tendsto, hN3, hNgt3⟩

end WantedExt.Physics
