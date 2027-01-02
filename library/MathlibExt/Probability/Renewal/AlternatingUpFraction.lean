/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.AlternatingAvailability

import Mathlib.Tactic.FieldSimp

/-! # Long-run fraction of up time of an alternating renewal process -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Reliability.AlternatingRenewal

/-- `[0, t]` and `[0, t)` cut the same length out of any set, since they differ by a null set. -/
private theorem real_Icc_inter (t : ℝ) (S : Set ℝ) :
    volume.real (Icc 0 t ∩ S) = volume.real (Ico 0 t ∩ S) :=
  measureReal_congr (ae_eq_set_inter Ico_ae_eq_Icc.symm .rfl)

/-- Integrable i.i.d. cycles with positive mean length have cycle ends tending to infinity,
almost surely. -/
private theorem ae_tendsto_cycleEnd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (U D : ℕ → Ω → ℝ)
    (hind : iIndepFun (fun n ω => (U n ω, D n ω)) P)
    (hident : ∀ n, IdentDistrib (fun ω => (U n ω, D n ω)) (fun ω => (U 0 ω, D 0 ω)) P P)
    (hiU : Integrable (U 0) P) (hiD : Integrable (D 0) P)
    (hc : 0 < (∫ ω, U 0 ω ∂P) + (∫ ω, D 0 ω ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (cycleEnd (fun n => U n ω) (fun n => D n ω)) atTop atTop := by
  have hpair : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hc' := strong_law_ae_real (fun n ω => U n ω + D n ω) (hiU.add hiD)
    (fun _ _ h => (hind.indepFun h).comp hpair hpair) (fun n => (hident n).comp hpair)
  filter_upwards [hc'] with ω hcω
  rw [integral_add hiU hiD] at hcω
  apply (tendsto_natCast_atTop_atTop.atTop_mul_pos hc hcω).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (n : ℝ) * (cycleEnd (fun n => U n ω) (fun n => D n ω) n / (n : ℝ)) = _
  field_simp

/-- Turns an almost sure limit of the clipped uptime sum divided by `t` into the same limit for the
length of the up set in `[0, t]`, divided by `t`. -/
private theorem ae_tendsto_volume_of_upTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (U D : ℕ → Ω → ℝ) {L : ℝ}
    (hU : ∀ n, ∀ᵐ ω ∂P, 0 ≤ U n ω) (hD : ∀ n, ∀ᵐ ω ∂P, 0 ≤ D n ω)
    (hT : ∀ᵐ ω ∂P, Tendsto (cycleEnd (fun n => U n ω) (fun n => D n ω)) atTop atTop)
    (h : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => upTime (fun n => U n ω) (fun n => D n ω) t / t)
      atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩
        ⋃ i, Ico (cycleEnd (fun n => U n ω) (fun n => D n ω) i)
          (cycleEnd (fun n => U n ω) (fun n => D n ω) i + U i ω)) / t) atTop (𝓝 L) := by
  rw [← ae_all_iff] at hU hD
  filter_upwards [hU, hD, hT, h] with ω hUω hDω hTω hω
  refine hω.congr fun t => ?_
  rw [real_Icc_inter, upTime_eq_volume hUω hDω hTω]

/-- Exponential durations are almost surely nonnegative. -/
private theorem ae_nonneg_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hX : HasLaw X (expMeasure r) P) : ∀ᵐ ω ∂P, 0 ≤ X ω :=
  (hX.ae_iff (measurableSet_setOfPred.mp measurableSet_Ici)).mpr (ae_nonneg_gammaMeasure 1 r)

/-- **Long-run fraction of up time of an alternating renewal process.** Number the cycles from
`0`. A component is up on `[T n, T n + U n)` and down on `[T n + U n, T (n + 1))`, where
`T n = cycleEnd U D n` is the sum of `U i + D i` over `i < n`, so `T 0 = 0`. Write `R(t)` for the
Lebesgue length of the up set inside `[0, t]`.

1. Let the pairs `(U n, D n)` be independent and identically distributed, with `U n ≥ 0` and
   `D n ≥ 0` almost surely, `U 0` and `D 0` integrable, and
   `m_u + m_d > 0` for `m_u = E[U 0]` and `m_d = E[D 0]`. Within a pair, `U n` and `D n` may be
   dependent. Then, almost surely, `R(t) / t` tends to `m_u / (m_u + m_d)` as `t → ∞`.
2. If moreover `U 0` is exponential of rate `λ > 0` and `D 0` exponential of rate `μ > 0` (in
   place of the nonnegativity, integrability and positivity hypotheses of part 1, which then
   hold), the limit is `μ / (λ + μ)`.
3. A component that is up on all of `[0, ∞)` is up for the fraction `1` of `[0, t]` at every
   `t > 0`.
4. A component that is up exactly on `[0, u)`, for a finite first failure time `u ≥ 0`, is up
   for a fraction of `[0, t]` that tends to `0` as `t → ∞`.

For `t ≤ 0` the fractions use Lean's division (by `0` it gives `0`); only `t > 0` and the limit
`t → ∞` matter. -/
theorem longRun_upFraction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (∀ U D : ℕ → Ω → ℝ, iIndepFun (fun n ω => (U n ω, D n ω)) P →
      (∀ n, IdentDistrib (fun ω => (U n ω, D n ω)) (fun ω => (U 0 ω, D 0 ω)) P P) →
      (∀ n, ∀ᵐ ω ∂P, 0 ≤ U n ω) → (∀ n, ∀ᵐ ω ∂P, 0 ≤ D n ω) →
      Integrable (U 0) P → Integrable (D 0) P →
      0 < (∫ ω, U 0 ω ∂P) + (∫ ω, D 0 ω ∂P) →
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩
          ⋃ i, Ico (cycleEnd (fun n => U n ω) (fun n => D n ω) i)
            (cycleEnd (fun n => U n ω) (fun n => D n ω) i + U i ω)) / t)
        atTop (𝓝 ((∫ ω, U 0 ω ∂P) / ((∫ ω, U 0 ω ∂P) + (∫ ω, D 0 ω ∂P))))) ∧
    (∀ (U D : ℕ → Ω → ℝ) (fail repair : ℝ), 0 < fail → 0 < repair →
      iIndepFun (fun n ω => (U n ω, D n ω)) P →
      (∀ n, IdentDistrib (fun ω => (U n ω, D n ω)) (fun ω => (U 0 ω, D 0 ω)) P P) →
      HasLaw (U 0) (expMeasure fail) P → HasLaw (D 0) (expMeasure repair) P →
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩
          ⋃ i, Ico (cycleEnd (fun n => U n ω) (fun n => D n ω) i)
            (cycleEnd (fun n => U n ω) (fun n => D n ω) i + U i ω)) / t)
        atTop (𝓝 (repair / (fail + repair)))) ∧
    (∀ t : ℝ, 0 < t → volume.real (Icc 0 t ∩ Ici 0) / t = 1) ∧
    (∀ u : ℝ, 0 ≤ u →
      Tendsto (fun t : ℝ => volume.real (Icc 0 t ∩ Ico 0 u) / t) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U D hind hident hU hD hiU hiD hc
    exact ae_tendsto_volume_of_upTime U D hU hD
      (ae_tendsto_cycleEnd U D hind hident hiU hiD hc)
      (ae_tendsto_upTime_div U D hind hident hU hD hiU hiD hc)
  · intro U D fail repair hfail hrepair hind hident hu hd
    have hiU := hu.integrable_of_expMeasure hfail
    have hiD := hd.integrable_of_expMeasure hrepair
    have hc : 0 < (∫ ω, U 0 ω ∂P) + (∫ ω, D 0 ω ∂P) := by
      rw [hu.integral_eq_inv_of_expMeasure hfail, hd.integral_eq_inv_of_expMeasure hrepair]
      positivity
    have hU (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ U n ω :=
      ((hident n).comp measurable_fst).symm.ae_snd measurableSet_Ici
        (ae_nonneg_of_hasLaw_expMeasure hu)
    have hD (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ D n ω :=
      ((hident n).comp measurable_snd).symm.ae_snd measurableSet_Ici
        (ae_nonneg_of_hasLaw_expMeasure hd)
    exact ae_tendsto_volume_of_upTime U D hU hD
      (ae_tendsto_cycleEnd U D hind hident hiU hiD hc)
      (ae_tendsto_upTime_div_exp U D hfail hrepair hind hident hu hd)
  · intro t ht
    rw [real_Icc_inter, inter_eq_left.mpr Ico_subset_Ici_self]
    exact alwaysUp_fraction ht
  · intro u hu
    simpa only [real_Icc_inter] using tendsto_noRepair_fraction hu

end Reliability.AlternatingRenewal
