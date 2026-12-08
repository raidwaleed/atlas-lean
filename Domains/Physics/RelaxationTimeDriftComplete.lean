/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Drift, mobility and conductivity in the relaxation-time model -/

namespace WantedExt.Physics

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

private lemma integrable_and_integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (id : ℝ → ℝ) (expMeasure r) ∧ ∫ x, x ∂(expMeasure r) = r⁻¹ := by
  let F : ℝ → ℝ := fun x => -(x + r⁻¹) * Real.exp (-r * x)
  let f : ℝ → ℝ := fun x => x * (r * Real.exp (-r * x))
  have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t + r⁻¹)) (-1) x :=
      ((hasDerivAt_id x).add_const r⁻¹).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (Real.exp (-r * x) * (-r)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-r)).exp
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [f]
    field_simp [hr.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun x : ℝ => r * x) atTop atTop :=
      Tendsto.const_mul_atTop hr tendsto_id
    have h1 : Tendsto (fun x : ℝ => (r * x) ^ 1 * Real.exp (-(r * x))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul_top
    have h2 : Tendsto (fun x : ℝ => Real.exp (-(r * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul_top
    have hcomb : Tendsto
        (fun x : ℝ => -(r⁻¹ * ((r * x) ^ 1 * Real.exp (-(r * x))) +
          r⁻¹ * Real.exp (-(r * x)))) atTop (𝓝 (-(r⁻¹ * 0 + r⁻¹ * 0))) :=
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).neg
    simp only [mul_zero, add_zero, neg_zero] at hcomb
    refine hcomb.congr fun x => ?_
    simp only [F, pow_one, neg_mul]
    field_simp [hr.ne']
  have hFcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (hderiv 0).continuousAt.continuousWithinAt
  have hf_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := fun x hx => by
    have hx' : 0 < x := hx
    exact mul_nonneg hx'.le (by positivity)
  have hint_Ioi : IntegrableOn f (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hFcont (fun x _ => hderiv x) hf_nn htend
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), f x = r⁻¹ := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hFcont (fun x _ => hderiv x) hint_Ioi htend
    simpa [F] using h
  have hpdf_eq : ∀ x : ℝ, exponentialPDFReal r x * x = Set.indicator (Set.Ioi 0) f x := by
    intro x
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · have hxpos : 0 < x := hx
      simp only [Set.indicator_of_mem hx, exponentialPDFReal, gammaPDFReal, Real.Gamma_one,
        sub_self, Real.rpow_one, Real.rpow_zero, div_one, mul_one, hxpos.le, ↓reduceIte, f,
        neg_mul]
      ring
    · simp only [Set.indicator_of_notMem hx, exponentialPDFReal, gammaPDFReal]
      have hxle : x ≤ 0 := not_lt.mp hx
      rcases lt_or_eq_of_le hxle with hxneg | rfl
      · simp [not_le.mpr hxneg]
      · simp
  have hint_prod : Integrable (fun x : ℝ => exponentialPDFReal r x * x) volume := by
    simp_rw [hpdf_eq]
    exact hint_Ioi.integrable_indicator measurableSet_Ioi
  have hmeas_pdf : Measurable (exponentialPDF r) := by
    unfold exponentialPDF
    exact (measurable_exponentialPDFReal r).ennreal_ofReal
  have hlt_top : ∀ᵐ x ∂volume, exponentialPDF r x < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have htoReal : ∀ x : ℝ, (exponentialPDF r x).toReal = exponentialPDFReal r x := fun x =>
    ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x)
  have hexp_eq : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  constructor
  · rw [hexp_eq, integrable_withDensity_iff hmeas_pdf hlt_top]
    simpa [smul_eq_mul, htoReal, mul_comm] using hint_prod
  · rw [hexp_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt_top]
    have hfun : (fun x : ℝ => (exponentialPDF r x).toReal • x) = Set.indicator (Set.Ioi 0) f := by
      funext x
      rw [smul_eq_mul, htoReal, hpdf_eq]
    rw [hfun, integral_indicator measurableSet_Ioi]
    exact hint_val

/-- In the stationary relaxation-time model, carriers of mass `m > 0` collide at Poisson times
of rate `1 / τ`, with `τ > 0`. At an observation time chosen as the origin, `Npast t` counts
collisions in `[-t, 0)` and `Nfuture t` in `(0, t]`; these are independent Poisson processes.
The measurable age `age` is the time since the last collision: `age > t` exactly when there
was no collision in `[-t, 0)`. Post-collision velocities `U k`, indexed chronologically by
integers with `U 0` belonging to the last collision before the origin, are independent of
both collision histories, have mean zero, and have uniformly bounded expected norm.
Integrability states finite mean speed explicitly. No identical-distribution assumption
on the velocities is needed. Velocities and forces have `d` real components.

Between collisions the acceleration is `F / m`, so the observed velocity under any constant
force `F` is `U 0 + (age / m) • F`. The stationary age has exponential law of rate `1 / τ`,
is integrable, and has mean `τ`. Consequently the mean drift is `(τ / m) • F`, and the
mechanical mobility `μ = τ / m` satisfies `v_d = μ • F`, including zero force. Each nonzero
force component gives `μ = v_d / F`; with `d = 1` this is the scalar-force refinement.
For number density `n ≥ 0`, charge `q`, electric force `F = q • E`, and current density
`j = (n * q) • v_d`, Ohm's law is `j = σ • E`, where `σ = n * q ^ 2 * τ / m`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 43-3 and 43-4,
Eqs. (43.13)–(43.20), https://www.feynmanlectures.caltech.edu/I_43.html. The Poisson
collision model and uniform mean-speed bound are the relaxation-time model specified here;
positive mass, nonnegative number density and measurability are explicit physical and
probabilistic conditions. -/
public theorem relaxation_time_drift_mobility_conductivity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} {m τ n q : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hn : 0 ≤ n)
    (Npast Nfuture : ℝ≥0 → Ω → ℕ)
    (hPast : IsPoissonProcess Npast (Real.toNNReal (1 / τ)) P)
    (hFuture : IsPoissonProcess Nfuture (Real.toNNReal (1 / τ)) P)
    (hPastFuture : IndepFun (fun ω t ↦ Npast t ω) (fun ω t ↦ Nfuture t ω) P)
    (age : Ω → ℝ) (hAgeMeas : AEMeasurable age P)
    (hAge : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : ℝ) < age ω ↔ Npast t ω = 0)
    (U : ℤ → Ω → Fin d → ℝ)
    (hVelocityIntegrable : ∀ k : ℤ, Integrable (U k) P)
    (hVelocityMean : ∀ k : ℤ, ∫ ω, U k ω ∂P = 0)
    (hMeanSpeed : ∃ C : ℝ, ∀ k : ℤ, ∫ ω, ‖U k ω‖ ∂P ≤ C)
    (hVelocityTimes : IndepFun (fun ω k ↦ U k ω)
      (fun ω ↦ ((fun t ↦ Npast t ω), (fun t ↦ Nfuture t ω))) P) :
    let velocity : (Fin d → ℝ) → Ω → Fin d → ℝ :=
      fun F ω ↦ U 0 ω + (age ω / m) • F
    let vd : (Fin d → ℝ) → Fin d → ℝ := fun F ↦ ∫ ω, velocity F ω ∂P
    let μ : ℝ := τ / m
    let σ : ℝ := n * q ^ 2 * τ / m
    HasLaw age (expMeasure (1 / τ)) P ∧
    Integrable age P ∧
    (∫ ω, age ω ∂P) = τ ∧
    (∀ F : Fin d → ℝ,
      Integrable (velocity F) P ∧
      vd F = ((∫ ω, age ω ∂P) / m) • F ∧
      vd F = (τ / m) • F ∧
      vd F = μ • F ∧
      ∀ i : Fin d, vd F i = F i * τ / m ∧ (F i ≠ 0 → μ = vd F i / F i)) ∧
    vd 0 = 0 ∧
    ∀ E : Fin d → ℝ,
      let F : Fin d → ℝ := q • E
      let j : Fin d → ℝ := (n * q) • vd F
      j = σ • E := by
  have _ : 0 ≤ n := hn
  have _ : IsPoissonProcess Nfuture (Real.toNNReal (1 / τ)) P := hFuture
  have _ : IndepFun (fun ω t ↦ Npast t ω) (fun ω t ↦ Nfuture t ω) P := hPastFuture
  have _ : ∃ C : ℝ, ∀ k : ℤ, ∫ ω, ‖U k ω‖ ∂P ≤ C := hMeanSpeed
  have _ : IndepFun (fun ω k ↦ U k ω)
      (fun ω ↦ ((fun t ↦ Npast t ω), (fun t ↦ Nfuture t ω))) P := hVelocityTimes
  intro velocity vd μ σ
  have hr : (0 : ℝ) < 1 / τ := by positivity
  have : IsProbabilityMeasure (P.map age) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hAgeMeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (expMeasure (1 / τ)) := isProbabilityMeasure_expMeasure hr
  have hLaw : HasLaw age (expMeasure (1 / τ)) P := by
    refine ⟨hAgeMeas, ?_⟩
    apply Measure.eq_of_cdf
    ext x
    rw [cdf_expMeasure_eq hr x, cdf_eq_real]
    have hmap : (P.map age).real (Set.Iic x) = P.real (age ⁻¹' Set.Iic x) := by
      simp only [Measure.real, Measure.map_apply_of_aemeasurable hAgeMeas measurableSet_Iic]
    rw [hmap]
    split_ifs with hx
    · let t : ℝ≥0 := ⟨x, hx⟩
      have hcomp : P.real (age ⁻¹' Set.Iic x) = 1 - P.real (age ⁻¹' Set.Ioi x) := by
        have hc := probReal_compl_eq_one_sub (μ := P.map age) (measurableSet_Iic (a := x))
        rw [Set.compl_Iic, hmap] at hc
        have hmap_ioi : (P.map age).real (Set.Ioi x) = P.real (age ⁻¹' Set.Ioi x) := by
          simp only [Measure.real, Measure.map_apply_of_aemeasurable hAgeMeas measurableSet_Ioi]
        rw [hmap_ioi] at hc
        linarith
      rw [hcomp]
      have hae : (age ⁻¹' Set.Ioi x : Set Ω) =ᵐ[P]
          ((fun ω => Npast t ω - Npast 0 ω) ⁻¹' ({0} : Set ℕ)) := by
        filter_upwards [hAge t, hPast.ae_zero] with ω h1 h0
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, t, h0, Nat.sub_zero]
        exact h1
      have hlaw_sub := hPast.hasLaw_sub (show (0 : ℝ≥0) ≤ t from bot_le)
      have hprob : P.real (age ⁻¹' Set.Ioi x) = Real.exp (-((1 / τ) * x)) := by
        rw [measureReal_congr hae]
        have hmap0 : P.real ((fun ω => Npast t ω - Npast 0 ω) ⁻¹' ({0} : Set ℕ)) =
            (poissonMeasure (Real.toNNReal (1 / τ) * t)).real {0} := by
          simp only [Measure.real, ← Measure.map_apply_of_aemeasurable hlaw_sub.aemeasurable
            (measurableSet_singleton 0), hlaw_sub.map_eq, tsub_zero]
        rw [hmap0, poissonMeasure_real_singleton]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, one_div]
        congr 2
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hτ.le)]
        rfl
      rw [hprob]
    · have hae : ∀ᵐ ω ∂P, ω ∉ age ⁻¹' Set.Iic x := by
        filter_upwards [hAge 0, hPast.ae_zero] with ω h1 h0
        have hpos : (0 : ℝ) < age ω := h1.mpr h0
        simp only [Set.mem_preimage, Set.mem_Iic, not_le]
        linarith
      have hnull : P (age ⁻¹' Set.Iic x) = 0 := by
        rw [ae_iff] at hae
        simpa [Set.preimage, Set.mem_Iic] using hae
      simp [Measure.real, hnull]
  have ⟨hint_id, hint_eq⟩ := integrable_and_integral_id_expMeasure hr
  have hAgeInt : Integrable age P := by
    have hmap_int : Integrable (id : ℝ → ℝ) (P.map age) := by
      rwa [hLaw.map_eq]
    exact (integrable_map_measure hmap_int.aestronglyMeasurable hAgeMeas).mp hmap_int
  have hAgeMean : ∫ ω, age ω ∂P = τ := by
    have h := integral_map hAgeMeas (aestronglyMeasurable_id (μ := P.map age))
    dsimp only [id] at h
    rw [hLaw.map_eq, hint_eq] at h
    simpa using h.symm
  have hDrift : ∀ F : Fin d → ℝ,
      Integrable (velocity F) P ∧
      vd F = ((∫ ω, age ω ∂P) / m) • F ∧
      vd F = (τ / m) • F ∧
      vd F = μ • F ∧
      ∀ i : Fin d, vd F i = F i * τ / m ∧ (F i ≠ 0 → μ = vd F i / F i) := by
    intro F
    have hsmul_int : Integrable (fun ω => (age ω / m) • F) P :=
      (hAgeInt.div_const m).smul_const F
    have hv_int : Integrable (velocity F) P := (hVelocityIntegrable 0).add hsmul_int
    have hvd_mean : vd F = ((∫ ω, age ω ∂P) / m) • F := by
      simp only [vd, velocity]
      rw [integral_add (hVelocityIntegrable 0) hsmul_int, hVelocityMean 0, zero_add,
        integral_smul_const, integral_div]
    have hvd_tau : vd F = (τ / m) • F := by rw [hvd_mean, hAgeMean]
    refine ⟨hv_int, hvd_mean, hvd_tau, hvd_tau, fun i => ?_⟩
    have hcomp : vd F i = F i * τ / m := by
      rw [hvd_tau, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨hcomp, fun hFi => ?_⟩
    rw [hcomp]
    simp only [μ]
    field_simp [hFi, hm.ne']
  have hvd0 : vd 0 = 0 := by
    rw [(hDrift 0).2.2.1, smul_zero]
  refine ⟨hLaw, hAgeInt, hAgeMean, hDrift, hvd0, fun E => ?_⟩
  simp only [(hDrift (q • E)).2.2.1, smul_smul, σ]
  congr 1
  ring

end WantedExt.Physics
