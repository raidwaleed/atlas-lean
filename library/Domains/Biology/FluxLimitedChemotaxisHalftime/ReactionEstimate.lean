/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.DualTest
public import Domains.Biology.FluxLimitedChemotaxisHalftime.Reaction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing the age cutoff

Local mass controls the pairing of the mobile density with the regularized
terminal density. In the limit the stationary density at each earlier time
dominates the terminal one, so the integrated reaction controls both costs.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

local notation "a₀" => FluxLimitedChemotaxis.halfAge
local notation "P₀" => FluxLimitedChemotaxis.mixed
local notation "A₀" => FluxLimitedChemotaxis.ageIntegral

variable {χ v β ε σ θ η γ T L κ M : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}

private lemma mixed_measurable (h : IsChemotaxisSolution ε σ Ψ u f c)
    (ht : 0 ≤ T) (hv : 0 < v) (D : Set E) {δ : ℝ} (hd : 0 < δ) :
    AEStronglyMeasurable (fun s ↦ ∫ x in D, u s x * P₀ v (f T) δ x)
      (volume.restrict (Ioc 0 T)) := by
  have hm := FluxLimitedChemotaxis.mixed_continuous hv (h.2.2.2.1 T ht) hd
  exact ((h.mobile_measurable T D).mul (hm.comp continuous_snd).aestronglyMeasurable
    ).integral_prod_right'

private lemma mixed_limit (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hv : 0 < v) (ht : 0 ≤ T) (hf : IsInitialRho2 f θ η)
    {D : Set E} (hD : IsCompact D) {B : ℝ} (hm : ∀ t ∈ Icc 0 T, (∫ x in D, u t x) ≤ B) :
    IntegrableOn (fun s ↦ ∫ x in D, u s x * f T x) (Ioc 0 T) ∧
    Tendsto (fun δ ↦ ∫ s in Ioc 0 T, ∫ x in D, u s x * P₀ v (f T) δ x) (𝓝[>] 0)
      (𝓝 (∫ s in Ioc 0 T, ∫ x in D, u s x * f T x)) := by
  obtain ⟨hb, hsupp⟩ := h.source_bounds he hθ hf T ht
  have hc := (h.2.2.2.1 T ht).continuous
  apply FluxLimitedChemotaxis.slice_integral_limit hD (by positivity : 0 ≤ 2 * θ)
    (fun t ht ↦ (h.2.2.1 t ht.1.le).continuous) (fun t ht ↦ hm t (Ioc_subset_Icc_self ht))
    (f := fun δ t x ↦ u t x * P₀ v (f T) δ x) _ (fun _ hd ↦ mixed_measurable h ht hv D hd)
  · intro δ hd s hs x _
    obtain ⟨hp, hq⟩ := FluxLimitedChemotaxis.mixed_bounds hv hd hc hb hsupp x
    have hu := h.1 s hs.1.le x
    rw [Real.norm_of_nonneg (mul_nonneg hu hp), mul_comm]
    exact mul_le_mul_of_nonneg_right hq hu
  · exact fun s _ x _ ↦ tendsto_const_nhds.mul
      (FluxLimitedChemotaxis.mixed_limit hv hc hb hsupp x)
  exact fun _ hd s hs ↦ (h.2.2.1 s hs.1.le).continuous.mul
    (FluxLimitedChemotaxis.mixed_continuous hv (h.2.2.2.1 T ht) hd)

private lemma drop_weight (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hv : 0 < v) (hv' : v ≤ 1) (hg : 0 < γ)
    (ht : 0 ≤ T) (hf : IsInitialRho2 f θ η) {D : Set E} (hD : IsCompact D)
    {δ : ℝ} (hd : 0 < δ) :
    let W := weight v γ θ T δ (f T)
    let J := fun t ↦ ∫ x in D, u t x * (P₀ v (f T) δ x + ε * f t x * W t x)
    IntegrableOn J (Ioc 0 T) →
    (∫ t in Ioc 0 T, J t) ≤ (∫ t in Ioc 0 T, ∫ x in D, u t x * P₀ v (f T) δ x) +
      (∫ t in Ioc 0 T, ∫ x in D, u t x * (ε * f t x)) * (3 * θ * T) := by
  intro W J hJ
  let U (s : ℝ) (x : E) := u s x * P₀ v (f T) δ x
  let R (s : ℝ) (x : E) := u s x * (ε * f s x)
  let K := 3 * θ * T
  obtain ⟨hb, hsupp⟩ := h.source_bounds he hθ hf T ht
  have hc := h.2.2.2.1 T ht
  have H (s : ℝ) (hs : s ∈ Ioc 0 T) :
      0 ≤ (∫ x in D, U s x) ∧ (∫ x in D, U s x) ≤ J s ∧
        J s ≤ (∫ x in D, U s x) + (∫ x in D, R s x) * K := by
    have hu := (h.2.2.1 _ hs.1.le).continuous
    have hm := FluxLimitedChemotaxis.mixed_continuous hv hc hd
    have hr : Continuous (fun x ↦ ε * f s x) :=
      continuous_const.mul (h.2.2.2.1 _ hs.1.le).continuous
    have hi : IntegrableOn (U s) D := (hu.mul hm).continuousOn.integrableOn_compact hD
    have hj := (hu.mul (hm.add (hr.mul
      (weight_space hv hd hc γ θ T s).continuous))).continuousOn.integrableOn_compact
        (μ := volume) hD
    have hk : IntegrableOn (R s) D := (hu.mul hr).continuousOn.integrableOn_compact hD
    have hp (x) := h.1 s hs.1.le x
    have hq (x) := mul_nonneg he (h.2.1 s hs.1.le x)
    have hw (x) := weight_bounds hv hv' hg hθ hd hc.continuous hb hsupp (Ioc_subset_Icc_self hs) x
    refine ⟨integral_nonneg (fun x ↦ mul_nonneg (hp x)
      (FluxLimitedChemotaxis.mixed_bounds hv hd hc.continuous hb hsupp x).1), ?_, ?_⟩
    · exact integral_mono hi hj (fun x ↦ mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (hq x) (hw x).1)) (hp x))
    rw [← integral_mul_const, ← integral_add hi (hk.mul_const K)]
    apply integral_mono hj (hi.add (hk.mul_const K))
    intro x
    change u s x * (_ + _ * W s x) ≤ u s x * _ + u s x * (ε * f s x) * K
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw x).2 (mul_nonneg (hp x) (hq x)))
  have hi : IntegrableOn (fun s ↦ ∫ x in D, U s x) (Ioc 0 T) := by
    apply hJ.mono' (mixed_measurable h ht hv D hd)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (H s hs).1]
    exact (H s hs).2.1
  have hr := (h.reaction_bound he hθ hf ht D).1
  rw [← integral_mul_const, ← integral_add hi (hr.mul_const K)]
  exact integral_mono_ae hJ (hi.add (hr.mul_const K))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (H s hs).2.2)

private lemma terminal_cost (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 < ε) (ht : 0 ≤ T) {D : Set E} (hD : IsCompact D)
    (hi : IntegrableOn (fun t ↦ ∫ x in D, u t x * f T x) (Ioc 0 T))
    (hr : IntegrableOn (fun t ↦ ∫ x in D, u t x * (ε * f t x)) (Ioc 0 T)) :
    (∫ t in Ioc 0 T, ∫ x in D, u t x * f T x) ≤
      (∫ t in Ioc 0 T, ∫ x in D, u t x * (ε * f t x)) / ε := by
  rw [le_div_iff₀ he, ← integral_mul_const]
  apply integral_mono_ae (hi.mul_const ε) hr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
  rw [← integral_mul_const]
  have hu := (h.2.2.1 _ hs.1.le).continuous
  apply integral_mono (((hu.mul (h.2.2.2.1 T ht).continuous).mul
    continuous_const).continuousOn.integrableOn_compact hD)
    ((hu.mul (continuous_const.mul (h.2.2.2.1 t hs.1.le).continuous)).continuousOn
      |>.integrableOn_compact hD)
  intro x
  change u t x * f T x * ε ≤ u t x * (ε * f t x)
  rw [mul_assoc, mul_comm _ ε]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.antitone he.le x hs.1.le ht hs.2) he.le) (h.1 t hs.1.le x)

/-- Under the solution, limiter and initial data hypotheses, take positive
`ε, σ, θ, χ, β`, nonnegative `L,T`, speed in `(0,1]`, and `γ = θχ/σ ≥ 512`.
If at least `πθ` stationary mass remains and `T` covers twice the travel time
from `L` plus eight mixing intervals, the initial mobile mass times half
the scaled time is bounded by `2πθ/ε + 2πθ · 3θT`. -/
public theorem IsChemotaxisSolution.reaction_estimate (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 < ε) (hσ : 0 < σ) (hθ : 0 < θ) (hχ : 0 < χ) (hv : 0 < v) (hv' : v ≤ 1)
    (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β) (hf : IsInitialRho2 f θ η)
    (hu : IsInitialRho1 u M L κ) (hL : 0 ≤ L) (hγ : γ = θ * χ / σ) (hg : 512 ≤ γ)
    (ht : 0 ≤ T) (hm : ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (f T x))
    (hl : 2 * (travelTime v γ L + 4 * a₀ v) ≤ T) :
    M * (transportGain * θ * v ^ 2 * (T / 2)) ≤
      2 * Real.pi * θ / ε + 2 * Real.pi * θ * (3 * θ * T) := by
  let D := Metric.closedBall (0 : E) (testRadius v T)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hg' : 0 < γ := by linarith
  obtain ⟨B, hB⟩ := h.local_mass he.le hθ.le hβ hΨ hf (ht.trans_lt (lt_testRadius v T)) le_rfl T
  obtain ⟨hi, hlim⟩ := mixed_limit h he.le hθ.le hv ht hf hD hB
  obtain ⟨hr, hr'⟩ := h.reaction_bound he.le hθ.le hf ht D
  have hj := (terminal_cost h he ht hD hi hr).trans (div_le_div_of_nonneg_right hr' he.le)
  apply le_trans _ (add_le_add hj (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ 3 * θ * T)))
  apply ge_of_tendsto (hlim.add tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (FluxLimitedChemotaxis.halfAge_pos hv))] with δ hd hd'
  obtain ⟨hJ, hle⟩ := h.dual_bound he.le hσ hθ hχ hv hv' hβ hΨ hf hu hL hγ hg ht hm hl hd
    (le_of_lt hd')
  exact hle.trans (drop_weight h he.le hθ.le hv hv' hg' ht hf hD hd hJ)

/-- With positive reaction coefficient, density scale, speed and mobile
mass and nonnegative time, assume the reaction estimate and the threshold
`24πθ / transportGain ≤ M v²`. Then `T ≤ 8π / (transportGain ε v² M)`. -/
public lemma absorb_reaction (he : 0 < ε) (hθ : 0 < θ) (hv : 0 < v) (hM : 0 < M) (ht : 0 ≤ T)
    (hlarge : 24 * Real.pi / transportGain * θ ≤ M * v ^ 2)
    (hcost : M * (transportGain * θ * v ^ 2 * (T / 2)) ≤
      2 * Real.pi * θ / ε + 2 * Real.pi * θ * (3 * θ * T)) :
    T ≤ 8 * Real.pi / transportGain * (1 / (ε * v ^ 2 * M)) := by
  have ha := transportGain_mem.1
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hlarge
  have hb := mul_le_mul_of_nonneg_right hlarge (mul_nonneg hθ.le ht)
  have hu : M * (transportGain * θ * v ^ 2 * T) ≤ 8 * Real.pi * θ / ε := by
    rw [show 8 * Real.pi * θ / ε = 4 * (2 * Real.pi * θ / ε) by ring]
    linarith only [hb, hcost]
  rw [le_div_iff₀ he] at hu
  field_simp
  exact le_of_mul_le_mul_left (by linarith only [hu]) hθ

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
