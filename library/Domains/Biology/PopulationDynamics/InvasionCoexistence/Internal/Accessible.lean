/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import MathlibExt.MeasureTheory.Measure.VariationDistanceOverlap
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Overlap of the laws from an accessible Doeblin point

The kernels near the accessible point dominate one measure at a common time. Mass returns to the
neighbourhood at all large times, so the laws from a compact part of the interior dominate a
common positive multiple of that measure.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}

/- Under the Feller property the mass of an open set is lower semicontinuous in the start. -/
private theorem Feller.lowerSemicontinuous (hF : Feller K) (hK : Solves d K) (t : ℝ≥0)
    {O : Set (State n m)} (hO : IsOpen O) : LowerSemicontinuous fun z => K t z O := by
  let μ (z : State n m) : ProbabilityMeasure (State n m) :=
    ⟨K t z, (hK.markov t).isProbabilityMeasure z⟩
  have hμ : Continuous μ :=
    ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr (hF t)
  exact lowerSemicontinuous_iff_le_liminf.mpr fun z =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ.continuousAt hO

/- Two probabilities above one measure are at total variation distance at most twice the mass
that is missing from it. -/
theorem tvDist_le_of_common {X : Type*} [MeasurableSpace X] {μ ν η : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h₁ : η ≤ μ) (h₂ : η ≤ ν) :
    tvDist μ ν ≤ 2 * (1 - η.real univ) := by
  have := isFiniteMeasure_of_le μ (inf_le_left (b := ν))
  have h : η.real univ ≤ (μ ⊓ ν).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (le_inf h₁ h₂ univ)
  have e := tvDist_add_twice_inf_mass μ ν
  rw [probReal_univ (μ := μ), probReal_univ (μ := ν)] at e
  linarith

/- Returns to a set at all times of an interval, with one bound, give returns at all large
times. -/
private theorem return_large (hK : Solves d K) {O : Set (State n m)} (hO : MeasurableSet O)
    {s₀ δ : ℝ≥0} (hs₀ : 0 < s₀) (hδ : 0 < δ) {b : ℝ≥0∞} (hb : 0 < b)
    (h : ∀ x ∈ O, ∀ s, s₀ ≤ s → s ≤ s₀ + δ → b ≤ K s x O) :
    ∃ T : ℝ≥0, ∀ s ≥ T, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ O, c ≤ K s x O := by
  have hj (u : ℝ≥0) (h₁ : s₀ ≤ u) (h₂ : u ≤ s₀ + δ) (j : ℕ) :
      ∀ x ∈ O, b ^ (j + 1) ≤ K ((j + 1) • u) x O := by
    induction j with
    | zero => simpa using fun x hx => h x hx u h₁ h₂
    | succ j ih =>
      intro x hx
      rw [succ_nsmul' u (j + 1), pow_succ' b (j + 1)]
      exact (mul_le_mul_left (h x hx u h₁ h₂) _).trans (mul_le_comp hK u _ x hO hO ih)
  refine ⟨s₀ * (⌈s₀ / δ⌉₊ + 1), fun s hs => ?_⟩
  have hN : ⌈s₀ / δ⌉₊ + 1 ≤ ⌊s / s₀⌋₊ := Nat.le_floor (by
    rw [le_div_iff₀ hs₀, mul_comm]
    exact_mod_cast hs)
  obtain ⟨j, hj'⟩ : ∃ j, ⌊s / s₀⌋₊ = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by lia)).symm⟩
  have hjc : ⌈s₀ / δ⌉₊ ≤ j := by lia
  have hp : 0 < (j : ℝ≥0) + 1 := by positivity
  have h₁ : ((j : ℝ≥0) + 1) * s₀ ≤ s := by
    rw [← le_div_iff₀ hs₀]
    simpa [hj'] using Nat.floor_le (bot_le (a := s / s₀))
  have h₂ : s ≤ ((j : ℝ≥0) + 1) * s₀ + s₀ := by
    have := Nat.lt_floor_add_one (s / s₀)
    rw [hj', div_lt_iff₀ hs₀] at this
    refine this.le.trans_eq ?_
    push_cast
    ring
  have h₃ : s₀ ≤ ((j : ℝ≥0) + 1) * δ := by
    rw [← div_le_iff₀ hδ]
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hjc).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨b ^ (j + 1), ENNReal.pow_pos hb _, fun x hx => ?_⟩
  have h₄ : (j + 1) • (s / (j + 1)) = s := by
    rw [nsmul_eq_mul]
    push_cast
    exact mul_div_cancel₀ s hp.ne'
  have := hj (s / (j + 1)) ((le_div_iff₀ hp).mpr (by rwa [mul_comm])) ((div_le_iff₀ hp).mpr (by
    rw [add_mul, mul_comm s₀, mul_comm δ]
    exact h₂.trans (add_le_add_right h₃ _))) j x hx
  rwa [h₄] at this

/- An accessible point with a Doeblin neighbourhood gives overlap on compact parts of the
interior. -/
theorem overlap_of_accessible (hd : Regular d) (hK : Solves d K) (hF : Feller K)
    (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0) (h : AccessibleDoeblin K) :
    Overlap K := by
  have hmk := hK.markov
  obtain ⟨z, hz, hacc, V, hV, τ, hτ, ξ, hξ, hξV⟩ := h
  obtain ⟨O, hOV, hO, hzO⟩ := mem_nhds_iff.mp (inter_mem hV (isOpen_inner.mem_nhds hz))
  have hOm := hO.measurableSet
  have hξO (x : State n m) (hx : x ∈ O) : ξ ≤ K τ x := hξV x (hOV hx).1
  have hξI : ∀ᵐ y ∂ξ, y ∈ inner n m := by
    rw [ae_iff]
    exact le_antisymm ((hξO z hzO _).trans_eq (hI τ z hz)) bot_le
  -- the mass that returns from `ξ` to `O` is lower semicontinuous in time and not always zero
  let G (r : ℝ≥0) : ℝ≥0∞ := ∫⁻ y, K r y O ∂ξ
  have hG : LowerSemicontinuous G := lowerSemicontinuous_iff_le_liminf.mpr fun r =>
    (lintegral_mono fun y => lowerSemicontinuous_iff_le_liminf.mp
      (lowerSemicontinuous_time hd hK y hO) r).trans
        (lintegral_liminf_le fun s => (K s).measurable_coe hOm)
  have hGK (r : ℝ≥0) (x : State n m) (hx : x ∈ O) : G r ≤ K (τ + r) x O := by
    rw [hK.add, Kernel.comp_apply' _ _ _ hOm]
    exact lintegral_mono' (hξO x hx) le_rfl
  obtain ⟨r, hr⟩ : ∃ r, 0 < G r := by
    by_contra! h₀
    have h₁ : ∀ᵐ y ∂ξ, ∀ i, K (TopologicalSpace.denseSeq ℝ≥0 i) y O = 0 := ae_all_iff.mpr
      fun i => (lintegral_eq_zero_iff ((K _).measurable_coe hOm)).mp (le_antisymm (h₀ _) bot_le)
    have : (ae ξ).NeBot := ae_neBot.mpr hξ
    obtain ⟨y, hy, hyI⟩ := (h₁.and hξI).exists
    obtain ⟨t, ht⟩ := hacc y hyI O hO hzO
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      ((lowerSemicontinuous_time hd hK y hO).isOpen_preimage 0) ⟨t, ht⟩
    exact (show 0 < K _ y O from hi).ne' (hy i)
  have hr' : G r ≠ ∞ := ((hGK r z hzO).trans prob_le_one).trans_lt ENNReal.one_lt_top |>.ne
  obtain ⟨δ, hδ, hb⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s, r ≤ s → s ≤ r + δ → G r / 2 ≤ G s := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
      (hG r (G r / 2) (ENNReal.half_lt_self hr.ne' hr'))
    refine ⟨⟨ε / 2, (half_pos hε).le⟩, half_pos hε, fun s h₁ h₂ => (h ?_).le⟩
    have h₂' : (s : ℝ) ≤ r + ε / 2 := by exact_mod_cast h₂
    have h₁' : (r : ℝ) ≤ s := by exact_mod_cast h₁
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨T₀, hT₀⟩ := return_large hK hOm (add_pos_of_pos_of_nonneg hτ (bot_le (a := r))) hδ
    (ENNReal.half_pos hr.ne') fun x hx s h₁ h₂ => by
      have h := hGK (s - τ) x hx
      rw [add_tsub_cancel_of_le (le_self_add.trans h₁)] at h
      exact (hb _ (le_tsub_of_add_le_left h₁)
        (tsub_le_iff_left.mpr (h₂.trans_eq (add_assoc _ _ _)))).trans h
  intro C hC hCI
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ≥0, ∀ T ≥ T₁, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ y ∈ C, c ≤ K T y O := by
    refine hC.induction_on
      (p := fun A => ∃ T₁ : ℝ≥0, ∀ T ≥ T₁, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ y ∈ A, c ≤ K T y O)
      ⟨0, fun _ _ => ⟨1, one_pos, by simp⟩⟩ ?_ ?_ fun x hx => ?_
    · rintro A B hAB ⟨T₁, h⟩
      exact ⟨T₁, fun T hT => (h T hT).imp fun c hc => ⟨hc.1, fun y hy => hc.2 y (hAB hy)⟩⟩
    · rintro A B ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
      refine ⟨max T₁ T₂, fun T hT => ?_⟩
      obtain ⟨c₁, hc₁, h₁⟩ := h₁ T ((le_max_left _ _).trans hT)
      obtain ⟨c₂, hc₂, h₂⟩ := h₂ T ((le_max_right _ _).trans hT)
      exact ⟨min c₁ c₂, lt_min hc₁ hc₂, fun y hy => hy.elim
        (fun hy => (min_le_left _ _).trans (h₁ y hy)) fun hy => (min_le_right _ _).trans (h₂ y hy)⟩
    · obtain ⟨t, ht⟩ := hacc x (hCI hx) O hO hzO
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hF.lowerSemicontinuous hK t hO x (K t x O / 2)
        (ENNReal.half_lt_self ht.ne' (measure_ne_top _ _))), t + T₀, fun T hT => ?_⟩
      obtain ⟨c, hc, h⟩ := hT₀ (T - t) (le_tsub_of_add_le_left hT)
      refine ⟨K t x O / 2 * c, ENNReal.mul_pos (ENNReal.half_pos ht.ne').ne' hc.ne', fun y hy => ?_⟩
      have h' := mul_le_comp hK t (T - t) y hOm hOm h
      rw [add_tsub_cancel_of_le (le_self_add.trans hT)] at h'
      exact (mul_le_mul_left (le_of_lt hy) _).trans h'
  obtain ⟨c, hc, h⟩ := hT₁ T₁ le_rfl
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 1, one_pos, by simp⟩
  have hη (y : State n m) (hy : y ∈ C) : c • ξ ≤ K (T₁ + τ) y := Measure.le_iff.mpr fun A hA => by
    rw [smul_apply, smul_eq_mul]
    exact (mul_le_mul_left (h y hy) _).trans
      (mul_le_comp hK T₁ τ y hOm hA fun w hw => hξO w hw A)
  have := isFiniteMeasure_of_le _ (hη x₀ hx₀)
  refine ⟨T₁ + τ, (c • ξ).real univ, ?_, fun x hx y hy => tvDist_le_of_common (hη x hx) (hη y hy)⟩
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [smul_apply, smul_eq_mul]
  exact mul_ne_zero hc.ne' (Measure.measure_univ_ne_zero.mpr hξ)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
