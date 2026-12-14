/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.Process
public import Mathlib.Data.Set.Card

import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Renewal processes: complete specification

Proof of `renewalProcess_specification`, assembling the epoch monotonicity, almost-sure divergence,
counting-process characterization, extended mean gap, renewal rate, positive and null recurrence
criteria, and exponential-gap Poisson specialization for a `RenewalProcess P`.

## References

* K. Sigman, *Some basic renewal theory: the renewal reward theorem*, IEOR 4106, Columbia
  University (2018), Section 1.1 and Remark 1,
  <http://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MathlibExt.Probability.RenewalProcessesWanted

/-- **Renewal processes.** The measurable, nonnegative i.i.d. gaps of `p : RenewalProcess P`
with `P {ω | 0 < p.gap 0 ω} > 0` determine nondecreasing epochs starting at zero and tending
to infinity almost surely. Here `p.gap n` denotes the source's `X_{n+1}`, and
`PoissonProcess.arrivalTime p.gap n` is the sum of the first `n` gaps. The count includes
all indices `n ≥ 1` whose epochs lie in `[0, t]`, including repeated epochs and renewals at
zero, and excludes the distinguished epoch `t₀`. It is the greatest index with epoch at most
`t`; for strictly positive gaps it counts epochs in `(0, t]`. On exceptional paths with
infinitely many renewals by `t`, the natural-valued count defaults to zero.

The extended nonnegative mean can be infinite. The rate is its reciprocal, positive recurrence
means a finite positive mean, and null recurrence means infinite mean and zero rate.
Exponential gaps of rate `r > 0` have mean `1/r` and yield a Poisson counting process of rate `r`.

Source for the renewal assumptions, epochs, count, rate and recurrence terminology: K. Sigman, *Some
basic renewal theory: the renewal reward theorem*, IEOR 4106, Columbia University (2018), Section
1.1 and Remark 1, http://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf. The cited passages do
not prove the exponential-gap Poisson statement. The zero value for an infinite count is a
convention. -/
theorem renewalProcess_specification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : RenewalProcess P) :
    (∀ ω, PoissonProcess.arrivalTime p.gap 0 ω = 0 ∧
      Monotone (fun n => PoissonProcess.arrivalTime p.gap n ω) ∧
      ∀ n, PoissonProcess.arrivalTime p.gap (n + 1) ω -
        PoissonProcess.arrivalTime p.gap n ω = p.gap n ω) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n => PoissonProcess.arrivalTime p.gap n ω) atTop atTop ∧
      ∀ t : ℝ≥0,
        {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ t}.Finite ∧
        PoissonProcess.count p.gap t ω =
          {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ t}.ncard ∧
        (∀ n, PoissonProcess.arrivalTime p.gap n ω ≤ t ↔
          n ≤ PoissonProcess.count p.gap t ω) ∧
        ((∀ n, 0 < p.gap n ω) → PoissonProcess.count p.gap t ω =
          {n : ℕ | 1 ≤ n ∧ 0 < PoissonProcess.arrivalTime p.gap n ω ∧
            PoissonProcess.arrivalTime p.gap n ω ≤ t}.ncard)) ∧
    0 < p.meanGap ∧
    (0 ≤ p.rate ∧ ENNReal.ofReal p.rate = p.meanGap⁻¹) ∧
    (p.IsPositiveRecurrent ↔ 0 < p.meanGap ∧ p.meanGap < ⊤) ∧
    (p.IsNullRecurrent ↔ p.meanGap = ⊤) ∧
    (p.rate = 0 ↔ p.IsNullRecurrent) ∧
    (∀ r : ℝ≥0, 0 < r → HasLaw (p.gap 0) (expMeasure r) P →
      p.meanGap = ENNReal.ofReal (1 / (r : ℝ)) ∧ p.rate = (r : ℝ) ∧
      IsPoissonProcess (PoissonProcess.count p.gap) r P) := by
  refine ⟨?_, ?_, p.meanGap_pos, ?_, ?_, ?_, p.rate_eq_zero_iff, ?_⟩
  · intro ω
    refine ⟨PoissonProcess.arrivalTime_zero p.gap ω,
      PoissonProcess.arrivalTime_mono p.gap ω (fun n => p.gap_nonneg n ω), fun n => ?_⟩
    rw [PoissonProcess.arrivalTime_succ, add_sub_cancel_left]
  · filter_upwards [p.ae_tendsto_arrivalTime] with ω hω
    refine ⟨hω, fun t => ?_⟩
    have hmono : Monotone (fun n => PoissonProcess.arrivalTime p.gap n ω) :=
      PoissonProcess.arrivalTime_mono p.gap ω (fun n => p.gap_nonneg n ω)
    let A : Set ℕ := {k : ℕ | PoissonProcess.arrivalTime p.gap (k + 1) ω ≤ (t : ℝ)}
    let B : Set ℕ := {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ (t : ℝ)}
    have himg : Nat.succ '' A = B := by
      ext n
      simp only [mem_image, mem_ofPred_eq, A, B]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Nat.succ_pos k, hk⟩
      · rintro ⟨hn1, hle⟩
        refine ⟨n - 1, ?_, Nat.sub_add_cancel hn1⟩
        rwa [Nat.sub_add_cancel hn1]
    have hfinA : A.Finite := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually (eventually_gt_atTop (t : ℝ)))
      refine (Set.finite_Iio N).subset fun k hk => ?_
      by_contra hge
      simp only [mem_Iio, not_lt] at hge
      have hgt : (t : ℝ) < PoissonProcess.arrivalTime p.gap (k + 1) ω :=
        hN (k + 1) (by omega)
      have hle : PoissonProcess.arrivalTime p.gap (k + 1) ω ≤ (t : ℝ) := hk
      linarith
    have hfinB : B.Finite := by
      rw [← himg]
      exact hfinA.image Nat.succ
    have hcount_eq : PoissonProcess.count p.gap t ω = B.ncard := by
      unfold PoissonProcess.count
      rw [← himg, Set.ncard_image_of_injective A Nat.succ_injective]
    have hiff : ∀ n : ℕ, PoissonProcess.arrivalTime p.gap n ω ≤ (t : ℝ) ↔
        n ≤ PoissonProcess.count p.gap t ω := by
      intro n
      cases n with
      | zero =>
        simp [PoissonProcess.arrivalTime_zero]
      | succ k =>
        constructor
        · intro hle
          have hsub : Iic k ⊆ A := fun j hj =>
            (hmono (Nat.add_le_add_right hj 1)).trans hle
          have hcard := Set.ncard_le_ncard hsub hfinA
          rw [show Iic k = (Finset.range (k + 1) : Set ℕ) by ext j; simp,
            Set.ncard_coe_finset, Finset.card_range] at hcard
          exact hcard
        · intro hle
          exact PoissonProcess.arrivalTime_le_of_lt_count (fun i => p.gap_nonneg i ω)
            (Nat.lt_of_succ_le hle)
    refine ⟨hfinB, hcount_eq, hiff, fun hpos => ?_⟩
    rw [hcount_eq]
    congr 1
    ext n
    simp only [B, mem_ofPred_eq]
    constructor
    · rintro ⟨hn1, hle⟩
      have h1 : 0 < PoissonProcess.arrivalTime p.gap 1 ω := by
        simpa [PoissonProcess.arrivalTime_succ, PoissonProcess.arrivalTime_zero] using hpos 0
      exact ⟨hn1, lt_of_lt_of_le h1 (hmono hn1), hle⟩
    · rintro ⟨hn1, _, hle⟩
      exact ⟨hn1, hle⟩
  · have hrate : p.rate = p.meanGap.toReal⁻¹ := p.rate_eq_inv_toReal_meanGap
    refine ⟨by rw [hrate]; positivity, ?_⟩
    rw [hrate, ← ENNReal.toReal_inv]
    exact ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr p.meanGap_pos.ne')
  · rw [p.isPositiveRecurrent_iff_integrable, and_iff_right p.meanGap_pos]
    constructor
    · intro hint
      rw [p.meanGap_eq_of_integrable hint]
      exact ENNReal.ofReal_lt_top
    · intro hlt
      have hlaw : HasLaw (p.gap 0) (P.map (p.gap 0)) P := ⟨(p.measurable_gap 0).aemeasurable, rfl⟩
      have hmean : p.meanGap = ∫⁻ ω, ENNReal.ofReal (p.gap 0 ω) ∂P := by
        rw [p.meanGap_eq_of_hasLaw hlaw,
          lintegral_map ENNReal.measurable_ofReal (p.measurable_gap 0)]
      rw [hmean] at hlt
      refine ⟨(p.measurable_gap 0).aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all P (p.gap_nonneg 0))).2 hlt
  · rw [← p.rate_eq_zero_iff, p.rate_eq_inv_toReal_meanGap]
    simp [ENNReal.toReal_eq_zero_iff, p.meanGap_pos.ne']
  · intro r hr hlaw
    have hr' : 0 < (r : ℝ) := hr
    have hmean : p.meanGap = ENNReal.ofReal (1 / (r : ℝ)) := by
      rw [p.meanGap_eq_of_integrable (hlaw.integrable (integrable_id_expMeasure hr')),
        hlaw.integral_eq_inv_of_expMeasure hr', one_div]
    obtain ⟨hrate, hpois⟩ := p.rate_eq_and_isPoissonProcess_count hr hlaw
    exact ⟨hmean, hrate, hpois⟩

end MathlibExt.Probability.RenewalProcessesWanted
