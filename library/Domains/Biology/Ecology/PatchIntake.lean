/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MarginalValue
public import MathlibExt.Probability.Renewal.Process
import MathlibExt.Probability.Renewal.EpochCount
import MathlibExt.Probability.Renewal.RewardRate
import MathlibExt.Probability.Statistics.GoodnessOfFit.Pearson
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith

/-!
# From completed patches to the intake rate

`X j ω` records travel time and patch type in cycle `j`, with the first cycle at index zero.
The first `n` cycles have indices in `Finset.range n`. At the last completion count `n`,
the current cycle therefore has index `n`. The pairs are iid, but their coordinates need
not be independent. We use the counting convention of `PoissonProcess.count`, including
all ties, and the partial reward bound of `RenewalProcess.ae_tendsto_reward_div`.
-/

open ProbabilityTheory MeasureTheory Filter
open ProbabilityTheory.PoissonProcess (arrivalTime count arrivalTime_succ)
open MathlibExt.Probability.RenewalProcessesWanted (renewalProcess_specification)
open scoped NNReal Topology

namespace Domains.Biology.Ecology.MarginalValue

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ × Fin (k + 1)) (p : Fin (k + 1) → ℝ) (τ : ℝ)
    (t : Fin (k + 1) → ℝ) (g : Fin (k + 1) → ℝ → ℝ)
    (hm : ∀ n, Measurable (X n)) (hn : ∀ n ω, 0 ≤ (X n ω).1)
    (hi : iIndepFun X P) (hd : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hp : ∀ i, P.real {ω | (X 0 ω).2 = i} = p i)
    (hT : Integrable (fun ω => (X 0 ω).1) P) (hE : (∫ ω, (X 0 ω).1 ∂P) = τ)
    (hτ : 0 < τ) (ht : ∀ i, 0 ≤ t i)

include hm hn hi hd hp hT hE hτ ht

-- The two observables of a visit are functions of the same pair, not independent inputs.
private lemma patch_cycle_law :
    let L (j : ℕ) (ω : Ω) := (X j ω).1 + t (X j ω).2
    let R (j : ℕ) (ω : Ω) := g (X j ω).2 (t (X j ω).2)
    (∃ q : RenewalProcess P, q.gap = L) ∧
      iIndepFun (fun j ω => (L j ω, R j ω)) P ∧
      (∀ j, IdentDistrib (fun ω => (L j ω, R j ω)) (fun ω => (L 0 ω, R 0 ω)) P P) ∧
      Integrable (L 0) P ∧ Integrable (R 0) P ∧
      (∫ ω, L 0 ω ∂P) = τ + ∑ i, p i * t i ∧
      (∫ ω, R 0 ω ∂P) = ∑ i, p i * g i (t i) ∧ 0 < τ + ∑ i, p i * t i := by
  intro L R
  let len (x : ℝ × Fin (k + 1)) := x.1 + t x.2
  let gain (i : Fin (k + 1)) := g i (t i)
  have ml : Measurable len :=
    measurable_fst.add ((Measurable.of_discrete (f := t)).comp measurable_snd)
  have mp : Measurable (fun x => (len x, gain x.2)) :=
    ml.prodMk ((Measurable.of_discrete (f := gain)).comp measurable_snd)
  have mI := (hm 0).snd.aemeasurable (μ := P)
  have it := (memLp_comp_of_discrete mI t).integrable one_le_two
  have iL : Integrable (L 0) P := hT.add it
  have eL : (∫ ω, L 0 ω ∂P) = τ + ∑ i, p i * t i := by
    unfold L
    rw [integral_add hT it, hE, integral_comp_eq_sum_of_measureReal_preimage mI hp t]
  have pos : 0 < τ + ∑ i, p i * t i := by
    refine add_pos_of_pos_of_nonneg hτ (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (ht i))
    rw [← hp i]
    exact measureReal_nonneg
  have nn (j) (ω) : 0 ≤ L j ω := add_nonneg (hn j ω) (ht _)
  have hgap : 0 < P {ω | 0 < L 0 ω} := by
    have hs := (integral_pos_iff_support_of_nonneg (nn 0) iL).mp (eL.symm ▸ pos)
    exact hs.trans_le (measure_mono fun ω h => lt_of_le_of_ne' (nn 0 ω) h)
  exact ⟨⟨⟨L, fun j => ml.comp (hm j), nn, hi.comp (fun _ => len) (fun _ => ml),
    fun j => (hd j).comp ml, hgap⟩, rfl⟩, hi.comp _ (fun _ => mp), fun j => (hd j).comp mp,
    iL, (memLp_comp_of_discrete mI gain).integrable one_le_two, eL,
    integral_comp_eq_sum_of_measureReal_preimage mI hp gain, pos⟩

/-- For a finite nonempty set of patch types, let the travel times and types be iid pairs on
a probability space, with type probabilities `p`, nonnegative travel of positive finite mean
`τ`, and fixed nonnegative residence times `t`. Allow any real gains at the residence times.
The completion times and cumulative rewards start at zero. Almost surely their averages per
cycle converge together to `τ + ∑ i, p i * t i`, which is positive, and `∑ i, p i * g i (t i)`.
Individual cycles may have zero length. These are the two patch averages in the strong law
`ProbabilityTheory.strong_law_ae_real`.

Source: [K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (§1.2, Theorem 1.2,
equation (4) and its proof)][sigman2018renewal] (not read; unverified), for the cycle model. -/
public theorem cycle_end_limits :
    let L (j : ℕ) (ω : Ω) := (X j ω).1 + t (X j ω).2
    let R (j : ℕ) (ω : Ω) := g (X j ω).2 (t (X j ω).2)
    let C (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, R j ω
    (∀ ω, arrivalTime L 0 ω = 0 ∧ C 0 ω = 0) ∧ 0 < τ + ∑ i, p i * t i ∧
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => arrivalTime L n ω / n) atTop (𝓝 (τ + ∑ i, p i * t i)) ∧
      Tendsto (fun n : ℕ => C n ω / n) atTop (𝓝 (∑ i, p i * g i (t i))) := by
  intro L R C
  obtain ⟨_, hind, hid, iL, iR, eL, eR, pos⟩ :=
    patch_cycle_law P X p τ t g hm hn hi hd hp hT hE hτ ht
  refine ⟨fun ω => ⟨PoissonProcess.arrivalTime_zero _ _, by simp [C]⟩, pos, ?_⟩
  rw [← eL, ← eR]
  have htime := strong_law_ae_real L iL
    (fun _ _ h => (hind.indepFun h).comp measurable_fst measurable_fst)
    (fun j => (hid j).comp measurable_fst)
  exact htime.and (strong_law_ae_real R iR
    (fun _ _ h => (hind.indepFun h).comp measurable_snd measurable_snd)
    (fun j => (hid j).comp measurable_snd))

variable (hg : ∀ i, g i 0 = 0) (hpos : ∀ i s, 0 ≤ s → 0 ≤ g i s)
    (hmono : ∀ i, MonotoneOn (g i) (Set.Ici 0))

include hg hpos hmono

/-- For iid travel and type pairs on a probability space with finitely many types of probabilities
`p`, nonnegative travel of positive finite mean `τ`, and nonnegative residence times `t`, suppose
that each gain is nonnegative and nondecreasing on `[0, ∞)` and zero at zero. Almost surely, at
all real times `s ≥ 0`, the count is the greatest completed index, including ties at `s` as in
`renewalProcess_specification`. The current patch yields nothing during travel and at most its
total gain thereafter.

Source: [K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (§1.2, Theorem 1.2,
equation (4) and its proof)][sigman2018renewal] (not read; unverified), for partial rewards. -/
public theorem ae_last_completed_patch :
    let L (j : ℕ) (ω : Ω) := (X j ω).1 + t (X j ω).2
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s →
      let n := count L s.toNNReal ω
      let D := arrivalTime L n ω
      let a := (X n ω).1
      let i := (X n ω).2
      let u := max 0 (s - D - a)
      IsGreatest {j | arrivalTime L j ω ≤ s} n ∧
        (s ≤ D + a → g i u = 0) ∧ 0 ≤ g i u ∧ g i u ≤ g i (t i) := by
  intro L
  obtain ⟨q, hq⟩ := (patch_cycle_law P X p τ t g hm hn hi hd hp hT hE hτ ht).1
  have hc := (renewalProcess_specification q).2.1
  rw [hq] at hc
  filter_upwards [hc] with ω hω s hs
  intro n D a i u
  have cut : ∀ j, arrivalTime L j ω ≤ s ↔ j ≤ n := by
    simpa only [Real.coe_toNNReal s hs] using (hω.2 s.toNNReal).2.2.1
  have hnxt : s < arrivalTime L (n + 1) ω :=
    lt_of_not_ge fun h => Nat.not_succ_le_self n ((cut _).mp h)
  rw [arrivalTime_succ] at hnxt
  change s < D + (a + t i) at hnxt
  have hu : 0 ≤ u := le_max_left ..
  refine ⟨⟨(cut n).mpr le_rfl, fun j hj => (cut j).mp hj⟩, ?_, hpos i u hu,
    hmono i hu (ht i) (max_le (ht i) (by linarith))⟩
  intro h
  rw [show u = 0 from max_eq_left (by linarith : s - D - a ≤ 0), hg]

/-- In a finite nonempty family of patches with type probabilities `p`, take iid pairs of
nonnegative travel time and type on a probability space. The travel mean `τ` is finite and
positive. For fixed nonnegative residence times `t` and gains nonnegative and nondecreasing on
`[0, ∞)` with value zero at zero, the gain by time `s` consists of the completed rewards and
the current gain after travel. Almost surely its ratio to `s` tends to `intakeRate p g τ t`,
namely `(∑ i, p i * g i (t i)) / (τ + ∑ i, p i * t i)`. This is the patch model instance of
`RenewalProcess.ae_tendsto_reward_div`. Travel may depend on type.

Source: [K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (§1.2, Theorem 1.2,
equation (4) and its proof)][sigman2018renewal] (not read; unverified), for partial rewards. -/
public theorem continuous_intake_limit :
    let L (j : ℕ) (ω : Ω) := (X j ω).1 + t (X j ω).2
    let R (j : ℕ) (ω : Ω) := g (X j ω).2 (t (X j ω).2)
    let G (s : ℝ) (ω : Ω) :=
      let n := count L s.toNNReal ω
      (∑ j ∈ Finset.range n, R j ω) + g (X n ω).2 (max 0 (s - arrivalTime L n ω - (X n ω).1))
    ∀ᵐ ω ∂P, Tendsto (fun s : ℝ => G s ω / s) atTop (𝓝 (intakeRate p g τ t)) := by
  intro L R G
  obtain ⟨⟨q, hq⟩, hind, hid, iL, iR, eL, eR, _⟩ :=
    patch_cycle_law P X p τ t g hm hn hi hd hp hT hE hτ ht
  let l (s : ℝ≥0) (ω : Ω) :=
    let n := count L s ω
    g (X n ω).2 (max 0 ((s : ℝ) - arrivalTime L n ω - (X n ω).1))
  have bound : ∀ᵐ ω ∂P, ∀ s, |l s ω| ≤ |R (count L s ω) ω| := by
    filter_upwards [ae_last_completed_patch P X p τ t g hm hn hi hd hp hT hE hτ ht hg hpos hmono]
      with ω hω s
    have h := (hω s s.coe_nonneg).2.2
    rw [Real.toNNReal_coe] at h
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_abs_self _)
  have hr : q.IsPositiveRecurrent := q.isPositiveRecurrent_iff_integrable.mpr (hq.symm ▸ iL)
  have h := q.ae_tendsto_reward_div hr R
  rw [hq] at h
  have hlim := (h hind hid iR l bound).1
  rw [eL, eR] at hlim
  filter_upwards [hlim] with ω hω
  refine (hω.comp Real.tendsto_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply, l, G, L, Real.coe_toNNReal s hs]

end Domains.Biology.Ecology.MarginalValue
