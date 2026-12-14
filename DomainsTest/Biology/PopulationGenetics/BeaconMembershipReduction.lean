/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.BeaconMembershipReduction
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.PopulationGenetics.BeaconMembershipReduction`

Covers `likelihoodRatioTest_reduces_to_yes_count` with a concrete positive nonzero Bernoulli
product beacon ($D_N = 1/2$, $\delta D_{N-1} = 1/4$) and a genuine negative boundary test
dropping only `hD1 : D N < 1` ($D_N = 1$, where the asymptotic normal level $\alpha = 1/2$ fails).
-/

namespace DomainsTest.Biology.PopulationGenetics.BeaconMembershipReduction

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.BeaconMembershipWanted
open scoped unitInterval Topology

private noncomputable def answer (b : Bool) : ℝ := if b then 1 else 0

private lemma measurable_answer : Measurable answer := measurable_of_countable _

private noncomputable abbrev answerLaw (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false p

private lemma measurable_answer_apply (i : ℕ) :
    Measurable fun ω : ℕ → Bool => answer (ω i) :=
  measurable_answer.comp (measurable_pi_apply i)

private lemma answer_eq_zero_or_one (i : ℕ) (ω : ℕ → Bool) :
    answer (ω i) = 0 ∨ answer (ω i) = 1 := by
  cases ω i <;> simp [answer]

private lemma iIndepFun_answer (p : I) :
    iIndepFun (fun i (ω : ℕ → Bool) => answer (ω i)) (answerLaw p) :=
  iIndepFun_infinitePi (fun _ => measurable_answer)

private lemma answerLaw_no (p : I) (i : ℕ) :
    (answerLaw p).real {ω | answer (ω i) = 0} = 1 - p := by
  have hset : {ω : ℕ → Bool | answer (ω i) = 0} = (fun ω => ω i) ⁻¹' {false} := by
    ext ω
    cases h : ω i <;> simp [answer, h]
  rw [hset, ← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton false),
    Measure.infinitePi_map_eval]
  simp

private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def threeQuartersI : I := ⟨3 / 4, by norm_num, by norm_num⟩
private noncomputable def zeroI : I := ⟨0, le_rfl, zero_le_one⟩

/-- Positive nonzero test: concrete beacon with $D_N = 1/2$ and $\delta D_{N-1} = 1/4$
verifying the binomial count probability $P_0(S_2 = 1) = 1/2 > 0$, negative slope $C < 0$,
and $1.64 < z_{0.95} < 1.65$. -/
example :
    (answerLaw halfI).real {ω | ∑ i ∈ Finset.range 2, answer (ω i) = 1} = 1 / 2 ∧
    Real.log ((1 / 2 : ℝ) * (1 / 2) * (1 - 1 / 2) / ((1 / 2) * (1 - (1 / 2) * (1 / 2)))) < 0 ∧
    (1.64 : ℝ) < cdfQuantile (gaussianReal 0 1) 0.95 ∧
    cdfQuantile (gaussianReal 0 1) 0.95 < 1.65 := by
  have h := likelihoodRatioTest_reduces_to_yes_count
    (answerLaw halfI) (answerLaw threeQuartersI)
    (fun i ω => answer (ω i)) measurable_answer_apply answer_eq_zero_or_one
    (fun _ => 1 / 2) 1 (1 / 2)
    (iIndepFun_answer halfI) (fun i => by rw [answerLaw_no]; norm_num [halfI])
    (iIndepFun_answer threeQuartersI) (fun i => by rw [answerLaw_no]; norm_num [threeQuartersI])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, (h.2.1 (by norm_num)).1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hbin := h.2.2.1 2 1
  norm_num [Nat.choose] at hbin
  exact hbin

/-- Genuine negative boundary test: dropping only `hD1 : D N < 1` at $D_N = 1$
($P_0 = \text{answerLaw } 0$, $P_1 = \text{answerLaw } (1/2)$, $\delta = 1/2$) makes the
asymptotic normal rejection-probability limit at $\alpha = 1/2$ false (the null rejection
probability is identically $0 \ne 1/2$). -/
example :
    let P₀ := answerLaw zeroI
    let X : ℕ → (ℕ → Bool) → ℝ := fun i ω => answer (ω i)
    let S : ℕ → (ℕ → Bool) → ℝ := fun n ω => ∑ i ∈ Finset.range n, X i ω
    let z := cdfQuantile (gaussianReal 0 1) (1 - 1 / 2)
    (∀ i, P₀.real {ω | X i ω = 0} = 1) ∧
    ¬ Tendsto (fun n : ℕ =>
      P₀.real {ω | n * (1 - 1) + z * Real.sqrt (n * 1 * (1 - 1)) < S n ω})
      atTop (𝓝 (1 / 2 : ℝ)) := by
  intro P₀ X S z
  have hno : ∀ i, P₀.real {ω | X i ω = 0} = 1 := fun i => by
    rw [answerLaw_no]; norm_num [zeroI]
  refine ⟨hno, fun hlim => ?_⟩
  have hzero : ∀ n : ℕ,
      P₀.real {ω | n * (1 - 1) + z * Real.sqrt (n * 1 * (1 - 1)) < S n ω} = 0 := by
    intro n
    have hset : {ω | (n : ℝ) * (1 - 1) + z * Real.sqrt (n * 1 * (1 - 1)) < S n ω} ⊆
        ⋃ i ∈ (Finset.range n : Set ℕ), {ω | X i ω = 0}ᶜ := by
      intro ω hω
      simp only [sub_self, mul_zero, Real.sqrt_zero, add_zero, Set.mem_ofPred_eq] at hω
      by_contra hall
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_coe,
        not_exists, not_not] at hall
      have hS0 : S n ω = 0 := Finset.sum_eq_zero fun i hi => hall i hi
      linarith
    have hmeas_zero : P₀ (⋃ i ∈ (Finset.range n : Set ℕ), {ω | X i ω = 0}ᶜ) = 0 := by
      rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro i _
      have h1 : P₀ {ω | X i ω = 0} = 1 := by
        have := hno i
        rw [Measure.real, ENNReal.toReal_eq_one_iff] at this
        exact this
      have hm : MeasurableSet {ω | X i ω = 0} :=
        measurable_answer_apply i (measurableSet_singleton 0)
      rw [prob_compl_eq_one_sub hm, h1, tsub_self]
    have hnull : P₀ {ω | (n : ℝ) * (1 - 1) + z * Real.sqrt (n * 1 * (1 - 1)) < S n ω} = 0 :=
      measure_mono_null hset hmeas_zero
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  have h0lim : Tendsto (fun n : ℕ =>
      P₀.real {ω | (n : ℝ) * (1 - 1) + z * Real.sqrt (n * 1 * (1 - 1)) < S n ω})
      atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hzero]
    exact tendsto_const_nhds
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique h0lim hlim
  norm_num at heq

end DomainsTest.Biology.PopulationGenetics.BeaconMembershipReduction
