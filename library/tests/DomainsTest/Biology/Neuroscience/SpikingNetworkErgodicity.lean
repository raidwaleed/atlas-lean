/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PoissonWindowNetwork
import Mathlib.Probability.Distributions.Bernoulli

/-!
**Two-neuron window circuits with feedback and switching input.** Each unit-length bin records
two Poisson spike counts. The first neuron's rate increases after the second neuron fires, while
the input selects the second neuron's rate. The two-state input is not independent across bins:
it always leaves the high state and leaves the low state with probability one half.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathlibExt.Probability.TotalVariationDistance
open Domains.Biology.Neuroscience.SpikingNetworkErgodicity
open Domains.Biology.Neuroscience.PoissonWindowNetwork

namespace DomainsTest.Biology.Neuroscience.SpikingNetworkErgodicity

private abbrev History := Bool → ℕ

private def rate (input : Bool) (z : History) (neuron : Bool) : ℝ≥0 :=
  if neuron then (if input then 2 else 1) else (if z true = 0 then 1 else 2)

private theorem bounded (i : Bool) (z : History) : ∑ j, rate i z j ≤ 4 := by
  cases i <;> by_cases hz : z true = 0 <;> norm_num [Fintype.sum_bool, rate, hz]

private noncomputable abbrev net (i : Bool) := windowKernel 1 (rate i)

private theorem testFixedSilence (z : History) : 0 < Real.exp (-4) ∧
    ENNReal.ofReal (Real.exp (-4)) ≤ net false z {0} := by
  exact ⟨Real.exp_pos _, by simpa using silenceReset 1 4 (rate false) z (bounded false z)⟩

private theorem testFixed : ∃ π : ProbabilityMeasure History,
    Kernel.UniformBlockLimit (fun n : ℕ ↦ net false ^ n) 1 (1 - Real.exp (-4)) π ∧
    ∀ (μ : ProbabilityMeasure History) (n : ℕ),
      totalVariationDist (((net false ^ n) ∘ₘ μ.toMeasure).map
        (fun z (j : ({false} : Set Bool)) ↦ z j.val))
        (π.toMeasure.map (fun z (j : ({false} : Set Bool)) ↦ z j.val)) ≤
        (1 - Real.exp (-4)) ^ n := by
  obtain ⟨π, hπ⟩ := windowErgodicity 1 4 (rate false) (bounded false)
  refine ⟨π, by simpa using hπ, fun μ n ↦ ?_⟩
  simpa using subsetMarginal hπ (fun j (z : History) ↦ z j) measurable_pi_apply {false} μ n 0

private noncomputable def input : Kernel Bool Bool :=
  ⟨fun i ↦ bernoulliMeasure false (!i) ⟨1 / 2, by norm_num, by norm_num⟩, Measurable.of_discrete⟩

private instance instMarkovInput : IsMarkovKernel input where
  isProbabilityMeasure i := inferInstanceAs (IsProbabilityMeasure
    (bernoulliMeasure false (!i) ⟨1 / 2, by norm_num, by norm_num⟩))

private theorem input_mixes : ∃ π : ProbabilityMeasure Bool, ∀ n : ℕ, ∀ i,
    totalVariationDist ((input ^ n) i) π.toMeasure ≤ 1 * (1 / 2 : ℝ) ^ n := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  obtain ⟨π, hπ⟩ := fixedInput (fun n : ℕ ↦ input ^ n) (Kernel.pow_add input) 1
    ⟨Real.log 2, hlog⟩ false (by
      intro i B hB hfalse
      classical
      change Real.exp (-Real.log 2) ≤ ((input ^ (1 : ℕ)) i).real B
      rw [pow_one, hexp]
      change _ ≤ (bernoulliMeasure false (!i) _).real B
      rw [bernoulliMeasure_real_apply _ hB, ite_eq_left hfalse]
      split
      · norm_num
      · exact le_rfl)
  refine ⟨π, fun n i ↦ ?_⟩
  have hn := hπ.2.2.2 n 0 ⟨Measure.dirac i, inferInstance⟩
  change totalVariationDist ((input ^ (n • 1 + 0) : Kernel Bool Bool) ∘ₘ Measure.dirac i)
    π.toMeasure ≤ (1 - Real.exp (-Real.log 2)) ^ n at hn
  have hd : (input ^ n) ∘ₘ Measure.dirac i = (input ^ n) i :=
    Measure.dirac_bind (input ^ n).measurable i
  simpa only [hexp, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show n • (1 : ℕ) + 0 = n by simp, hd, one_mul] using hn

private noncomputable def joint : Kernel (Bool × History) (Bool × History) :=
  ⟨fun x ↦ (input x.1).prod (net x.1 x.2), Measurable.of_discrete⟩

private instance instMarkovJoint : IsMarkovKernel joint where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure ((input x.1).prod (net x.1 x.2)))

private theorem input_autonomous (n : ℕ) (x : Bool × History) :
    ((joint ^ n) x).map Prod.fst = (input ^ n) x.1 := by
  induction n generalizing x with
  | zero => simp [show (1 : Kernel (Bool × History) _) = Kernel.id from rfl,
      show (1 : Kernel Bool Bool) = Kernel.id from rfl, Kernel.id_apply]
  | succ n ih =>
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Kernel.pow_add, Kernel.pow_add,
      pow_one, pow_one, Kernel.comp_apply' _ _ _ (measurable_fst hB), Kernel.comp_apply' _ _ _ hB]
    have hrow (y : Bool × History) : (joint ^ n) y (Prod.fst ⁻¹' B) = (input ^ n) y.1 B := by
      rw [← Measure.map_apply measurable_fst hB, ih]
    simp_rw [hrow]
    have hp : (joint x).map Prod.fst = input x.1 := by simp [joint]
    rw [← hp, lintegral_map ((input ^ n).measurable_coe hB) measurable_fst]

private theorem joint_silent (x : Bool × History) (B : Set (Bool × History))
    (hB : MeasurableSet B) : ENNReal.ofReal (Real.exp (-4)) * input x.1
      ((fun i ↦ (i, (0 : History))) ⁻¹' B) ≤ joint x B := by
  change _ ≤ ((input x.1).prod (net x.1 x.2)) B
  rw [Measure.prod_apply hB]
  have hm : ∀ᵐ _i ∂input x.1, ENNReal.ofReal (Real.exp (-4)) ≤ net x.1 x.2 {0} :=
    Filter.Eventually.of_forall fun _ ↦ by
      simpa using silenceReset 1 4 (rate x.1) x.2 (bounded x.1 x.2)
  simpa only [Measure.map_id, id_eq] using conditionalSilence (input x.1) id measurable_id 0
    (fun _ ↦ net x.1 x.2) _ hm hB

private theorem testMarkov : ∃ k : ℕ, ∃ π : ProbabilityMeasure (Bool × History),
    Kernel.UniformBlockLimit (fun n : ℕ ↦ joint ^ n) (k + 1) (1 - Real.exp (-4) / 2) π ∧
    ∀ (μ : ProbabilityMeasure (Bool × History)) (n : ℕ),
      totalVariationDist (((joint ^ (n * (k + 1))) ∘ₘ μ.toMeasure).map
        (fun x (j : ({true} : Set Bool)) ↦ x.2 j.val))
        (π.toMeasure.map (fun x (j : ({true} : Set Bool)) ↦ x.2 j.val)) ≤
        (1 - Real.exp (-4) / 2) ^ n := by
  obtain ⟨πI, hI⟩ := input_mixes
  obtain ⟨k, _, _, π, hπ⟩ := markovInput (fun n : ℕ ↦ joint ^ n) (fun n : ℕ ↦ input ^ n)
    1 1 0 4 πI 1 (1 / 2) (by norm_num) (by norm_num) (Kernel.pow_add joint) input_autonomous
    (by simpa using hI) (by simpa using joint_silent)
  refine ⟨k, π, by simpa using hπ, fun μ n ↦ ?_⟩
  simpa using subsetMarginal hπ (fun j (x : Bool × History) ↦ x.2 j)
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd) {true} μ n 0

end DomainsTest.Biology.Neuroscience.SpikingNetworkErgodicity
