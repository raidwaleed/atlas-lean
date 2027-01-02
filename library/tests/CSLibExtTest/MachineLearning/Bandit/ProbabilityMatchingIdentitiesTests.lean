/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ProbabilityMatchingIdentities
import Mathlib.Tactic

/-!
# Tests for the information identities under posterior sampling and Thompson sampling

* Under posterior sampling, almost surely the weighted sum of the posterior mutual informations
  equals the double sum of divergences, through the information gain. This example assumes a finite
  measure, a finite nonempty set of actions with measurable singletons, a nonempty standard Borel
  space of outcomes, a measurable optimal action, measurable actions and outcomes, and posterior
  sampling in the round (posterior independence of the action played and probability matching).
* When the optimal action is certain at a history, every posterior mutual information there is $0$.
  This example assumes a finite measure, a finite nonempty set of actions with measurable
  singletons, a nonempty standard Borel space of outcomes, and, at the history, posterior
  probability $1$ for one action and $0$ for every other action.
* Under Thompson sampling with fresh randomization, almost surely the information gain is the
  weighted sum of the posterior mutual informations, in every round. This example assumes a
  probability measure, a finite nonempty set of actions with measurable singletons, a nonempty
  standard Borel space of outcomes, a measurable space of randomizations, Thompson sampling with
  fresh randomization, and a measurable optimal action, measurable outcomes and measurable
  randomizations.
-/

namespace CSLibExtTest.ProbabilityMatchingIdentities

open MeasureTheory ProbabilityTheory InformationTheory
open Cslib.MachineLearning.PosteriorInformationRatio

/-- On a finite measure space with a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, for measurable optimal action, actions and outcomes and a
round $t$ that follows posterior sampling, almost surely the weighted posterior mutual informations
and the double sum of Kullback–Leibler divergences agree, through the information gain. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
    {Y : ℕ → Ω → 𝒜 → 𝒴} {t : ℕ} (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) (hTS : IsPosteriorSampling P Astar A Y t) :
    ∀ᵐ ω ∂P,
      ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
          posteriorProb P Astar A Y t (history A Y t ω) a *
            (posteriorMutualInfo P Astar A Y t (history A Y t ω) a).toReal =
        ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
          ∑ b ∈ Finset.univ.filter (fun b => 0 < posteriorProb P Astar A Y t (history A Y t ω) b),
            posteriorProb P Astar A Y t (history A Y t ω) a *
              posteriorProb P Astar A Y t (history A Y t ω) b *
                (klDiv (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b)
                  (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) a)).toReal := by
  filter_upwards [posteriorInfoGain_ae_eq_sum_posteriorMutualInfo hAstar hA hY hTS] with ω h
  rw [← h.1, h.2]

/-- On a finite measure space with a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, if at a history the posterior probability of one optimal
action $b_0$ is $1$ and that of every other action is $0$, every posterior mutual information there
is $0$: the outcome law given $b_0$ is the outcome law itself. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (Astar : Ω → 𝒜) (A : ℕ → Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴)
    (t : ℕ) (h : Fin t → 𝒜 × 𝒴) (a b₀ : 𝒜) (h1 : posteriorProb P Astar A Y t h b₀ = 1)
    (h0 : ∀ b, b ≠ b₀ → posteriorProb P Astar A Y t h b = 0) :
    posteriorMutualInfo P Astar A Y t h a = 0 := by
  have hQ : posteriorOutcomeLaw P Astar A Y t h a =
      posteriorCondOutcomeLaw P Astar A Y t h a b₀ := by
    rw [posteriorOutcomeLaw_eq_sum, Finset.sum_eq_single b₀ (fun b _ hb => by
      rw [h0 b hb, ENNReal.ofReal_zero, zero_smul]) (fun h => absurd (Finset.mem_univ b₀) h),
      h1, ENNReal.ofReal_one, one_smul]
  rw [posteriorMutualInfo_eq_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_cases hbb : b = b₀
  · rw [hbb, ← hQ, klDiv_self, mul_zero]
  · exact absurd (Finset.mem_filter.1 hb).2 (by rw [h0 b hbb]; exact lt_irrefl 0)

/-- On a probability space with a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes and a measurable space of randomizations, for Thompson
sampling with fresh randomization and measurable optimal action, outcomes and randomizations, in
every round $t$ almost surely the information gain is the weighted sum of the posterior mutual
informations. -/
example {Ω 𝒜 𝒴 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒰] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} (hTS : IsThompsonSampling P Astar A Y U φ)
    (hAstar : Measurable Astar) (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s))
    (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoGain P Astar A Y t ω =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
        posteriorProb P Astar A Y t (history A Y t ω) a *
          (posteriorMutualInfo P Astar A Y t (history A Y t ω) a).toReal := by
  filter_upwards [hTS.posteriorInfoGain_ae_eq_sum_posteriorMutualInfo hAstar hY hU t] with ω h
  exact h.1

end CSLibExtTest.ProbabilityMatchingIdentities
