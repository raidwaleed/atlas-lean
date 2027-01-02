/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.InformationRatioRankBound
import CSLibExt.MachineLearning.Bandit.FreshRandomization
import Mathlib.Tactic

/-!
# Tests for the information ratio bound under linear mean rewards

* Thompson sampling with fresh randomization has information ratio at most $K / 2$ in every round.
  This example assumes a probability measure, a finite nonempty set of actions with measurable
  singletons, a nonempty standard Borel space of outcomes, Thompson sampling with fresh
  randomization, a measurable optimal action, measurable outcomes, randomizations and reward, and a
  reward with values in $[0, 1]$.
* With two actions the bound is $1$. This example assumes a finite measure, the two Boolean values
  as actions, a nonempty standard Borel space of outcomes, a measurable optimal action, measurable
  actions and outcomes, posterior sampling in the round and a measurable reward with values in
  $[0, 1]$.
* The bound $d / 2$ under linear posterior mean rewards. This example assumes a finite measure, a
  finite nonempty set of actions with measurable singletons, a nonempty standard Borel space of
  outcomes, a measurable optimal action, measurable actions and outcomes, posterior sampling in the
  round, a measurable reward with values in $[0, 1]$, features $x_a \in \mathbb{R}^d$ and, almost
  surely at the history, for every optimal action $b$ of positive posterior probability, some
  $\theta$ with $\int R \, dQ_{a \mid b} = \langle x_a, \theta \rangle$ for every action $a$.
-/

namespace CSLibExtTest.InformationRatioRankBound

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.PosteriorInformationRatio

/-- On a probability space with finite nonempty actions with measurable singletons and a
nonempty standard Borel outcome space, Thompson sampling with measurable optimal action, outcomes
and fresh randomizations has information ratio at most half the number $K$ of actions in every
round, for every measurable reward with values in $[0,1]$. -/
example {Ω 𝒜 𝒴 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒰] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {R : 𝒴 → ℝ}
    (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (Fintype.card 𝒜 / 2) :=
  posteriorInfoRatio_le_card_div_two hAstar (hTS.1.measurable_action hY hU) hY
    (hTS.isPosteriorSampling hAstar hY hU t) hR (c := 0) (by simpa using hR01)

/-- On a finite measure space with the two Boolean actions, a nonempty standard Borel outcome
space, measurable optimal action, actions and outcomes, posterior sampling in round $t$, and a
measurable reward in $[0,1]$, the information ratio of round $t$ is at most $1$. -/
example {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] (P : Measure Ω) [IsFiniteMeasure P] {Astar : Ω → Bool} {A : ℕ → Ω → Bool}
    {Y : ℕ → Ω → Bool → 𝒴} {R : 𝒴 → ℝ} {t : ℕ} (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ 1 := by
  filter_upwards [posteriorInfoRatio_le_card_div_two hAstar hA hY hTS hR (c := 0)
    (by simpa using hR01)] with ω h
  simpa using h

/-- On a finite measure space with finite nonempty actions with measurable singletons and a nonempty
standard Borel outcome space, measurable optimal action, actions and outcomes, posterior sampling in
round $t$, and a measurable reward in $[0,1]$, if the posterior conditional mean-reward vector for
every optimal action of positive posterior probability is linear in fixed features in $\mathbb R^d$,
then the information ratio of round $t$ is at most $d/2$. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
    {Y : ℕ → Ω → 𝒜 → 𝒴} {R : 𝒴 → ℝ} {t d : ℕ} (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) (x : 𝒜 → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ᵐ ω ∂P, ∀ b, 0 < posteriorProb P Astar A Y t (history A Y t ω) b →
      ∃ θ : EuclideanSpace ℝ (Fin d), ∀ a, ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t
        (history A Y t ω) a b = inner ℝ (x a) θ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (d / 2) :=
  posteriorInfoRatio_le_dim_div_two hAstar hA hY hTS hR (c := 0) (by simpa using hR01) x hlin

end CSLibExtTest.InformationRatioRankBound
