/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.PosteriorInfoGainIdentity
import Mathlib.Tactic

/-!
# Tests for the information gain of a round as a sum of divergences

* The observation of a draw $(a, b, y)$ is $(a, y_a)$. This example assumes nothing: the draw is
  given explicitly.
* For every policy, the information gain of a round is almost surely nonnegative, as a weighted
  sum of divergences. This example assumes a finite measure, a finite nonempty set of actions with
  measurable singletons, a nonempty standard Borel space of outcomes, and a measurable optimal
  action, measurable actions and measurable outcomes.
* The identity itself, for every policy. This example assumes a finite measure, a finite nonempty
  set of actions with measurable singletons, a nonempty standard Borel space of outcomes, and a
  measurable optimal action, measurable actions and measurable outcomes.
-/

namespace CSLibExtTest.PosteriorInfoGainIdentity

open MeasureTheory ProbabilityTheory InformationTheory
open Cslib.MachineLearning.PosteriorInformationRatio

/-- For the explicit draw with action played $1$, optimal action $2$ and outcome vector
$a \mapsto 10a$ on three actions, the observation keeps the action played and its outcome,
$(1, 10)$. -/
example : drawObs ((1 : Fin 3), (2 : Fin 3), fun a : Fin 3 => (a : ℕ) * 10) = (1, 10) := rfl

/-- On a finite measure space with a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, for measurable optimal action, actions and outcomes and
every policy, the posterior information gain of round $t$ about the optimal action is almost surely
nonnegative. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
    {Y : ℕ → Ω → 𝒜 → 𝒴} {t : ℕ} (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) :
    ∀ᵐ ω ∂P, 0 ≤ posteriorInfoGain P Astar A Y t ω := by
  filter_upwards [posteriorInfoGain_ae_eq_sum_klDiv hAstar hA hY] with ω h
  rw [h]
  exact Finset.sum_nonneg fun b _ => mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg

/-- On a finite measure space with a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, for measurable optimal action, actions and outcomes and
every policy, the posterior information gain of round $t$ is almost surely the weighted sum of the
Kullback–Leibler divergences of the posterior laws of the observation given each optimal action of
positive posterior probability from the posterior law of the observation. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
    {Y : ℕ → Ω → 𝒜 → 𝒴} {t : ℕ} (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) :
    ∀ᵐ ω ∂P, posteriorInfoGain P Astar A Y t ω =
      ∑ b ∈ Finset.univ.filter (fun b => 0 < posteriorProb P Astar A Y t (history A Y t ω) b),
        posteriorProb P Astar A Y t (history A Y t ω) b *
          (klDiv (posteriorCondObsLaw P Astar A Y t (history A Y t ω) b)
            (posteriorObsLaw P Astar A Y t (history A Y t ω))).toReal :=
  posteriorInfoGain_ae_eq_sum_klDiv hAstar hA hY

end CSLibExtTest.PosteriorInfoGainIdentity
