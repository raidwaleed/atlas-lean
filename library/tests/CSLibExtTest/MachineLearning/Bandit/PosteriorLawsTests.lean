/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.PosteriorLaws
import Mathlib.Tactic

/-!
# Tests for posterior laws and the regret identity

* Before round $0$ the history is empty, so its $\sigma$-algebra is trivial.
* Under Thompson sampling, almost surely the posterior expected reward gap is the sum, over the
  actions of positive posterior probability, of their posterior probabilities times their mean
  shifts.
* The posterior law of the outcome of an action is the mixture of its laws given the optimal
  action.

The second example takes the theorem's hypotheses as given, with $|R| \le 1$.
-/

namespace CSLibExtTest.PosteriorLaws

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.PosteriorInformationRatio CSLibExt.MachineLearning.OnlineToBatch

/-- Before round $0$ the history is empty and generates the trivial $\sigma$-algebra. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] (A : ℕ → Ω → 𝒜)
    (Y : ℕ → Ω → 𝒜 → 𝒴) :
    MeasurableSpace.comap (history A Y 0) inferInstance = ⊥ := by
  rw [← pastSigma_eq_comap_history]
  simp [pastSigma]

/-- Under Thompson sampling, the gap is almost surely a sum of posterior probabilities times mean
shifts over the actions of positive posterior probability. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
    {Y : ℕ → Ω → 𝒜 → 𝒴} {R : 𝒴 → ℝ} {t : ℕ} (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s)) (hR : Measurable R)
    (hRC : ∀ y, |R y| ≤ 1) (hTS : IsPosteriorSampling P Astar A Y t) :
    ∀ᵐ ω ∂P, posteriorGap P Astar A Y R t ω =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
        posteriorProb P Astar A Y t (history A Y t ω) a *
          posteriorMeanShift P Astar A Y t R (history A Y t ω) a a :=
  posteriorGap_ae_eq_sum hAstar hA hY hTS hR hRC

/-- The posterior law of the outcome of an action is the mixture of its laws given the optimal
action, at every history. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (Astar : Ω → 𝒜) (A : ℕ → Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴)
    (t : ℕ) (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) :
    posteriorOutcomeLaw P Astar A Y t h a =
      ∑ b, ENNReal.ofReal (posteriorProb P Astar A Y t h b) •
        posteriorCondOutcomeLaw P Astar A Y t h a b :=
  posteriorOutcomeLaw_eq_sum h a

end CSLibExtTest.PosteriorLaws
