/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.FreshRandomization
import Mathlib.Tactic

/-!
# Tests for Thompson sampling with fresh randomization

* A deterministic policy is a randomized policy with a trivial randomization. This example assumes a
  probability measure, rules $\pi_t$ from histories to actions that are measurable, and actions
  $A_t = \pi_t(H_t)$.
* Thompson sampling follows posterior sampling in every round, so the regret identity of
  `PosteriorLaws` holds for it. This example assumes a probability measure, a finite nonempty set of
  actions with measurable singletons, a nonempty standard Borel space of outcomes, Thompson sampling
  with fresh randomization, a measurable optimal action, measurable outcomes, randomizations and
  reward, and $|R| \le 1$.
-/

namespace CSLibExtTest.FreshRandomization

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.PosteriorInformationRatio

/-- On a probability space with measurable action and outcome spaces, if measurable rules
$\pi_t$ choose $A_t=\pi_t(H_t)$ from each finite history, then these actions form a randomized
policy whose randomization takes one value and is independent of the optimal action and outcomes. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] (Astar : Ω → 𝒜) (A : ℕ → Ω → 𝒜)
    (Y : ℕ → Ω → 𝒜 → 𝒴) (π : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → 𝒜) (hπ : ∀ t, Measurable (π t))
    (hA : ∀ t ω, A t ω = π t (history A Y t ω)) :
    IsRandomizedPolicy P Astar A Y (fun _ _ => ()) (fun t p => π t p.1) where
  measurable_rule t := (hπ t).comp measurable_fst
  action_eq t ω := hA t ω
  indepFun _ := indepFun_const_left _ _

/-- On a probability space with a finite nonempty action set with measurable singletons and a
nonempty standard Borel outcome space, let Thompson sampling use measurable optimal action, outcomes
and fresh randomizations, and let $R$ be measurable with $|R| \le 1$. In every round $t$, almost
surely the posterior reward gap is the sum, over actions of positive posterior probability, of that
probability times the action's posterior mean shift. -/
example {Ω 𝒜 𝒴 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒰] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {R : 𝒴 → ℝ}
    (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R)
    (hRC : ∀ y, |R y| ≤ 1) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorGap P Astar A Y R t ω =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
        posteriorProb P Astar A Y t (history A Y t ω) a *
          posteriorMeanShift P Astar A Y t R (history A Y t ω) a a := by
  exact posteriorGap_ae_eq_sum hAstar (hTS.1.measurable_action hY hU) hY
    (hTS.isPosteriorSampling hAstar hY hU t) hR hRC

end CSLibExtTest.FreshRandomization
