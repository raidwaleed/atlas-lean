/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DecisionMaking.EstimationToDecisionsRegret

/-!
# Tests for the regret of estimation to decisions

In the examples the decisions are countable or the space of rewards and observations is countably
generated, the problem is realizable, and the learner follows estimation to decisions with scale
$\gamma \ge 0$ and slack $\eta$; these are hypotheses.

* Against an oracle that always outputs the model generating the data, the regret of $T$ rounds is
  at most $T$ times the coefficient relative to that model, plus $T \eta$, on every history.
* For a finite class $\mathcal M$ and an oracle whose estimates are mixtures of models of
  $\mathcal M$ and which has estimation bound $\log|\mathcal M| + 2\log(1/\delta)$ at confidence
  $\delta \in (0, 1]$, both hypotheses as well, the regret of $T$ rounds is at most
  $T \mathrm{dec}_\gamma(\mathcal M) + T \eta + \gamma(\log|\mathcal M| + 2\log(1/\delta))$ with
  probability at least $1 - \delta$.
-/

namespace CSLibExtTest.MachineLearning.DecisionMaking.EstimationToDecisionsRegretTests

open MeasureTheory MathlibExt.Probability.HellingerDistance Cslib.MachineLearning.DecisionMaking

variable {D O : Type} [MeasurableSpace D] [MeasurableSpace O]
  [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)] (P : RealizableProblem D O)
  {γ η : ℝ} {p : Learner D O}

/-- Against an oracle that always outputs the model generating the data. -/
example (hγ : 0 ≤ γ) (hp : IsE2DLearner γ P.models ⟨fun _ _ ↦ P.truth⟩ η p) {T : ℕ}
    (h : History D O T) :
    P.conditionalRegret p h ≤ T * decRef γ P.models P.truth + T * η := by
  have hzero : estimationError P.truth.val p ⟨fun _ _ ↦ P.truth⟩ T h = 0 := by
    simp [estimationError, hellingerDist_self]
  have := P.conditionalRegret_le_iSup_decRef hγ (𝓜' := {P.truth.val})
    (fun _ _ ↦ Set.mem_singleton _) hp h
  rw [hzero, mul_zero, add_zero] at this
  simpa using this

/-- For a finite class and an oracle with estimates in its mixtures and estimation bound
$\log|\mathcal M| + 2\log(1/\delta)$. -/
example (hγ : 0 ≤ γ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) [Fintype P.models]
    {oracle : EstimationOracle D O} (hmix : oracle.EstimatesIn (mixtures P.models))
    (hp : IsE2DLearner γ P.models oracle η p) {T : ℕ}
    (hbound : HasEstimationBound P.models oracle T δ
      (Real.log (Fintype.card P.models) + 2 * Real.log (1 / δ))) :
    1 - δ ≤ (historyLaw P.truth p T).real {h | P.conditionalRegret p h ≤
      T * dec γ P.models + T * η +
        γ * (Real.log (Fintype.card P.models) + 2 * Real.log (1 / δ))} :=
  P.measureReal_conditionalRegret_le hγ hδ.1.le hmix hp hbound

end CSLibExtTest.MachineLearning.DecisionMaking.EstimationToDecisionsRegretTests
