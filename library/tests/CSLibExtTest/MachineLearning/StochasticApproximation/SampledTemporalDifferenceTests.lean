/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.SampledTemporalDifference

/-!
# Tests for discounted TD(0) with sampled rewards and transitions

* With $\gamma = 0$, TD(0) averages the sampled rewards, and its iterates converge almost surely
  to the mean rewards $r(s, \pi(s))$. The example assumes the hypotheses of the theorem with
  $\gamma = 0$ and a finite nonempty set of actions.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.SampledTemporalDifference

open MeasureTheory Filter Topology Set ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.QLearning
open Cslib.Algorithms.Lean.MarkovDecision

/-- With $\gamma = 0$ the iterates converge almost surely to the mean rewards. -/
example {Ω S A : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : MDP S A ℝ} (hM : M.Stochastic) (π : S → A)
    (κ : S → Measure (ℝ × S)) [∀ s, IsProbabilityMeasure (κ s)]
    (hκ2 : ∀ s, Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ s))
    (hκP : ∀ s s', (κ s).real (univ ×ˢ {s'}) = M.prob s (π s) s')
    (hκr : ∀ s, M.reward s (π s) = ∫ z, z.1 ∂(κ s))
    {V : ℕ → Ω → S → ℝ} {α R : S → ℕ → Ω → ℝ} {Y : S → ℕ → Ω → S}
    (hV0 : Measurable[ℱ 0] (V 0)) (hα : ∀ s t, Measurable[ℱ t] (α s t))
    (hRY : ∀ s t, Measurable[ℱ (t + 1)] fun ω ↦ (R s t ω, Y s t ω))
    (hlaw : ∀ s t, μ.map (fun ω ↦ (R s t ω, Y s t ω)) = κ s)
    (hind : ∀ s t,
      Indep (ℱ t) (MeasurableSpace.comap (fun ω ↦ (R s t ω, Y s t ω)) inferInstance) μ)
    (hV : ∀ t ω s, V (t + 1) ω s =
      V t ω s + α s t ω * (R s t ω + 0 * V t ω (Y s t ω) - V t ω s))
    (hα01 : ∀ᵐ ω ∂μ, ∀ s t, α s t ω ∈ Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ s, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α s t ω) atTop atTop)
    {C : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ s n, ∑ t ∈ Finset.range n, α s t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ V t ω) atTop (𝓝 fun s ↦ M.reward s (π s)) := by
  have h := ae_tendsto_policyValue_of_samples hM le_rfl zero_lt_one π κ hκ2 hκP hκr hV0 hα hRY
    hlaw hind hV hα01 hα_div hα_sq
  have e : policyValue M 0 hM le_rfl zero_lt_one π = fun s ↦ M.reward s (π s) := by
    rw [← policyBellman_policyValue hM le_rfl zero_lt_one π]
    funext s
    simp [policyBellman, qValue]
  rwa [e] at h

end CSLibExtTest.MachineLearning.StochasticApproximation.SampledTemporalDifference
