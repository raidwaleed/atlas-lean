/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.SampledQLearning

/-!
# Tests for discounted Q-learning with sampled rewards and transitions

* With $\gamma = 0$, Q-learning averages the sampled rewards, and its iterates converge almost
  surely to the mean rewards $r(s, a)$. The example assumes the hypotheses of the theorem with
  $\gamma = 0$.
* The planned independence of the samples of one time from each other and from the past gives
  the independence of each sample from the past, the hypothesis of the general theorems. The
  example assumes that independence for one time.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.SampledQLearning

open MeasureTheory Filter Topology Set ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.QLearning
open Cslib.Algorithms.Lean.MarkovDecision

/-- With $\gamma = 0$ the iterates converge almost surely to the mean rewards. -/
example {Ω S A : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : MDP S A ℝ} (hM : M.Stochastic)
    (κ : RewardTransitionKernel S A)
    (hκ2 : ∀ s a, Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ.law s a))
    (hκP : ∀ s a s', (κ.law s a).real (univ ×ˢ {s'}) = M.prob s a s')
    (hκr : ∀ s a, M.reward s a = ∫ z, z.1 ∂(κ.law s a))
    {Q : ℕ → Ω → S × A → ℝ} {α R : S × A → ℕ → Ω → ℝ} {Y : S × A → ℕ → Ω → S}
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hα : ∀ i t, Measurable[ℱ t] (α i t))
    (hRY : ∀ i t, Measurable[ℱ (t + 1)] fun ω ↦ (R i t ω, Y i t ω))
    (hlaw : ∀ i t, μ.map (fun ω ↦ (R i t ω, Y i t ω)) = κ.law i.1 i.2)
    (hind : ∀ i t,
      Indep (ℱ t) (MeasurableSpace.comap (fun ω ↦ (R i t ω, Y i t ω)) inferInstance) μ)
    (hQ : ∀ t ω i, Q (t + 1) ω i =
      Q t ω i + α i t ω * (R i t ω + 0 * qMax (Q t ω) (Y i t ω) - Q t ω i))
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    {C : ℝ} (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Q t ω) atTop (𝓝 fun p ↦ M.reward p.1 p.2) := by
  have h := ae_tendsto_optimalQ_of_samples hM le_rfl zero_lt_one κ hκ2 hκP hκr hQ0 hα hRY hlaw
    hind hQ hα01 hα_div hα_sq
  have e : optimalQ M 0 hM le_rfl zero_lt_one = fun p ↦ M.reward p.1 p.2 := by
    rw [← qBellman_optimalQ hM le_rfl zero_lt_one]
    funext p
    simp [qBellman, qValue]
  rwa [e] at h

/-- Independence of the samples of one time and of the past gives independence of each sample
from the past. -/
example {Ω ι β : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace β] {μ : Measure Ω}
    (𝒢 : MeasurableSpace Ω) (Z : ι → Ω → β)
    (h : iIndep (fun j : Option ι ↦ j.elim 𝒢 fun i ↦ MeasurableSpace.comap (Z i) inferInstance)
      μ) (i : ι) :
    Indep 𝒢 (MeasurableSpace.comap (Z i) inferInstance) μ :=
  h.indep (i := none) (j := some i) (Option.some_ne_none i).symm

end CSLibExtTest.MachineLearning.StochasticApproximation.SampledQLearning
