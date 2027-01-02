/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RandomRewardRun

/-!
# Tests for the total reward of a run

For a finite type of states and a countable type of actions with measurable points, a finite MDP
with reward distributions on $[0, 1]$, a learning algorithm (a law of the action at every time
given the history) and a start state:

* the total reward $R(T) = r_0 + \dots + r_{T-1}$ of $T$ steps lies in $[0, T]$ almost surely;
* each step adds the expected mean reward of its state and action:
  $\mathbb{E}[R(T + 1)] = \mathbb{E}[R(T)] + \mathbb{E}[\bar r(s_T, a_T)]$;
* the law of the first $t$ steps is a probability measure.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RandomRewardRun

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.RandomReward

variable {S A : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

/-- For a finite state type and a countable action type, both with measurable points, a finite MDP
with reward distributions, a learning algorithm, a start state and $T$ steps, the total reward lies
in $[0,T]$ almost surely. -/
example (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) (T : ℕ) :
    ∀ᵐ ω ∂M.runMeasure ρ s₀, totalReward T ω ∈ Set.Icc (0 : ℝ) T :=
  ae_totalReward_mem_Icc M ρ s₀ T

/-- For a finite state type and a countable action type, both with measurable points, a finite MDP
with reward distributions, a learning algorithm, a start state and $T$ steps,
$\mathbb{E}[R(T+1)]=\mathbb{E}[R(T)]+\mathbb{E}[\bar r(s_T,a_T)]$, where $\bar r$ is the mean
reward. -/
example (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) (T : ℕ) :
    expectedTotalReward M ρ s₀ (T + 1) = expectedTotalReward M ρ s₀ T +
      ∫ ω, M.reward (RunPoint.state T (ω T)) (actionAt T ω) ∂M.runMeasure ρ s₀ :=
  expectedTotalReward_succ M ρ s₀ T

/-- For a finite state type and a countable action type, both with measurable points, a finite MDP
with reward distributions, a learning algorithm, a start state and $t$ steps, the law of the first
$t$ steps is a probability measure. -/
example (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) (t : ℕ) :
    IsProbabilityMeasure (prefixLaw M ρ s₀ t) :=
  inferInstance

end CSLibExtTest.Algorithms.Lean.MDP.RandomRewardRun
