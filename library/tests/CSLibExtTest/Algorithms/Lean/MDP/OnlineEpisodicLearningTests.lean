/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.OnlineEpisodicLearning
import Mathlib.Tactic

/-!
# Tests for online learning in episodic decision processes

* With one state, one action, the reward $1$ at every stage and the horizon $3$, the optimal value
  of the stage $0$ is $3$, and every history-dependent randomized policy has a value at most $3$.
* The policies whose value is at least $3$ form a measurable set for the $\sigma$-algebra of the
  first $3$ stages.
* Two processes that never differ: the expectation of a function of the observations under one is
  at most its expectation under the other, as no step is bad.

The comparison example assumes that the function takes values at most $1$; its codomain gives
nonnegativity. Every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.OnlineEpisodicLearningTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.OnlineEpisodic

/-- The process with one state and one action that stays in place. -/
private def stay : MDP Unit Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- It is stochastic. -/
private theorem stay_stochastic : stay.Stochastic := ⟨fun _ _ _ => by simp [stay],
  fun _ _ => by simp [stay]⟩

/-- The optimal value of the stage $0$ with the reward $1$ at every stage and horizon $3$ is
$3$. -/
example : OnlineEpisodic.optimalValue stay (fun _ _ _ => 1) 3 0 () = 3 := by
  simp [OnlineEpisodic.optimalValue, optimalValueToGo, bellman, qValue,
    OptimalPolicySets.withReward, stay]
  norm_num

/-- Every history-dependent randomized policy has a value at most $3$. -/
example (π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Unit))) :
    policyValue stay stay_stochastic (fun _ _ _ => 1) 3 () π ≤ 3 := by
  have h := policyValue_le_sum_optimalQ stay stay_stochastic (fun _ _ _ => 1) (H := 3)
    (by norm_num) () π
  have hQ : OnlineEpisodic.optimalQ stay (fun _ _ _ => 1) 3 0 () () = 3 := by
    simp [OnlineEpisodic.optimalQ, OnlineEpisodic.optimalValue, optimalValueToGo, bellman, qValue,
      OptimalPolicySets.withReward, stay]
    norm_num
  have hsum := (π.actionLaw 0 ()).tsum_coe
  rw [tsum_fintype, Fintype.sum_unique] at hsum
  simp only [Fintype.sum_unique, hQ, hsum, ENNReal.toReal_one, one_mul] at h
  exact h

/-- The policies whose value is at least $3$ form a measurable set. -/
example : MeasurableSet {π : StagePolicy Unit Unit 3 |
    3 ≤ policyValue stay stay_stochastic (fun _ _ _ => 1) 3 () π.toPolicy} :=
  measurableSet_le measurable_const (measurable_policyValue _ _ _ 3 ())

/-- Two processes that never differ give the same expectations up to the probability of a bad step,
which is that of the empty event, for a function with values at most $1$. -/
example (act : (t : ℕ) → (Fin t → Unit × Unit × ℝ × Unit) → Unit → PMF Unit) (T : ℕ)
    (g : (Fin T → Unit × Unit × ℝ × Unit) → ENNReal) (hg : ∀ x, g x ≤ 1) :
    ∑' x, transcriptLaw stay stay_stochastic (fun _ _ _ => 1) 3 () act T x * g x ≤
      ∑' x, transcriptLaw stay stay_stochastic (fun _ _ _ => 1) 3 () act T x * g x +
        (transcriptLaw stay stay_stochastic (fun _ _ _ => 1) 3 () act T).toOuterMeasure
          {_x | ∃ _i : Fin T, False} :=
  tsum_transcriptLaw_mul_le (fun _ _ _ => False) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) T g hg

end CSLibExtTest.Algorithms.Lean.MDP.OnlineEpisodicLearningTests
