/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PACCorrectness
import Mathlib.Tactic

/-!
# Probably approximately correct estimates of the optimal action values: tests

* The process with one state, one action, reward $1$ and $\gamma = 1/2$ has optimal action value
  $2$ when its only pair is available.
* For a class of one process with finitely many states and at least one action, stochastic
  transitions, real rewards and $0 \le \gamma < 1$, every pair available and any probability
  measure, the estimate equal to $Q^*$ on every outcome is $(0, 0)$-correct.
* On the process with one state, one action and reward $1$, with $\gamma = 1/2$ and the point mass
  as experiment, the estimate $0$ is $(0, 1)$-correct, as every estimate is.

The second example assumes finitely many states and actions, at least one action, a stochastic
process, $0 \le \gamma < 1$ and a probability measure; every other hypothesis is proved.
-/

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision CSLibExt.Algorithms.Lean.MDP.PACCorrectness

-- The process with one state, one action and reward one.
private def unitMDP : MDP Unit Unit ℝ := ⟨fun _ _ => 1, fun _ _ _ => 1⟩

private theorem unitMDP_stochastic : unitMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, by simp [unitMDP]⟩

example : availableOptimalQ unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num)
    Set.univ ((), ()) = 2 := by
  rw [(availableOptimalQ_univ unitMDP_stochastic _ _ _).2]
  have hfix : bellman unitMDP (1 / 2) (fun _ => 2) = fun _ => 2 := by
    funext s
    simp [bellman, qValue, unitMDP]
    norm_num
  rw [← eq_optimalValue_of_bellman_eq unitMDP_stochastic (by norm_num) (by norm_num) hfix]
  simp [qValue, unitMDP]
  norm_num

example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {Ω : Type*} [MeasurableSpace Ω]
    (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsPACCorrect (fun _ : Unit => M) (fun _ => hM) γ hγ0 hγ1 Finset.univ (fun _ => P)
      (fun _ z => optimalQ M γ hM hγ0 hγ1 z) 0 0 := by
  intro i
  have hset : {ω : Ω | ∀ z ∈ (Finset.univ : Finset (S × A)), |optimalQ M γ hM hγ0 hγ1 z -
      availableOptimalQ M γ hM hγ0 hγ1 ((Finset.univ : Finset (S × A)) : Set (S × A)) z| ≤ 0} =
      Set.univ := by
    ext ω
    simp [(availableOptimalQ_univ hM hγ0 hγ1 _).1]
  simp only [hset, probReal_univ, sub_zero, le_refl]

example : IsPACCorrect (fun _ : Unit => unitMDP) (fun _ => unitMDP_stochastic) (1 / 2)
    (by norm_num) (by norm_num) Finset.univ (fun _ => Measure.dirac ()) (fun _ _ => 0) 0 1 :=
  isPACCorrect_of_one_le _ _ _ _ _ _ _ _ le_rfl
