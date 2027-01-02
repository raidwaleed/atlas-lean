/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RestedMarkovBandit

/-!
# Tests for rested Markov bandits

* Two arms with two states each, both moving to their other state when played: playing the
  first arm in the joint state $(0, 0)$ moves to $(1, 0)$ with probability $1$, and to $(1, 1)$ with
  probability $0$; the reward is that of the first arm in state $0$.
* The bandit is stochastic, and a Gittins index policy for the discount $1/2$ exists from
  $(0, 0)$.

No example assumes a hypothesis.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RestedMarkovBandit

namespace CSLibExtTest.Algorithms.Lean.MDP.RestedMarkovBandit

-- The arm on two states that moves to the other state when played, with reward `i` in state `i`.
private noncomputable def flip : MarkovArm (Fin 2) where
  P := fun s s' => if s' = s then 0 else 1
  P_mem := Matrix.mem_rowStochastic_iff_sum.2 ⟨fun _ _ => by split_ifs <;> norm_num,
    fun s => by fin_cases s <;> simp [Fin.sum_univ_two]⟩
  r := fun s => (s : ℝ)

-- Two copies of that arm.
private noncomputable def arms : (i : Fin 2) → MarkovArm (Fin 2) := fun _ => flip

/-- Playing the first arm in the joint state $(0, 0)$ moves to $(1, 0)$ with probability $1$. -/
example : (mdp arms).prob (fun _ => 0) 0 ![1, 0] = 1 := by
  simp [mdp, arms, flip, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide]

/-- Playing the first arm in the joint state $(0, 0)$ never moves the second arm. -/
example : (mdp arms).prob (fun _ => 0) 0 ![1, 1] = 0 := by
  simp [mdp, arms, flip, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide]

/-- The reward of playing the first arm in the joint state $(0, 0)$ is $0$. -/
example : (mdp arms).reward (fun _ => 0) 0 = 0 := by
  simp [mdp, arms, flip]

/-- The bandit of the two arms is stochastic. -/
example : (mdp arms).Stochastic := mdp_stochastic arms

/-- A Gittins index policy for the discount $1/2$ exists from the joint state $(0, 0)$. -/
example : ∃ π : Policy (fun _ : Fin 2 => Fin 2), IsGittinsIndexPolicy arms (1 / 2) π (fun _ => 0) :=
  exists_isGittinsIndexPolicy arms _ _

end CSLibExtTest.Algorithms.Lean.MDP.RestedMarkovBandit
