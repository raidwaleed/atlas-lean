/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RewardFreeSingleState

/-!
# Tests for the single-state hard family for reward-free exploration

* The transitions and the rewards, branch by branch: from $0$ to the absorbing states, the
  absorbing states in place, the reward $0$ at $0$ and $\nu_s$ at $s + 1$.
* With $n = 1$, the transitions that lead surely to the first absorbing state belong to the family
  with parameter $\eta$ if and only if $\eta \ge 1$.
* With two absorbing states, one action leading surely to the first and the reward $\nu = (1, 0)$,
  every deterministic Markov policy has the value $H - 1$ from the state $0$, and so has the
  optimal value, for $H \ge 1$.
* With $n = 0$ and $A = 0$ the optimal value from $0$ is $0$, for $H \ge 1$.

The examples assume finite sets of states and actions, $H \ge 1$ and rewards in $[0, 1]$ where they
use values.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardFreeSingleStateTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState

/-- The two branches of the transitions. -/
example {n A : ℕ} (q : Fin A → PMF (Fin (2 * n))) (a : Fin A) (s : Fin (2 * n)) :
    singleStateTrans q 0 a = (q a).map Fin.succ ∧
      singleStateTrans q s.succ a = PMF.pure s.succ := by
  simp [singleStateTrans]

/-- The two branches of the rewards. -/
example {n A : ℕ} (ν : Fin (2 * n) → ℝ) (a : Fin A) (s : Fin (2 * n)) :
    singleStateReward ν 0 a = 0 ∧ singleStateReward ν s.succ a = ν s := by
  simp [singleStateReward]

/-- The family condition for the transitions that lead surely to the first absorbing state. -/
example {η : ℝ} : IsHardFamily 1 η (fun _ : Fin 1 ↦ PMF.pure (0 : Fin (2 * 1))) ↔ 1 ≤ η := by
  constructor
  · intro h
    have h0 := h 0 0
    norm_num [PMF.pure_apply, abs_of_pos] at h0
    linarith
  · intro hη s a
    fin_cases s <;> simp [PMF.pure_apply] <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith

/-- One action leading surely to the first absorbing state, which pays $1$. -/
example {H : ℕ} (hH : 1 ≤ H) (hν : ∀ s, (![1, 0] : Fin (2 * 1) → ℝ) s ∈ Set.Icc (0 : ℝ) 1)
    (π : Fin H → Fin (2 * 1 + 1) → Fin 1) :
    (singleStateMDP (n := 1) (A := 1) H (fun _ ↦ PMF.pure 0) ![1, 0] hν).value π 0 0 = H - 1 ∧
      (singleStateMDP (n := 1) (A := 1) H (fun _ ↦ PMF.pure 0) ![1, 0] hν).optimalValue 0 0 =
        H - 1 := by
  obtain ⟨h1, h2⟩ := singleStateMDP_values (n := 1) hH (fun _ ↦ PMF.pure 0) hν
  refine ⟨?_, ?_⟩
  · rw [h1 π]
    simp [Fin.sum_univ_two, PMF.pure_apply]
  · rw [h2]
    simp [Fin.sum_univ_two, PMF.pure_apply]

/-- No absorbing state and no action. -/
example {H : ℕ} (hH : 1 ≤ H) (q : Fin 0 → PMF (Fin (2 * 0))) (ν : Fin (2 * 0) → ℝ)
    (hν : ∀ s, ν s ∈ Set.Icc (0 : ℝ) 1) :
    (singleStateMDP H q ν hν).optimalValue 0 0 = 0 := by
  rw [(singleStateMDP_values hH q hν).2]
  simp

end CSLibExtTest.Algorithms.Lean.MDP.RewardFreeSingleStateTests
