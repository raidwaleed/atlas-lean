/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.TabularTemporalDifference
import Mathlib.Tactic

/-!
# Tests for tabular TD(0)

* With two states, the table $(1, 2)$, $\alpha = 1/2$, $\gamma = 1$ and the transition from the
  first state with reward $1$ to the second, one step of TD(0) gives the table $(2, 2)$. This
  example assumes nothing.
* One step at a nonterminal state keeps a terminal entry $0$. This example assumes a set of states
  with decidable equality and a terminal state different from the updated one.
* One step of TD(0) is the sweep of batch TD(0) over one transition. This example assumes a finite
  set of states with decidable equality.
* With $\gamma = 0$, $\alpha = 1/2$, the reward $1$ on every transition and the initial entry $0$,
  the entry of a state visited at the times $0$ and $1$ is $3/4$ at time $2$. This example assumes
  nothing.
-/

namespace CSLibExtTest.TabularTemporalDifference

open Cslib.Algorithms.Lean.MarkovDecision.TabularTemporalDifference

/-- With two states, the table $(1, 2)$, $\alpha = 1/2$, $\gamma = 1$ and the transition from the
first state with reward $1$ to the second, one step of TD(0) gives the table $(2, 2)$. -/
example : tdUpdate (1 / 2) 1 ![(1 : ℝ), 2] 0 1 1 = ![2, 2] := by
  funext x
  fin_cases x
  · simp [tdUpdate_apply_self]
    norm_num
  · rw [tdUpdate_apply_of_ne _ _ _ (by decide)]
    rfl

/-- One step at a nonterminal state keeps a terminal entry $0$. -/
example {S : Type} [DecidableEq S] (α γ : ℝ) (V : S → ℝ) (z s s' : S) (hz : V z = 0)
    (hs : s ≠ z) (r : ℝ) : tdUpdate α γ V s r s' z = 0 := by
  rw [tdUpdate_apply_of_ne α γ V (Ne.symm hs), hz]

/-- One step of TD(0) is the sweep of batch TD(0) over one transition. -/
example {S : Type} [Fintype S] [DecidableEq S] (α γ : ℝ) (V : S → ℝ) (s s' : S) (r : ℝ) :
    tdUpdate α γ V s r s' = Cslib.Algorithms.Lean.MarkovDecision.BatchTemporalDifference.tdStep
      (fun _ : Unit => s) (fun _ => r) (fun _ => s') γ α V := rfl

/-- With $\gamma = 0$, $\alpha = 1/2$, the reward $1$ on every transition and the initial entry
$0$, the entry of a state visited at the times $0$ and $1$ is $3/4$ at time $2$. -/
example : tdRun (1 / 2) 0 (fun _ : Unit => (0 : ℝ)) (fun _ => ((), 1, ())) 2 () = 3 / 4 := by
  rw [(tdRun_apply_eq_iterate (1 / 2) _ _ () 1 fun _ _ => rfl).2 2]
  simp [Nat.count_succ]
  norm_num

end CSLibExtTest.TabularTemporalDifference
