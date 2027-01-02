/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CommunicatingDiameter

/-!
# Tests for communicating Markov decision processes and finite diameter

* With two states, one action and a state that never leaves itself, no path leads from that state
  to the other one: the process is neither communicating by histories nor of finite diameter. This
  example assumes nothing: the process is given explicitly.
* With two states and one action that moves to the other state, every state reaches every state:
  the diameter is finite. This example assumes nothing: the process is given explicitly.
* The equivalence for any process. This example assumes a finite set of states with decidable
  equality, a nonempty finite set of actions and stochastic transitions.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.CommunicatingDiameter

/-- Two states and one action: the state true never leaves itself, and the state false moves to
either state with probability $1/2$. -/
noncomputable def trap : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if x then (if y then 1 else 0) else 1 / 2

/-- The transitions of the trap are probabilities. -/
theorem trap_stochastic : trap.Stochastic := by
  refine ⟨fun x _ y => ?_, fun x _ => ?_⟩
  · cases x <;> cases y <;> norm_num [trap]
  · cases x <;> norm_num [trap]

/-- From the state that never leaves itself, every path stays there. -/
theorem trap_stays (y : Bool) (h : Relation.TransGen trap.HasTransition true y) : y = true := by
  induction h with
  | single hxy =>
    obtain ⟨a, ha⟩ := hxy
    by_contra hy
    simp [trap, Bool.eq_false_iff.2 hy] at ha
  | tail _ hbc ih =>
    obtain ⟨a, ha⟩ := hbc
    subst ih
    by_contra hy
    simp [trap, Bool.eq_false_iff.2 hy] at ha

/-- The trap is not communicating by histories, and its diameter is infinite. -/
example : ¬ IsCommunicatingByHistories trap trap_stochastic ∧
    ¬ MDP.Communicating trap trap_stochastic := by
  have h : ¬ IsCommunicatingByHistories trap trap_stochastic := fun hc =>
    Bool.false_ne_true (trap_stays false
      ((isCommunicatingByHistories_iff_transGen trap trap_stochastic).1 hc true false))
  exact ⟨h, fun hc => h ((isCommunicatingByHistories_iff_communicating _ _).2 hc)⟩

/-- Two states and one action that moves to the other state with probability $1$. -/
noncomputable def swap : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if x = y then 0 else 1

/-- The transitions of the swap are probabilities. -/
theorem swap_stochastic : swap.Stochastic := by
  refine ⟨fun x _ y => ?_, fun x _ => ?_⟩
  · cases x <;> cases y <;> norm_num [swap]
  · cases x <;> norm_num [swap]

/-- The swap has finite diameter. -/
example : MDP.Communicating swap swap_stochastic := by
  refine (communicating_iff_transGen swap swap_stochastic).2 fun s s' hss' =>
    Relation.TransGen.single ⟨(), ?_⟩
  simp [swap, hss']

/-- A stochastic process with finitely many states and actions, at least one action, is
communicating by histories exactly when its diameter is finite. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A] (M : MDP S A ℝ)
    (hM : M.Stochastic) : IsCommunicatingByHistories M hM ↔ MDP.Communicating M hM :=
  isCommunicatingByHistories_iff_communicating M hM

end CSLibExtTest.Algorithms.Lean.MDP.CommunicatingDiameter
