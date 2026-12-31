/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.HumanInTheLoop
public import Mathlib.Data.PNat.Basic

/-!
# Advisory and handoff criteria for human-in-the-loop controllers

Four criteria on a human-in-the-loop controller, given by its two transducers and its failure label
`c : Controller X Y ACState VCState` and its human operator `human : HumanBehavior X Y`, for a
positive response time `T : ℕ+` counted in transitions, a cost on controllers and a class of
admissible controllers.

The conventions on time are those of `CSLibExt.ControlTheory.HumanInTheLoop`. A run is given by
an infinite word of environmental inputs. At step `n` the automatic controller is in the state
that it has reached after `n` transitions, `Controller.failureAt` is the failure label of that
state, and the advisory `Controller.autoAt` is the value emitted in the same step, on reading the
input of step `n`. The value `false` asks the human to take over. The states, the labels and the
advisory do not depend on the human operator or on the signal `active`, so neither occurs in the
definitions of monitoring, prescience and conditional correctness. The cost and the class of
admissible controllers take the human operator as an argument, a relation `HumanBehavior X Y`.

## Main definitions

* `Controller.autoAt`: the advisory signal of a controller.
* `IsMonitoring`: a signal that depends on the inputs up to and including the current one.
* `Controller.IsMinimallyIntervening`: an admissible controller of least cost among the
  admissible controllers.
* `Controller.IsPrescient`: each failure-prone step is preceded, by at least `T` steps, by a step
  at which the advisory is `false`.
* `Controller.IsConditionallyCorrect`: no failure-prone state at a step whose advisory is `true`,
  and none that the automatic controller can reach within `T - 1` transitions, zero included, from
  its state at a step whose advisory is `false` directly after a step whose advisory is `true`.
* `Controller.MeetsAdvisoryCriteria`: the four criteria together.

## Main results

* `Controller.isMonitoring_autoAt`: the advisory signal of every controller is monitoring, since
  a transducer writes it.
* `Controller.IsConditionallyCorrect.isPrescient`: a controller that is conditionally correct for
  `T`, and whose first advisory is `true` on every input word, is `T`-prescient.

## References

* W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop Control
  Systems*, TACAS 2014, §3.3 and Theorem 1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.ControlTheory.HumanInTheLoop

open Cslib.Automata

universe u v

variable {X Y : Type*} {ACState : Type u} {VCState : Type v}

/-- **Monitoring advisory signals.** An advisory signal assigns to every infinite word
$x_0 x_1 \cdots$ of environmental inputs a Boolean value $\mathit{auto}_k$ for each step
$k = 0, 1, \dots$. It is monitoring if $\mathit{auto}_k$ is determined by $x_0, \dots, x_k$, the
inputs up to and including the current one: for every $k$, two input words that agree at all
steps $i \le k$ give the same value $\mathit{auto}_k$. No later input is used. -/
def IsMonitoring (auto : (ℕ → InputValuation X) → ℕ → Bool) : Prop :=
  ∀ (inputs inputs' : ℕ → InputValuation X) (k : ℕ),
    (∀ i ≤ k, inputs i = inputs' i) → auto inputs k = auto inputs' k

namespace Controller

variable [Finite X] [Finite Y] [Finite ACState] [Finite VCState]

/-- **Advisory signal of a human-in-the-loop controller.** For a word of environmental inputs
and a step $n$, the value $\mathit{auto}_n$ that the advisory controller emits at step $n$, when
it reads the input of step $n$ in the state reached after $n$ transitions. The value false asks
the human to take over. -/
def autoAt (c : Controller X Y ACState VCState) (inputs : ℕ → InputValuation X) (n : ℕ) : Bool :=
  (c.stepAt inputs n).humanInput.auto

/-- **Minimally intervening controllers.** Let $C$ be a cost function on the human-in-the-loop
controllers with given input and output variables, with values in a linearly ordered set such as
the real numbers, and let a class of admissible controllers be given. A controller is minimally
intervening if it is admissible and its cost is at most the cost of every admissible controller.

The controllers that are compared have the given input and output variables, each with its own
human operator, and any finite state types in the two universes of the definition, one for the
automatic and one for the advisory controllers. In Lean, a controller is given by its two
transducers with the failure label, a `Controller`, and by its human operator, a relation
`HumanBehavior X Y`. -/
def IsMinimallyIntervening {R : Type*} [LinearOrder R]
    (Admissible : ∀ ⦃Q : Type u⦄ ⦃S : Type v⦄ [Finite Q] [Finite S],
      Controller X Y Q S → HumanBehavior X Y → Prop)
    (cost : ∀ ⦃Q : Type u⦄ ⦃S : Type v⦄ [Finite Q] [Finite S],
      Controller X Y Q S → HumanBehavior X Y → R)
    (c : Controller X Y ACState VCState) (human : HumanBehavior X Y) : Prop :=
  Admissible c human ∧ ∀ ⦃Q : Type u⦄ ⦃S : Type v⦄ [Finite Q] [Finite S]
    (c' : Controller X Y Q S) (human' : HumanBehavior X Y),
      Admissible c' human' → cost c human ≤ cost c' human'

/-- **Prescient controllers.** Let $T$ be a positive integer. A human-in-the-loop controller is
$T$-prescient if on every word of environmental inputs, whenever the automatic controller is in a
failure-prone state at step $k$, the advisory $\mathit{auto}_j$ is false at some step
$j \le k - T$. This is an inequality between integers, written `j + T ≤ k` in Lean. In
particular, the automatic controller of a $T$-prescient controller is in no failure-prone state at
a step $k < T$. -/
def IsPrescient (T : ℕ+) (c : Controller X Y ACState VCState) : Prop :=
  ∀ (inputs : ℕ → InputValuation X) (k : ℕ), c.failureAt inputs k = true →
    ∃ j : ℕ, j + T ≤ k ∧ c.autoAt inputs j = false

/-- **Conditionally correct controllers.** Let $T$ be a positive integer. For a human-in-the-loop
controller and a word of environmental inputs, let $q_k$ be the state of the automatic controller
at step $k$, after $k$ transitions, and $\mathit{auto}_k$ the advisory emitted at step $k$. The
controller is conditionally correct for $T$ if on every word of environmental inputs

* $q_k$ is not failure-prone at any step $k$ at which $\mathit{auto}_k$ is true, and
* whenever $\mathit{auto}_k$ is true and $\mathit{auto}_{k+1}$ is false, no state that the
  automatic controller can reach from $q_{k+1}$ within $T - 1$ transitions is failure-prone.

Thus the state in which the advisory changes is the state $q_{k+1}$ of the step at which its value
has become false. Reachability refers to the automatic controller alone, on arbitrary finite words
of its input letters, that is pairs of an environmental input and an advisory. Zero transitions
count, so $q_{k+1}$ itself is not failure-prone. A value $\mathit{auto}_0$ that is false is not a
change, and the second condition says nothing about it. -/
def IsConditionallyCorrect (T : ℕ+) (c : Controller X Y ACState VCState) : Prop :=
  (∀ (inputs : ℕ → InputValuation X) (k : ℕ),
    c.autoAt inputs k = true → c.failureAt inputs k = false) ∧
  ∀ (inputs : ℕ → InputValuation X) (k : ℕ),
    c.autoAt inputs k = true → c.autoAt inputs (k + 1) = false →
      ∀ w : List (AdvisedInput X), w.length ≤ (T : ℕ) - 1 →
        c.failure (c.automatic.runState (c.stateAt inputs (k + 1)).1 w) = false

/-- **Advisory and handoff criteria for human-in-the-loop controllers.** Fix a human-in-the-loop
controller: an automatic finite-state transducer whose states are labelled as failure-prone or
not, an advisory finite-state transducer that writes the signal $\mathit{auto}$, and a human
operator. Fix also a positive integer $T$, the human response time counted in transitions, a cost
function on controllers with values in a linearly ordered set, and a class of admissible
controllers. For a word of environmental inputs let $q_k$ be the state of the automatic controller
at step $k$, after $k$ transitions, and $\mathit{auto}_k$ the advisory emitted at step $k$. The
controller meets the advisory and handoff criteria if it is

1. **monitoring**: $\mathit{auto}_k$ is determined by the environmental inputs of the steps
   $0, \dots, k$;
2. **minimally intervening**: it is admissible, and no admissible controller has a smaller cost;
3. **$T$-prescient**: on every input word, if $q_k$ is failure-prone, then $\mathit{auto}_j$ is
   false for some $j \le k - T$;
4. **conditionally correct**: on every input word, $q_k$ is not failure-prone whenever
   $\mathit{auto}_k$ is true, and whenever $\mathit{auto}_k$ is true and $\mathit{auto}_{k+1}$ is
   false, no state that the automatic controller can reach from $q_{k+1}$ within $T - 1$
   transitions is failure-prone.

The admissible controllers have the same input and output variables, each with its own human
operator, and any finite state types in the two universes of the definition. The criteria 1, 3 and
4 do not involve the human operator.

Source: W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, *Synthesis for Human-in-the-Loop
Control Systems*, TACAS 2014, §3.3 and Theorem 1 (not read; unverified). -/
structure MeetsAdvisoryCriteria {R : Type*} [LinearOrder R] (T : ℕ+)
    (Admissible : ∀ ⦃Q : Type u⦄ ⦃S : Type v⦄ [Finite Q] [Finite S],
      Controller X Y Q S → HumanBehavior X Y → Prop)
    (cost : ∀ ⦃Q : Type u⦄ ⦃S : Type v⦄ [Finite Q] [Finite S],
      Controller X Y Q S → HumanBehavior X Y → R)
    (c : Controller X Y ACState VCState) (human : HumanBehavior X Y) : Prop where
  /-- The advisory at each step is determined by the inputs up to and including that step. -/
  monitoring : IsMonitoring c.autoAt
  /-- The controller, with its human operator, has least cost among the admissible controllers, and
  is one of them. -/
  minimallyIntervening : c.IsMinimallyIntervening Admissible cost human
  /-- The advisory is `false` at some step at least `T` steps before each failure-prone step. -/
  prescient : c.IsPrescient T
  /-- No failure-prone state at a step whose advisory is `true`, and none within `T - 1`
  transitions, zero included, from the state at a step whose advisory is `false` directly after a
  step whose advisory is `true`. -/
  conditionallyCorrect : c.IsConditionallyCorrect T

/-- The states of both machines before step `k` are determined by the inputs before step `k`. -/
private theorem stateAt_congr (c : Controller X Y ACState VCState)
    {inputs inputs' : ℕ → InputValuation X} {k : ℕ} (h : ∀ i < k, inputs i = inputs' i) :
    c.stateAt inputs k = c.stateAt inputs' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [stateAt, ih fun i hi => h i (hi.trans k.lt_succ_self), h k k.lt_succ_self]

/-- **The advisory signal of every human-in-the-loop controller is monitoring.** For every
controller made of an automatic and an advisory finite-state transducer, the advisory at step $k$
is determined by the environmental inputs of the steps $0, \dots, k$. -/
theorem isMonitoring_autoAt (c : Controller X Y ACState VCState) : IsMonitoring c.autoAt := by
  intro inputs inputs' k h
  simp only [autoAt, stepAt, c.stateAt_congr fun i hi => h i hi.le, h k le_rfl]

/-- The state of the automatic controller at step `j + n` is reached from its state at step `j` by
a word of `n` letters. -/
private theorem exists_runState_eq (c : Controller X Y ACState VCState)
    (inputs : ℕ → InputValuation X) (n j : ℕ) :
    ∃ w : List (AdvisedInput X), w.length = n ∧
      c.automatic.runState (c.stateAt inputs j).1 w = (c.stateAt inputs (j + n)).1 := by
  induction n generalizing j with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
      obtain ⟨w, hw, h⟩ := ih (j + 1)
      refine ⟨(c.stepAt inputs j).humanInput :: w, by simp [hw], ?_⟩
      rw [MealyMachine.runState_cons, ← Nat.succ_add_eq_add_succ]
      exact h

/-- **Conditional correctness and prescience.** Let $T$ be a positive integer. If a
human-in-the-loop controller is conditionally correct for $T$, and its advisory at step $0$ is true
on every word of environmental inputs, then it is $T$-prescient. -/
theorem IsConditionallyCorrect.isPrescient {T : ℕ+} {c : Controller X Y ACState VCState}
    (h : c.IsConditionallyCorrect T) (h0 : ∀ inputs, c.autoAt inputs 0 = true) :
    c.IsPrescient T := by
  intro inputs k hk
  have hchange : ∀ m, c.autoAt inputs m = false →
      ∃ i < m, c.autoAt inputs i = true ∧ c.autoAt inputs (i + 1) = false := by
    intro m
    induction m with
    | zero => intro hm; simp [h0] at hm
    | succ m ih =>
        intro hm
        cases hm' : c.autoAt inputs m with
        | true => exact ⟨m, m.lt_succ_self, hm', hm⟩
        | false =>
            obtain ⟨i, hi, h'⟩ := ih hm'
            exact ⟨i, hi.trans m.lt_succ_self, h'⟩
  have hauto : c.autoAt inputs k = false := by
    cases hc : c.autoAt inputs k with
    | false => rfl
    | true => exact absurd (h.1 inputs k hc) (by simp [hk])
  obtain ⟨i, hik, hi, hi'⟩ := hchange k hauto
  refine ⟨i + 1, ?_, hi'⟩
  by_contra hlt
  obtain ⟨w, hw, hrun⟩ := c.exists_runState_eq inputs (k - (i + 1)) (i + 1)
  have := h.2 inputs i hi hi' w (by omega)
  rw [hrun, Nat.add_sub_cancel' hik] at this
  exact absurd hk (by simp [failureAt, this])

end Controller

end Cslib.ControlTheory.HumanInTheLoop
