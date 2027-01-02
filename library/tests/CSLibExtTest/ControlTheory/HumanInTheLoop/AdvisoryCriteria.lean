/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.HumanInTheLoop.AdvisoryCriteria

/-!
# Tests for the advisory and handoff criteria

`latch`, `always` and `once` have the same automatic controller. It waits in state `0` as long as
the advisory is `true`. The first advisory `false` moves it to state `1`, and the next
transition to state `2`, which is failure-prone and is never left.

The admissible controllers are those whose transducers are conditionally correct for `T = 2`, with
any human operator. The cost of a controller is `1` if it requests a takeover on the run without
any alarm, plus `1` if its operator admits no pair of an input and an output word. The operator
`willing` admits every pair, and the operator `absent` admits none.

* `latch` asks for a takeover from the step after the first alarm on. With the operator `willing`
  it meets the criteria for `T = 2`. With the operator `absent` it is admissible but not minimally
  intervening. It is neither conditionally correct for `T = 3` nor `3`-prescient.
* `always` asks for a takeover at every step. For `T = 2` it is prescient and conditionally
  correct. With the operator `willing` it is admissible but not minimally intervening.
* `once` asks for a takeover at step `0` alone. It is `2`-prescient, but it is not conditionally
  correct for `T = 2`: at step `2` its advisory is `true` in the failure-prone state.
* The signal that returns the alarm of the next step is not monitoring.
* `silent` never emits the advisory `true`, and its only automatic state is failure-prone. It is
  conditionally correct for every `T` and `T`-prescient for none, so the hypothesis on the first
  advisory in `Controller.IsConditionallyCorrect.isPrescient` cannot be dropped.
* `late` emits the first advisory `false` at step `1`, in a failure-prone state. No failure-prone
  state occurs at a step whose advisory is `true`, but it is not conditionally correct for
  `T = 1`: zero transitions count.
-/

namespace Cslib.ControlTheory.HumanInTheLoop.AdvisoryCriteria.Tests

open Cslib.Automata

/-- An input with one variable, the alarm. -/
private def input (b : Bool) : InputValuation Unit := ⟨fun _ => b⟩

/-- The automatic controller of the first examples, combined with an advisory controller. -/
private def withAdvisory {S : Type} [Finite S] (vc : MealyMachine S (InputValuation Unit) Bool) :
    Controller Unit Unit (Fin 3) S where
  automatic := {
    start := 0
    step := fun q i => (if q = 0 then (if i.auto then 0 else 1) else 2, ⟨fun _ => false⟩) }
  advisory := vc
  failure := fun q => decide (q = 2)

/-- The advisory controller stores whether an alarm has occurred and emits the negation. -/
private def latch : Controller Unit Unit (Fin 3) Bool :=
  withAdvisory { start := false, step := fun s i => (s || i.value (), !s) }

/-- The advisory is always `false`. -/
private def always : Controller Unit Unit (Fin 3) Unit :=
  withAdvisory { start := (), step := fun _ _ => ((), false) }

/-- The advisory is `false` at step `0` and `true` afterwards. -/
private def once : Controller Unit Unit (Fin 3) Bool :=
  withAdvisory { start := false, step := fun s _ => (true, s) }

/-- An operator that may answer every input word with every output word. -/
private def willing : HumanBehavior Unit Unit := fun _ _ => True

/-- An operator that has no answer to any input word. -/
private def absent : HumanBehavior Unit Unit := fun _ _ => False

/-- The admissible controllers of the examples: those whose transducers are conditionally correct
for `2`, with any operator. -/
private def Admissible ⦃Q S : Type⦄ [Finite Q] [Finite S] (c : Controller Unit Unit Q S)
    (_human : HumanBehavior Unit Unit) : Prop :=
  c.IsConditionallyCorrect 2

open Classical in
/-- The cost of a controller: `1` if a takeover is requested on the run without any alarm, plus `1`
if the operator relates no input word to an output word. -/
private noncomputable def cost ⦃Q S : Type⦄ [Finite Q] [Finite S]
    (c : Controller Unit Unit Q S) (human : HumanBehavior Unit Unit) : ℕ :=
  (if ∃ k, c.autoAt (fun _ => input false) k = false then 1 else 0) +
    if ∃ inputs outputs, human inputs outputs then 0 else 1

/-- While the advisory state of `latch` is `false`, the automatic state is `0`. -/
private theorem latch_state (inputs : ℕ → InputValuation Unit) (k : ℕ)
    (h : (latch.stateAt inputs k).2 = false) : (latch.stateAt inputs k).1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h' : ((latch.stateAt inputs k).2 || (inputs k).value ()) = false := h
      have h2 : (latch.stateAt inputs k).2 = false := (Bool.or_eq_false_iff.mp h').1
      change (if (latch.stateAt inputs k).1 = 0 then
        (if (!(latch.stateAt inputs k).2) then 0 else 1) else 2 : Fin 3) = 0
      simp [ih h2, h2]

/-- The advisory of `latch` is the negation of the state of its advisory controller. -/
private theorem latch_auto (inputs : ℕ → InputValuation Unit) (k : ℕ) :
    latch.autoAt inputs k = !(latch.stateAt inputs k).2 :=
  rfl

/-- `latch` is conditionally correct for `T = 2`. -/
private theorem latch_isConditionallyCorrect : latch.IsConditionallyCorrect 2 := by
  refine ⟨fun inputs k h => ?_, fun inputs k h _ w hw => ?_⟩
  · rw [latch_auto, Bool.not_eq_true'] at h
    change decide ((latch.stateAt inputs k).1 = 2) = false
    simp [latch_state inputs k h]
  · rw [latch_auto, Bool.not_eq_true'] at h
    have h1 : (latch.stateAt inputs (k + 1)).1 = 0 := by
      change (if (latch.stateAt inputs k).1 = 0 then
        (if (!(latch.stateAt inputs k).2) then 0 else 1) else 2 : Fin 3) = 0
      simp [latch_state inputs k h, h]
    rw [h1]
    match w, hw with
    | [], _ => rfl
    | [⟨_, true⟩], _ => rfl
    | [⟨_, false⟩], _ => rfl
    | _ :: _ :: w, hw => simp at hw

/-- The cost of `latch` with a willing operator. -/
private theorem cost_latch_willing : cost latch willing = 0 := by
  have h : ∀ k, (latch.stateAt (fun _ => input false) k).2 = false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change ((latch.stateAt (fun _ => input false) k).2 || false) = false
        rw [ih, Bool.or_false]
  have hw : ∃ inputs outputs, willing inputs outputs :=
    ⟨fun _ => ⟨input false, true⟩, fun _ => ⟨fun _ => false⟩, trivial⟩
  simp [cost, latch_auto, h, hw]

-- `latch` with a willing operator meets the four criteria for `T = 2`. Prescience follows from
-- conditional correctness, as the first advisory is always `true`.
example : latch.MeetsAdvisoryCriteria 2 Admissible cost willing where
  monitoring := latch.isMonitoring_autoAt
  minimallyIntervening := ⟨latch_isConditionallyCorrect, fun _ _ _ _ _ _ _ => by
    rw [cost_latch_willing]; exact Nat.zero_le _⟩
  prescient := latch_isConditionallyCorrect.isPrescient fun _ => rfl
  conditionallyCorrect := latch_isConditionallyCorrect

-- The same transducers with an absent operator are admissible, but cost more.
example : Admissible latch absent ∧ ¬ latch.IsMinimallyIntervening Admissible cost absent := by
  refine ⟨latch_isConditionallyCorrect, fun h => ?_⟩
  have h1 : 1 ≤ cost latch absent := by simp [cost, absent]
  have := h.2 latch willing latch_isConditionallyCorrect
  rw [cost_latch_willing] at this
  omega

-- On the input with an alarm at every step, the first four advisories of `latch` are `true`,
-- `false`, `false`, `false`, and the first failure-prone step is `3`.
example : (List.range 4).map (latch.autoAt fun _ => input true) = [true, false, false, false] ∧
    (List.range 4).map (latch.failureAt fun _ => input true) = [false, false, false, true] :=
  ⟨rfl, rfl⟩

-- `latch` is not conditionally correct for `3`: two transitions lead from state `0` to state `2`.
example : ¬ latch.IsConditionallyCorrect 3 := fun h =>
  Bool.noConfusion (h.2 (fun _ => input true) 0 rfl rfl
    [⟨input true, false⟩, ⟨input true, false⟩] le_rfl)

-- `latch` is not `3`-prescient: with a failure at step `3`, only step `0` is early enough.
example : ¬ latch.IsPrescient 3 := fun h => by
  obtain ⟨j, hj, h⟩ := h (fun _ => input true) 3 rfl
  have hj : j + 3 ≤ 3 := hj
  obtain rfl : j = 0 := by omega
  exact Bool.noConfusion h

/-- If the advisory at step `0` is always `false`, then `withAdvisory vc` is `2`-prescient, since
its automatic state is not `2` at the steps `0` and `1`. -/
private theorem isPrescient_of_false {S : Type} [Finite S]
    (vc : MealyMachine S (InputValuation Unit) Bool)
    (h : ∀ inputs, (withAdvisory vc).autoAt inputs 0 = false) :
    (withAdvisory vc).IsPrescient 2 := by
  intro inputs k hk
  refine ⟨0, ?_, h inputs⟩
  change 0 + 2 ≤ k
  match k, hk with
  | 0, hk => exact Bool.noConfusion hk
  | 1, hk =>
      change decide ((if (withAdvisory vc).autoAt inputs 0 then 0 else 1 : Fin 3) = 2) = true
        at hk
      rw [h] at hk
      exact Bool.noConfusion hk
  | k + 2, _ => omega

/-- `always` is conditionally correct for every `T`, since its advisory is never `true`. -/
private theorem always_isConditionallyCorrect (T : ℕ+) : always.IsConditionallyCorrect T :=
  ⟨fun _ _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩

example : always.IsPrescient 2 := isPrescient_of_false _ fun _ => rfl

-- With a willing operator, `always` is admissible and costs more than `latch`, which is admissible
-- too.
example : Admissible always willing ∧
    ¬ always.IsMinimallyIntervening Admissible cost willing := by
  refine ⟨always_isConditionallyCorrect 2, fun h => ?_⟩
  have h1 : 1 ≤ cost always willing :=
    (ite_eq_left (⟨0, rfl⟩ : ∃ k, always.autoAt (fun _ => input false) k = false)).ge.trans
      (Nat.le_add_right _ _)
  have := h.2 latch willing latch_isConditionallyCorrect
  rw [cost_latch_willing] at this
  omega

example : once.IsPrescient 2 := isPrescient_of_false _ fun _ => rfl

-- At step `2` the advisory of `once` is `true` and the automatic state is failure-prone.
example : ¬ once.IsConditionallyCorrect 2 := fun h =>
  Bool.noConfusion (h.1 (fun _ => input false) 2 rfl)

-- The signal that shows the alarm of the next step predicts an input.
example : ¬ IsMonitoring fun (inputs : ℕ → InputValuation Unit) k => (inputs (k + 1)).value () := by
  intro h
  have := h (fun _ => input false) (fun i => input (decide (i = 1))) 0 fun i hi => by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rfl
  exact Bool.noConfusion this

/-- One automatic state, which is failure-prone, and the advisory is always `false`. -/
private def silent : Controller Unit Unit Unit Unit where
  automatic := { start := (), step := fun _ _ => ((), ⟨fun _ => false⟩) }
  advisory := { start := (), step := fun _ _ => ((), false) }
  failure := fun _ => true

example (T : ℕ+) : silent.IsConditionallyCorrect T ∧ ¬ silent.IsPrescient T := by
  refine ⟨⟨fun _ _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩, fun h => ?_⟩
  obtain ⟨j, hj, -⟩ := h (fun _ => input false) 0 rfl
  have := T.pos
  omega

/-- Both machines move to their second state, `true`, at step `0` and stay there. The advisory is
`false`, and the automatic state failure-prone, exactly in that state. -/
private def late : Controller Unit Unit Bool Bool where
  automatic := { start := false, step := fun _ _ => (true, ⟨fun _ => false⟩) }
  advisory := { start := false, step := fun s _ => (true, !s) }
  failure := fun q => q

example : (∀ inputs k, late.autoAt inputs k = true → late.failureAt inputs k = false) ∧
    ¬ late.IsConditionallyCorrect 1 := by
  refine ⟨fun inputs k h => ?_, fun h =>
    Bool.noConfusion (h.2 (fun _ => input false) 0 rfl rfl [] le_rfl)⟩
  match k, h with
  | 0, _ => rfl
  | _ + 1, h => exact Bool.noConfusion h

end Cslib.ControlTheory.HumanInTheLoop.AdvisoryCriteria.Tests
