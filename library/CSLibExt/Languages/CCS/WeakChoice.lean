/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by Zeina Migeed (@migeed-z); ported with permission.
-/

/-
# Weak equivalence for finite CCS choice processes
-/
module

public import CSLibExt.Foundations.Semantics.LTS.ObservationCongruence
public import CSLibExt.Languages.CCS.Choice

/-!
# Weak equivalence and observation congruence for finite CCS

This file instantiates weak-transition theory for the finite CCS fragment with
a distinguished silent action.  Ordinary weak bisimilarity validates the
silent-prefix law, but is not preserved by nondeterministic choice.  We
therefore define the standard rooted variant, here called observational
congruence, and prove that prefix and binary choice preserve it.

The definitions and laws follow Robin Milner, *Communication and Concurrency*,
Prentice Hall, 1989, Chapter 5 (ISBN 978-0-13-115007-2), especially the
distinction between observational equivalence and observational congruence.
-/

@[expose] public section

namespace CSLibExt.CCS

namespace FiniteProcess

open Cslib Cslib.LTS

variable {Action : Type*} [HasTau Action]

/-- If every step of `source` is also a step of `source'`, then every rooted weak transition of
`source` is also one of `source'`, with the same label and target. -/
private theorem rootedWeakStep_of_step_imp {source source' target : FiniteProcess Action}
    {label : Action} (himp : ∀ {action next}, Step source action next → Step source' action next)
    (hstep : RootedWeakStep (lts := lts (Action := Action)) source label target) :
    RootedWeakStep (lts := lts (Action := Action)) source' label target := by
  obtain ⟨before, after, hprefix, hmiddle, hsuffix⟩ := hstep
  rcases Relation.ReflTransGen.cases_head hprefix with rfl | ⟨middle, head, tail⟩
  · exact ⟨source', after, .refl, himp hmiddle, hsuffix⟩
  · exact ⟨before, after, τSTr.cons (himp head) tail, hmiddle, hsuffix⟩

/-- A rooted weak transition of the left summand lifts through choice. -/
theorem rootedWeakStep_choiceLeft {left target right : FiniteProcess Action}
    {label : Action}
    (hstep : RootedWeakStep (lts := (lts (Action := Action))) left label target) :
    RootedWeakStep (lts := lts (Action := Action))
      (.choice left right) label target :=
  rootedWeakStep_of_step_imp .choiceLeft hstep

/-- A rooted weak transition of the right summand lifts through choice. -/
theorem rootedWeakStep_choiceRight {right target left : FiniteProcess Action}
    {label : Action}
    (hstep : RootedWeakStep (lts := (lts (Action := Action))) right label target) :
    RootedWeakStep (lts := lts (Action := Action))
      (.choice left right) label target :=
  rootedWeakStep_of_step_imp .choiceRight hstep

/-- Compatibility specialization of generic observational congruence to the
finite CCS transition system. -/
abbrev ObservationCongruent (left right : FiniteProcess Action) : Prop :=
  RootedWeaklyBisimilar (lts := (lts (Action := Action))) left right

/-- Prefix preserves weak bisimilarity as observational congruence. -/
theorem prefix_observationCongruent (action : Action) {left right : FiniteProcess Action}
    (hcontinuation :
      HomWeakBisimilarity (lts (Action := Action)) left right) :
    ObservationCongruent (.prefix action left) (.prefix action right) := by
  constructor <;> intro label next hstep <;> obtain ⟨rfl, rfl⟩ := prefix_step_iff.1 hstep
  · exact ⟨right, rootedWeakStep_of_tr (.prefix _ _), hcontinuation⟩
  · exact ⟨left, rootedWeakStep_of_tr (.prefix _ _), hcontinuation⟩

/-- Binary choice preserves observational congruence. -/
theorem choice_observationCongruent {left₁ left₂ right₁ right₂ : FiniteProcess Action}
    (hleft : ObservationCongruent left₁ left₂)
    (hright : ObservationCongruent right₁ right₂) :
    ObservationCongruent (.choice left₁ right₁) (.choice left₂ right₂) := by
  constructor <;> intro label next hstep <;> rcases choice_step_iff.1 hstep with hstep | hstep
  · exact (hleft.1 hstep).imp fun _ h => h.imp_left rootedWeakStep_choiceLeft
  · exact (hright.1 hstep).imp fun _ h => h.imp_left rootedWeakStep_choiceRight
  · exact (hleft.2 hstep).imp fun _ h => h.imp_left rootedWeakStep_choiceLeft
  · exact (hright.2 hstep).imp fun _ h => h.imp_left rootedWeakStep_choiceRight

/-- Prefix preserves observational congruence componentwise. -/
theorem prefix_observationCongruent_congr (action : Action) {left right : FiniteProcess Action}
    (hcontinuation : ObservationCongruent left right) :
    ObservationCongruent (.prefix action left) (.prefix action right) :=
  prefix_observationCongruent action hcontinuation.to_homWeakBisimilarity

/-- Ordinary weak bisimilarity validates elimination of one silent prefix. -/
theorem tau_prefix_weaklyBisimilar (process : FiniteProcess Action) :
    HomWeakBisimilarity (lts (Action := Action))
      (.prefix HasTau.τ process) process := by
  refine ⟨fun left right => left = .prefix HasTau.τ process ∧ right = process ∨ left = right,
    Or.inl ⟨rfl, rfl⟩, _root_.Cslib.LTS.IsSWBisimulation.isWeakBisimulation ?_⟩
  rintro left right (⟨rfl, rfl⟩ | rfl) label <;> refine ⟨fun next hstep => ?_, fun next hstep => ?_⟩
  · obtain ⟨rfl, rfl⟩ := prefix_step_iff.1 hstep
    exact ⟨next, STr.refl, Or.inr rfl⟩
  · exact ⟨next, _root_.Cslib.LTS.STr.tr (τSTr.of_tr (.prefix HasTau.τ right)) hstep τSTr.refl,
      Or.inr rfl⟩
  · exact ⟨next, STr.single hstep, Or.inr rfl⟩
  · exact ⟨next, STr.single hstep, Or.inr rfl⟩

/-- Commutativity of choice, restated at the observational-congruence level. -/
theorem choice_comm_observationCongruent (left right : FiniteProcess Action) :
    ObservationCongruent (.choice left right) (.choice right left) :=
  observationCongruent_of_bisimilar (choice_comm left right)

/-- Associativity of choice, restated at the observational-congruence level. -/
theorem choice_assoc_observationCongruent (first second third : FiniteProcess Action) :
    ObservationCongruent
      (.choice (.choice first second) third)
      (.choice first (.choice second third)) :=
  observationCongruent_of_bisimilar (choice_assoc first second third)

/-- Idempotence of choice, restated at the observational-congruence level. -/
theorem choice_idem_observationCongruent (process : FiniteProcess Action) :
    ObservationCongruent (.choice process process) process :=
  observationCongruent_of_bisimilar (choice_idem process)

/-- Nil is a left identity for choice under observational congruence. -/
theorem choice_nil_left_observationCongruent (process : FiniteProcess Action) :
    ObservationCongruent (.choice .nil process) process :=
  observationCongruent_of_bisimilar (choice_nil_left process)

/-- Nil is a right identity for choice under observational congruence. -/
theorem choice_nil_right_observationCongruent (process : FiniteProcess Action) :
    ObservationCongruent (.choice process .nil) process :=
  observationCongruent_of_bisimilar (choice_nil_right process)

end FiniteProcess

end CSLibExt.CCS
