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
# Strong laws for CCS static operators
-/
module

public import CSLibExt.Languages.CCS.StaticOperators

/-!
# Strong laws for CCS static operators

This file develops the standard strong-equivalence equations for finite CCS
restriction and relabelling.  Both operators preserve termination and
nondeterministic choice.  Restriction either preserves or suppresses a
prefixed transition according to its channel set, while relabelling transforms
the prefix label.  Empty restriction and empty relabelling are identities, and
restrictions with extensionally equal blocked-name sets are equivalent.

The equations follow Robin Milner, *Communication and Concurrency*, Prentice
Hall, 1989, Chapters 2--3 (ISBN 978-0-13-115007-2).
-/

@[expose] public section

namespace Cslib.CCS.StaticProcess

open Cslib.LTS

variable {Name : Type*} [DecidableEq Name]

/-- Close an explicitly supplied family of equations under equality. -/
def EquationClosure (equation : StaticProcess Name → StaticProcess Name → Prop) :
    StaticProcess Name → StaticProcess Name → Prop :=
  fun left right => left = right ∨ equation left right

/-- Prove a family of equations by matching one transition in either
direction and returning another equation instance for the derivatives. -/
theorem equationClosure_isBisimulation
    {equation : StaticProcess Name → StaticProcess Name → Prop}
    (hforward : ∀ ⦃left right action next⦄, equation left right →
      Step left action next →
      ∃ next', Step right action next' ∧ EquationClosure equation next next')
    (hbackward : ∀ ⦃left right action next⦄, equation left right →
      Step right action next →
      ∃ next', Step left action next' ∧ EquationClosure equation next' next) :
    lts.IsHomBisimulation (EquationClosure equation) := by
  intro left right hrel action
  constructor
  · intro next hstep
    rcases hrel with rfl | hrel
    · exact ⟨next, hstep, Or.inl rfl⟩
    · exact hforward hrel hstep
  · intro next hstep
    rcases hrel with rfl | hrel
    · exact ⟨next, hstep, Or.inl rfl⟩
    · exact hbackward hrel hstep

/-- Two processes with exactly the same outgoing transitions, i.e. every step of
`first` is a step of `second` and conversely, are strongly bisimilar. -/
private theorem homBisimilarity_of_steps {first second : StaticProcess Name}
    (h : ∀ action next, Step first action next ↔ Step second action next) :
    lts.HomBisimilarity first second :=
  Cslib.LTS.HomBisimilarity.of_image_eq (funext fun action => Set.ext (h action))

/-- **Bisimilarity of two unary contexts.** Let $F$ and $G$ be maps on static CCS processes and
$\Phi$ a relation between a process, a label and a process. Suppose that, for all processes $P$ and
$N$ and every label $\alpha$, $F(P) \xrightarrow{\alpha} N$ holds exactly when $N = F(P')$ for some
$P'$ with $\Phi(P, \alpha, P')$, and $G(P) \xrightarrow{\alpha} N$ holds exactly when $N = G(P')$
for some $P'$ with $\Phi(P, \alpha, P')$. Channel names are assumed to have decidable equality.
Then $F(P)$ and $G(P)$ are strongly bisimilar for every process $P$. -/
private theorem homBisimilarity_of_lifts {F G : StaticProcess Name → StaticProcess Name}
    {Φ : StaticProcess Name → Label Name → StaticProcess Name → Prop}
    (hF : ∀ process action next, Step (F process) action next ↔
      ∃ process', Φ process action process' ∧ next = F process')
    (hG : ∀ process action next, Step (G process) action next ↔
      ∃ process', Φ process action process' ∧ next = G process')
    (process : StaticProcess Name) : lts.HomBisimilarity (F process) (G process) := by
  refine ⟨fun left right => ∃ current, left = F current ∧ right = G current,
    ⟨process, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨current, rfl, rfl⟩ action
  constructor <;> intro next hstep
  · obtain ⟨next', hnext, rfl⟩ := (hF _ _ _).mp hstep
    exact ⟨_, (hG _ _ _).mpr ⟨next', hnext, rfl⟩, next', rfl, rfl⟩
  · obtain ⟨next', hnext, rfl⟩ := (hG _ _ _).mp hstep
    exact ⟨_, (hF _ _ _).mpr ⟨next', hnext, rfl⟩, next', rfl, rfl⟩

/-- Restriction preserves terminated processes. -/
theorem restriction_nil (blocked : List Name) :
    lts.HomBisimilarity (.restriction blocked .nil) .nil :=
  homBisimilarity_of_steps fun _ _ => by simp [restriction_step_iff, nil_no_step]

/-- An allowed prefix passes through restriction. -/
theorem restriction_prefix_of_allowed (blocked : List Name) (action : Label Name)
    (continuation : StaticProcess Name) (allowed : Allowed blocked action) :
    lts.HomBisimilarity (.restriction blocked (.prefix action continuation))
      (.prefix action (.restriction blocked continuation)) :=
  homBisimilarity_of_steps fun _ _ => by
    simp +contextual [restriction_step_iff, prefix_step_iff, and_assoc, allowed]

/-- A blocked prefix has no transition and is strongly equivalent to
termination. -/
theorem restriction_prefix_of_blocked (blocked : List Name) (action : Label Name)
    (continuation : StaticProcess Name) (blockedAction : ¬Allowed blocked action) :
    lts.HomBisimilarity (.restriction blocked (.prefix action continuation)) .nil :=
  homBisimilarity_of_steps fun _ _ => by
    simp +contextual [restriction_step_iff, prefix_step_iff, nil_no_step, blockedAction]

/-- Restriction distributes over finite nondeterministic choice. -/
theorem restriction_choice (blocked : List Name) (left right : StaticProcess Name) :
    lts.HomBisimilarity (.restriction blocked (.choice left right))
      (.choice (.restriction blocked left) (.restriction blocked right)) :=
  homBisimilarity_of_steps fun _ _ => by
    simp only [restriction_step_iff, choice_step_iff, or_and_right, exists_or]

/-- Empty restriction is a strong identity on every process. -/
theorem restriction_empty (process : StaticProcess Name) :
    lts.HomBisimilarity (.restriction [] process) process :=
  homBisimilarity_of_lifts (F := .restriction []) (G := id) (Φ := Step)
    (fun _ action _ => by cases action <;> simp [restriction_step_iff]) (by simp) process

/-- Restrictions with the same blocked-name membership are strongly
equivalent. -/
theorem restriction_congr_list {first second : List Name}
    (same : ∀ name, name ∈ first ↔ name ∈ second) (process : StaticProcess Name) :
    lts.HomBisimilarity (.restriction first process) (.restriction second process) :=
  homBisimilarity_of_lifts (F := .restriction first) (G := .restriction second)
    (Φ := fun current action next => Step current action next ∧ Allowed first action)
    (fun _ _ _ => by simp only [restriction_step_iff, and_assoc])
    (fun _ action _ => by cases action <;> simp [restriction_step_iff, and_assoc, same]) process

/-- Relabelling preserves terminated processes. -/
theorem relabelling_nil (rename : Relabelling Name) :
    lts.HomBisimilarity (.relabelling rename .nil) .nil :=
  homBisimilarity_of_steps fun _ _ => by simp [relabelling_step_iff, nil_no_step]

/-- Relabelling transforms a prefix label. -/
theorem relabelling_prefix (rename : Relabelling Name) (action : Label Name)
    (continuation : StaticProcess Name) :
    lts.HomBisimilarity (.relabelling rename (.prefix action continuation))
      (.prefix (relabelAction rename action) (.relabelling rename continuation)) :=
  homBisimilarity_of_steps fun _ _ => by
    simp [relabelling_step_iff, prefix_step_iff]

/-- Relabelling distributes over finite nondeterministic choice. -/
theorem relabelling_choice (rename : Relabelling Name) (left right : StaticProcess Name) :
    lts.HomBisimilarity (.relabelling rename (.choice left right))
      (.choice (.relabelling rename left) (.relabelling rename right)) :=
  homBisimilarity_of_steps fun _ _ => by
    simp only [relabelling_step_iff, choice_step_iff, or_and_right, exists_or]

/-- Empty relabelling is a strong identity on every process. -/
theorem relabelling_empty (process : StaticProcess Name) :
    lts.HomBisimilarity (.relabelling ⟨[]⟩ process) process := by
  have unchanged (action : Label Name) : relabelAction (Relabelling.mk []) action = action := by
    cases action <;> simp [relabelAction, Relabelling.apply, Relabelling.applyEntries,
      VisibleLabel.toLabel, VisibleLabel.complement]
  exact homBisimilarity_of_lifts (F := .relabelling ⟨[]⟩) (G := id) (Φ := Step)
    (fun _ _ _ => by simp [relabelling_step_iff, unchanged]) (by simp) process

end Cslib.CCS.StaticProcess
