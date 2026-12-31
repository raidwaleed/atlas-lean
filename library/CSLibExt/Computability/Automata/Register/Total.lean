/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.SetImage
public import Cslib.Foundations.Semantics.LTS.Total

/-!
# Register automata with total register valuations

A `TotalRegisterAutomaton` has no distinguished initial or final locations. Each register
already contains a data value before the first letter. A run on a data word `w : List (S × Atom)`
is a multistep transition `A.toLTS.MTr c w c'`. Completeness is `A.toLTS.Total`: every
configuration has a successor for every letter and data value.

This is the model of the ATLAS page *Register automata with total register valuations*.
-/

@[expose] public section

namespace Cslib.Automata.Register

/-- A constraint on the current input value and the contents of `k` registers. -/
inductive RegisterConstraint (k : ℕ) where
  /-- An unconditional test. -/
  | top
  /-- The input value equals the value in register `r`. -/
  | eq (r : Fin k)
  /-- Both constraints hold. -/
  | and (φ ψ : RegisterConstraint k)
  /-- The constraint does not hold. -/
  | neg (φ : RegisterConstraint k)

variable {S Atom : Type*} {k n : ℕ}

/-- Satisfaction of a register constraint for the valuation `ν` and input value `d`. -/
def RegisterConstraint.Holds (ν : Fin k → Atom) (d : Atom) : RegisterConstraint k → Prop
  | .top => True
  | .eq r => ν r = d
  | .and φ ψ => φ.Holds ν d ∧ ψ.Holds ν d
  | .neg φ => ¬ φ.Holds ν d

/-- A register automaton with `k` registers holding values from an infinite data domain `Atom`,
`n` locations and a finite alphabet `S`. There are no initial or final locations. -/
structure TotalRegisterAutomaton (S Atom : Type*) [Finite S] [Infinite Atom] (k n : ℕ) where
  /-- Each rule gives a source, a letter, a constraint, a set of registers to write and a target. -/
  rules : Finset (Fin n × S × RegisterConstraint k × Finset (Fin k) × Fin n)

namespace TotalRegisterAutomaton

/-- A location and a total valuation of the registers. -/
abbrev Config (Atom : Type*) (k n : ℕ) := Fin n × (Fin k → Atom)

variable [Finite S] [Infinite Atom] (A : TotalRegisterAutomaton S Atom k n)

/-- A step on `(a, d)` uses a rule for `a` whose guard holds before the writes. It stores `d`
in every selected register and leaves all other registers unchanged. -/
def toLTS : LTS (Config Atom k n) (S × Atom) where
  Tr c p c' := ∃ φ up, (c.1, p.1, φ, up, c'.1) ∈ A.rules ∧ φ.Holds c.2 p.2 ∧
    c'.2 = fun r => if r ∈ up then p.2 else c.2 r

/-- The endpoints of runs on the data word `w` from any configuration in `C`. -/
abbrev post (C : Set (Config Atom k n)) (w : List (S × Atom)) : Set (Config Atom k n) :=
  A.toLTS.setImageMultistep C w

/-- A synchronizing word is nonempty and has exactly one possible endpoint when all
locations and all total valuations are allowed as starting configurations. -/
def IsSynchronizing (w : List (S × Atom)) : Prop :=
  w ≠ [] ∧ ∃ c, A.post Set.univ w = {c}

/-- The empty word is not synchronizing, even if there is only one configuration. -/
@[simp]
theorem not_isSynchronizing_nil : ¬ A.IsSynchronizing [] := fun h => h.1 rfl

/-- In a complete register automaton, every data word has a run from any nonempty set of
configurations. -/
theorem post_nonempty (h : A.toLTS.Total) {C : Set (Config Atom k n)} (hC : C.Nonempty)
    (w : List (S × Atom)) : (A.post C w).Nonempty := by
  unfold post
  induction w generalizing C with
  | nil => rwa [LTS.setImageMultistep_nil]
  | cons p w ih =>
    rw [LTS.setImageMultistep_setImage_head]
    obtain ⟨c, hc⟩ := hC
    obtain ⟨b, hb⟩ := h.total c p
    exact ih ⟨b, LTS.tr_setImage hc hb⟩

end TotalRegisterAutomaton

end Cslib.Automata.Register
