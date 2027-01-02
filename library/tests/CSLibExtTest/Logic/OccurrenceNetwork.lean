/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.OccurrenceNetwork

/-!
# Tests for the complete network of a Boolean equation system
-/

namespace Cslib.Languages.Synchronous.OccurrenceNetwork.Tests

/-- With no equations, the input copies are all the coordinates. -/
example (C : Circuit Bool Empty) (a : Bool → Bool) (x : State C) :
    size C = 2 ∧ ∀ i, completeNetwork C a x (.inl i) = a i :=
  ⟨by simp [size, Slot, Wire, Gate], fun _ => rfl⟩

/-- With no inputs either, the unique state is the empty tuple. -/
example (C : Circuit Empty Empty) : size C = 0 ∧ Nat.card (State C) = 1 :=
  (excitation_coordinates C).2.2 inferInstance inferInstance

private def atom : Circuit Unit Unit := fun _ => .input ()

/-- The three delay elements of a bare input read the assignment, the wire and the copy,
respectively. In particular an input change need not yet be on the wire. -/
example (a : Unit → Bool) (x : State atom) :
    size atom = 3 ∧
    completeNetwork atom a x (.inl ()) = a () ∧
    completeNetwork atom a x (.inr (.inl (root atom ()))) =
      x (.inr (.inr ⟨root atom (), ⟨0, by decide⟩⟩)) ∧
    completeNetwork atom a x (.inr (.inr ⟨root atom (), ⟨0, by decide⟩⟩)) = x (.inl ()) :=
  ⟨by decide, rfl, rfl, rfl⟩

private def mutualRefs : Circuit Empty Bool
  | true => .var false
  | false => .not (.var true)

/-- A bare variable gets an identity gate even in a cycle. Negation reads its wire,
not the requested value at the other root. -/
example (x : State mutualRefs) :
    let p := root mutualRefs true
    let q := root mutualRefs false
    instruction mutualRefs p = .copy (.inr q) ∧ instruction mutualRefs q = .neg (.inr p) ∧
      completeNetwork mutualRefs Empty.elim x (.inr (.inl q)) =
        !x (.inr (.inr ⟨q, ⟨0, by decide⟩⟩)) := ⟨rfl, rfl, rfl⟩

private def feedback : Circuit Empty Unit := fun _ => .or (.var ()) (.var ())

/-- With no inputs a recursive disjunction has one gate and two distinct wires, both
driven by that gate. The gate reads the two current wire bits. -/
example (x : State feedback) :
    let g := root feedback ()
    let l : Wire feedback := ⟨g, ⟨0, by decide⟩⟩
    let r : Wire feedback := ⟨g, ⟨1, by decide⟩⟩
    let y := completeNetwork feedback Empty.elim x
    size feedback = 3 ∧ l ≠ r ∧ y (.inr (.inr l)) = x (.inr (.inl g)) ∧
      y (.inr (.inr r)) = x (.inr (.inl g)) ∧
      y (.inr (.inl g)) = (x (.inr (.inr l)) || x (.inr (.inr r))) := by
  intro g l r y
  refine ⟨by decide, ?_, rfl, rfl, rfl⟩
  intro he
  exact Nat.zero_ne_one (congrArg (fun w : Wire feedback => w.2.val) he)

private def twice : Circuit Empty Unit := fun _ => .or (.not (.var ())) (.not (.var ()))

/-- Two occurrences of the same compound expression have separate driver gates. -/
example (x : State twice) :
    let g := root twice ()
    let y := completeNetwork twice Empty.elim x
    y (.inr (.inr ⟨g, ⟨0, by decide⟩⟩)) = x (.inr (.inl ⟨(), some (.inl none)⟩)) ∧
    y (.inr (.inr ⟨g, ⟨1, by decide⟩⟩)) = x (.inr (.inl ⟨(), some (.inr none)⟩)) :=
  ⟨rfl, rfl⟩

/-- Conjunction of an input with itself expands to three negations and one disjunction,
with five argument wires and one input copy. -/
example : size (fun _ : Unit => (CircuitExpr.input ()).and (.input ())) = 10 := by
  simp only [CircuitExpr.and_def]
  decide

end Cslib.Languages.Synchronous.OccurrenceNetwork.Tests
