/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.Modal.OneRole

/-!
# Tests for the one-role translation
-/

namespace CSLibExtTest.Logic.Modal.OneRole

open Cslib Cslib.Logic Cslib.Logic.Modal Cslib.Logic.Modal.ALC
open Cslib.Logic.Modal.ALC.OneRole HasDynamicBox

/-- A single edge witnesses height one, not height zero. Its source is not an old
point: seeing a dead end alone does not suffice. -/
example (v : Bool → Unit → Prop) :
    let I : Model Bool (PFunctor.mkUnary Unit) Unit :=
      ⟨Frame.ofRelations (fun _ x y => x = false ∧ y = true), v⟩
    Satisfies I false (delta 1) ∧ ¬Satisfies I false (delta 0) ∧ ¬Satisfies I false omega := by
  intro I
  obtain ⟨hd, ho, _⟩ := tests (m := 1) I
  rw [hd, hd, ho]
  simp [Depth, Old, Walk, I, Frame.ofRelations_diagonal_iff]

/-- With no successors the translated universal restriction is true, and even guarded
bottom is true since there are no old points. -/
example (I : Model Unit (PFunctor.mkUnary Unit) Bool) (h : ∀ y, ¬I.diagonal () () y)
    (C : Concept Bool (Fin 2)) :
    Satisfies I () (translate (dynBox (1 : Fin 2) C)) ∧
      Satisfies I () (sharp (.false : Concept Bool (Fin 2))) := by
  rw [translate_box]
  refine ⟨Satisfies.dynBox_iff_forall.mpr fun y hy => (h y hy).elim, Or.inl ?_⟩
  intro ho
  obtain ⟨y, hy, _⟩ := (((tests (m := 2) I).2.1 ()).mp ho).1
  exact h y hy

/-- Empty premise lists give exactly consequence from top on both sides. -/
example (D : Concept Bool (Fin 2)) :
    FrameConsequence.{0, 0, 0} .true D ↔ FrameConsequence.{0, 0, 0} .true (sharp D) :=
  (realization_and_consequence [] D).2

end CSLibExtTest.Logic.Modal.OneRole
