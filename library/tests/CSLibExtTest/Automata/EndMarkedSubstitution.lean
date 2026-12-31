/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Automata.EndMarkedSubstitution

/-!
# Tests for the two-tape substitution transducer
-/

@[expose] public section

open Cslib.Automata Cslib.Automata.EndMarkedSubstitution

namespace CSLibExtTest.Automata.EndMarkedSubstitution

private def blocks (i : Fin 2) : List Bool := if i = 0 then [] else [true, false]

-- Four control states and two positions in the nonempty block.
example : Fintype.card (State blocks) = 6 := by decide

example : instruction blocks (.read false) = .inl (fun a =>
    a.map fun i => enter blocks i 0) := by
  rw [instruction, Sum.inl.injEq]
  funext a
  cases a <;> rfl

example : instruction blocks (.check ⟨1, 1, by decide⟩) = .inr (some false, .read true) := rfl

example : ¬Transducer.Translates (machine blocks) [none] [none] :=
  fun hr => ((transducer_graph blocks [] []).mp hr).1 rfl

example : Transducer.Translates (machine blocks) [some 0, none] [none] :=
  (transducer_graph blocks [0] []).mpr ⟨by decide, rfl⟩

example : Transducer.Translates (machine blocks) [some 1, some 0, some 1, none]
    [some true, some false, some true, some false, none] :=
  (transducer_graph blocks [1, 0, 1] [true, false, true, false]).mpr ⟨by decide, rfl⟩

example : ¬Transducer.Translates (machine blocks) [some 1, none] [some true, some true, none] :=
  fun hr => (by decide : [true, true] ≠ [1].flatMap blocks)
    ((transducer_graph blocks [1] [true, true]).mp hr).2

example : ¬Transducer.Translates (machine blocks) [some 0, none] [some true, none] :=
  fun hr => (by decide : [true] ≠ [0].flatMap blocks) ((transducer_graph blocks [0] [true]).mp hr).2

example (h : Fin 0 → List Bool) (w : List (Fin 0)) (v : List Bool) :
    ¬Transducer.Translates (machine h) (w.map some ++ [none]) (v.map some ++ [none]) := by
  rw [transducer_graph]
  cases w with
  | nil => simp
  | cons i _ => exact Fin.elim0 i

end CSLibExtTest.Automata.EndMarkedSubstitution
