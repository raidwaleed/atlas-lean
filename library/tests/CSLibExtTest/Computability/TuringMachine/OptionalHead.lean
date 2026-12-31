/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.TuringMachine.OptionalHead

/-! # Checks for empty windows, head motion and headless configurations -/

open Cslib.ReversibleTuringMachine OptionalHead

namespace OptionalHeadTest

-- A machine reading and writing nothing can still jump by an arbitrary displacement.
private def jump (v : Site 2) (s : State 2 3 1) : State 2 3 1 := { s with head := s.head + v }

private theorem jump_local (v : Site 2) : IsLocal (jump v) := by
  refine ⟨∅, ∅, fun p => (fun i => False.elim (Finset.notMem_empty _ i.2), p.2, v), ?_⟩
  funext s
  apply Configuration.ext <;> simp [jump, LocalRule.step]

example (v : Site 2) : ∃ U, IsLocal U ∧ U ∘ jump v = id ∧ jump v ∘ U = id := by
  apply (bijective_iff_local_inverse (by decide) (by decide) (by decide) _ (jump_local v)).mp
  refine Function.bijective_iff_has_inverse.mpr ⟨jump (-v), ?_, ?_⟩
  · intro s
    simp [jump]
  · intro s
    simp [jump]

-- Forgetting the marker is continuous, equivariant and fixes every headless tape, but it
-- cannot be the extension of a moving-head machine.
private def forget (c : Space 1 2 1) : Space 1 2 1 := empty fun i => (c.val i).1

example : Continuous forget ∧ (∀ g, Function.Commute forget (translate g)) ∧
    (∀ x, forget (empty x) = empty x) ∧
    ¬ ∃ T, IsLocal T ∧ ∀ s, forget (mark s) = mark (T s) := by
  have he (x : Tape 1 2) : forget (empty x) = empty x := rfl
  refine ⟨?_, fun _ _ => rfl, he, ?_⟩
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).fst.prodMk
      continuous_const
  · intro h
    have hs := ((localRule_iff_continuous_equivariant (by decide) (by decide) (by decide)
      forget).mp ⟨he, h⟩).2.2.2
    obtain ⟨t, ht⟩ := hs ⟨fun _ => 0, 0, 0⟩
    have := congrArg (fun c => (c.val t.head).2) ht
    simp [forget, empty, mark] at this

-- The general result also includes empty alphabets and dimension zero.
example : Continuous (id : Space 0 0 0 → Space 0 0 0) :=
  ((localRule_iff_continuous_equivariant_general id).mp
    ⟨fun _ => rfl, id, isLocal_id, fun _ => rfl⟩).1

end OptionalHeadTest
