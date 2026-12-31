/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.TriangularTable
import Mathlib.Data.Set.Insert

open Cslib.Automata

private def shift : TriangularRule Bool where
  start := true
  blank := false
  forbidden := ∅
  step left center right := match left with
    | none => right
    | some x => x && !center && !right

-- The new leftmost cell is false, but its neighbor still reads the old true start.
example : shift.row 1 0 = false ∧ shift.row 1 1 = true ∧ shift.row 2 0 = true :=
  ⟨rfl, rfl, rfl⟩

example (n : ℕ) : shift.row (n + 1) (n + 1) = shift.row n n := by
  rw [shift.last_cell_and_avoidance.2.1]
  simp [shift]

example : shift.Avoids := fun _ _ _ ↦ Set.notMem_empty _

-- The blank is forbidden, but only padding ever contains it.
example :
    let r : TriangularRule Bool := { shift with forbidden := {false}, step := fun _ _ _ ↦ true }
    r.Avoids := by
  intro r
  refine r.last_cell_and_avoidance.2.2.mpr ⟨by simp [r, shift], ?_⟩
  intro n j hj
  simp [TriangularRule.row, hj, r]

-- With start equal to blank, the initial cell still counts.
example : ¬({ shift with start := false, forbidden := Set.univ } : TriangularRule Bool).Avoids :=
  fun h ↦ h 0 0 (Nat.le_refl _) (Set.mem_univ _)
