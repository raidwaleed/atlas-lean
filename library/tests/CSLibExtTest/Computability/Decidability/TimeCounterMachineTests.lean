/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.TimeCounterMachine
import Mathlib.Data.Fintype.EquivFin

/-! # Tests for three-counter machines with a time counter -/

namespace TimeCounterMachineTests

open Cslib.Databases Cslib.Databases.TimeCounterMachine

-- A decrement of a zero counter leaves it at zero; an increment adds one.
example : change 0 (-1) = 0 ∧ change 3 (-1) = 2 ∧ change 3 1 = 4 ∧ change 3 0 = 3 := by
  decide

-- The zero test.
example : zeroTest 0 = 0 ∧ zeroTest 5 = 1 := by decide

/-- A machine with no transition at all. -/
def stuck : TimeCounterMachine Unit := ⟨(), fun _ _ _ => none⟩

-- It halts after zero transitions.
example : stuck.Halts := ⟨0, stuck.start, rfl, rfl⟩

/-- On one state, increment the first counter while it is zero, and stop once it is positive. -/
def once : TimeCounterMachine Unit :=
  ⟨(), fun _ b₁ _ => if b₁ = 0 then some ((), 1, 0) else none⟩

-- One transition takes $(s_1,0,0,0)$ to $(s_1,1,0,1)$, which has no next configuration.
example : once.run 1 = some ((), ![1, 0, 1]) := by
  simp [run, start, next, once, zeroTest, change]

example : once.Halts := by
  refine ⟨1, ((), ![1, 0, 1]), ?_, ?_⟩
  · simp [run, start, next, once, zeroTest, change]
  · simp [next, once, zeroTest]

/-- On one state, always increment the first counter. -/
def forever : TimeCounterMachine Unit := ⟨(), fun _ _ _ => some ((), 1, 0)⟩

-- Its run never stops, so it does not halt.
example : ¬ forever.Halts := by
  rintro ⟨n, c, -, hc⟩
  simp [next, forever] at hc

end TimeCounterMachineTests
