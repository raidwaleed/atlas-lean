/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.TwoRegisterTable

/-! # Tests for two-counter machines with a halting state -/

open Cslib.Decidability Cslib.Decidability.TwoRegisterTable
open Cslib.CounterMachineEquivalenceWanted (instrReg)

namespace TwoRegisterTableTest

example : (compile []).haltingTime = 1 := compile_empty

-- The first decrement saturates, the first jump falls through, and the second jumps past the end.
private def program : List CounterInstr := [.dec 0, .inc 1, .jz 1 9, .dec 1, .jz 1 9, .inc 0]

example : (compile program).haltingTime = (5 : ℕ) := by
  apply ((compile program).haltingTime_eq_iff 5).mpr
  exact ⟨_, rfl, rfl⟩

example : (compile program).run 6 = none := rfl

-- A jump to the only instruction never reaches the final state.
example : (compile [.jz 0 0]).haltingTime = ⊤ := by
  rw [compile_exact_first_hit _ (by simp [instrReg]) (by decide), ENat.iInf_natCast_eq_top]
  refine ⟨fun ⟨t, ht⟩ => ?_⟩
  have h := Function.iterate_fixed (f := counterStep [.jz 0 0]) (x := counterInit []) rfl t
  rw [counterExecN, h] at ht
  exact Nat.not_succ_le_zero 0 ht

example : (compile [.inc 1]).Halts := by
  apply (compile_halts_iff _ (by simp [instrReg])).mpr
  exact ⟨1, le_rfl⟩

end TwoRegisterTableTest
