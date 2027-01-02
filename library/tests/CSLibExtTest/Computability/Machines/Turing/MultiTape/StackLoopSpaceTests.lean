/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.StackLoopSpace

/-! Test for the iteration of stack machines: one round of a program which halts at once. -/

open Turing Cslib.Turing.MultiTapeTM.StackLoop MetaMathlibExt.TM2Program

-- One round whose word keeps its first bit `true` is the last one, so the input is the output.
example : ∃ (k N c : ℕ) (tm : MultiTapeTM k Bool (Fin N)), ∀ x : List Bool,
    ∃ t, tm.ComputesInTimeAndSpace x x t (loopSpace k c x.length (x.length + 1) 1) := by
  obtain ⟨k, N, c, tm, h⟩ :=
    exists_loop_machine (K := Unit) (Λ := Unit) (fun _ => .halt) () () ()
  refine ⟨k, N, c, tm, fun x => h x x _ 1 1 (fun _ => true :: x) rfl (fun _ _ => ?_)
    (fun i _ _ => by omega) one_pos rfl fun _ _ => by simp⟩
  exact ⟨false, 1, le_rfl, Run.single rfl⟩
