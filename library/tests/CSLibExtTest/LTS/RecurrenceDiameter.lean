/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.LTS.RecurrenceDiameter

/-!
# Boundary cases for loop-free induction

The base must see deadlocks before the requested depth. The step need not check a path that
repeats a state, even if it ends outside the safety property.
-/

namespace Cslib.LTS.RecurrenceDiameter

-- The unsafe initial state cannot extend to a path of length one.
example : ¬Base Set.univ (fun _ _ : Unit => False) ∅ 1 := by
  intro hb
  exact hb 0 (by decide) (fun _ => ()) (Set.mem_univ _) finiteRun_zero 0 le_rfl

example : rd (fun _ _ : Empty => False) = 0 :=
  recurrenceDiameter_zero Empty _ (fun _ _ h => h)

example : Base Set.univ (fun _ _ : Unit => False) Set.univ 0 ∧
    Step (fun _ _ : Unit => False) Set.univ 0 := by
  have h := loop_free_complete Unit Set.univ (fun _ _ => False) Set.univ
    (fun _ _ y _ => Set.mem_univ y)
  rwa [recurrenceDiameter_zero Unit _ (fun _ _ he => he)] at h

-- The run false, false, true has an unsafe endpoint, but is not loop-free.
example : Step (fun _ _ : Bool => True) {false} 1 := by
  intro ss hfree hp
  have he : ss 0 = ss 1 := (show ss 0 = false from hp 0 (by decide)).trans
    (show ss 1 = false from hp 1 le_rfl).symm
  exact ((loopFreePath_iff.mp hfree).2 0 1 (by decide) (by decide) he).elim

example {S : Type*} [Finite S] (I : Set S) (T : S → S → Prop) (P : Set S)
    (h : ∃ k, Base I T P k ∧ Step T P k) : Base I T P (rd T) ∧ Step T P (rd T) :=
  loop_free_complete S I T P (loop_free_sound S I T P h)

end Cslib.LTS.RecurrenceDiameter
