/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.NonhaltingInjectiveReduction

/-!
# Tests for injective reductions to nonhalting on input zero
-/

open Cslib.Decidability Nat.Partrec

-- Membership in the halting set tests the code on input `0`.
example (n : ℕ) : haltingSet n ↔ ((Denumerable.ofNat Code n).eval 0).Dom := Iff.rfl

-- The predicate that always holds is in `Π₁`, so a computable injection maps every number to a
-- code that does not halt on input `0`.
example : ∃ u : ℕ → ℕ, Computable u ∧ Function.Injective u ∧ ∀ n, ¬ haltingSet (u n) := by
  have h : IsPi 1 fun _ ↦ True :=
    pi_mono (n := 0) (ComputablePred.computable_iff.2 ⟨fun _ ↦ true, .const true, by simp⟩)
  obtain ⟨u, hu, hinj, h⟩ := (isPi_one_iff_injective_reduction_not_haltingSet.1 _).1 h
  exact ⟨u, hu, hinj, fun n ↦ (h n).1 trivial⟩

-- The halting set is not in `Π₁`: its complement would be recursively enumerable and so would
-- the halting set, which would make the halting set computable.
example : ¬ IsPi 1 fun n ↦ ¬ ¬ haltingSet n := by
  intro h
  obtain ⟨u, hu, -, h⟩ := (isPi_one_iff_injective_reduction_not_haltingSet.1 _).1 h
  refine isPi_one_iff_injective_reduction_not_haltingSet.2.2 ?_
  exact REPred.of_manyOneReducible ⟨u, hu, fun n ↦ by simpa using not_congr (h n)⟩ rePred_haltingSet
