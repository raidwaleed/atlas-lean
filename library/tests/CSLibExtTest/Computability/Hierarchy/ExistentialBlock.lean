/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Hierarchy.ExistentialBlock

open Cslib.Decidability

namespace CSLibExtTest.Computability.Hierarchy.ExistentialBlock

-- The second coordinate is the witness, even when the two arguments are unequal.
example : Nat.pair 2 5 = 27 ∧ Nat.pair 5 2 = 32 := by decide

example : IsSigma 1 (fun x ↦ x = 2) := by
  have hc : ComputablePred (fun z : ℕ ↦ z = Nat.pair 2 5) :=
    (Primrec.eq.comp Primrec.id (Primrec.const _)).computablePred
  have hB : IsSigma 1 (· ∈ ({Nat.pair 2 5} : Set ℕ)) := sigma_mono (n := 0) hc
  simpa [Nat.pair_eq_pair] using IsSigma.exists_pair le_rfl _ hB

-- Two more existential quantifiers still do not raise a positive level.
example {n : ℕ} (hn : 1 ≤ n) (B : Set ℕ) (hB : IsSigma n (· ∈ B)) :
    IsSigma n (fun x ↦ ∃ y z, Nat.pair (Nat.pair x y) z ∈ B) :=
  IsSigma.exists_pair hn {w | ∃ z, Nat.pair w z ∈ B} (IsSigma.exists_pair hn B hB)

example : ¬ ∀ B : Set ℕ, ComputablePred (· ∈ B) →
    ComputablePred (fun x ↦ ∃ y, Nat.pair x y ∈ B) := by
  obtain ⟨B, hB, _, _, hn⟩ := exists_noncomputable_projection
  exact fun h ↦ hn (h B hB)

end CSLibExtTest.Computability.Hierarchy.ExistentialBlock
