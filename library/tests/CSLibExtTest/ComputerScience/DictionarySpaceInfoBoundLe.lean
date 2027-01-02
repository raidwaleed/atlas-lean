/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.DictionarySpaceInfoBoundLe

/-!
# Tests for the information-theoretic lower bound for dictionaries

Instances and corollaries of `Cslib.Algorithms.Lean.DictionarySpace.infoBound_le`: a three-bit
dictionary for the two-element subsets of `Fin 4` that attains the bound, the impossibility of a
two-bit one, the characteristic-vector dictionary for every universe `Fin u`, the bound
`log₂ C(|U|, n) ≤ s` without rounding up, and the case `|U| < n`.
-/

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.DictionarySpaceInfoBoundLe

open Cslib.Algorithms.Lean.DictionarySpace

/-! ### A dictionary that attains the bound -/

/-- Stores a subset of `Fin 4` as the membership bits of `0`, `1` and `2`. -/
private def parityStore (S : Finset (Fin 4)) : Fin 3 → Bool :=
  fun i ↦ decide (i.castSucc ∈ S)

/-- Reads the membership bits of `0`, `1` and `2`, and answers for `3` with their parity. -/
private def parityQuery (m : Fin 3 → Bool) (x : Fin 4) : Bool :=
  if h : x.val < 3 then m ⟨x.val, h⟩ else (m 0 ^^ m 1) ^^ m 2

/-- The three bits answer every membership query on the two-element subsets of `Fin 4`. -/
private theorem parityQuery_parityStore : ∀ S : Finset (Fin 4), S.card = 2 →
    ∀ x : Fin 4, parityQuery (parityStore S) x = true ↔ x ∈ S := by
  decide

-- The theorem applied to this dictionary bounds the space of the `C(4, 2) = 6` sets by three bits.
example : infoBound (Fin 4) 2 ≤ 3 :=
  infoBound_le parityStore parityQuery parityQuery_parityStore

-- The dictionary is optimal: the bound is exactly its three bits.
example : infoBound (Fin 4) 2 = 3 := by decide

/-- The parity dictionary answers incorrectly on the singleton `{0}`. -/
example : ¬∀ x : Fin 4, parityQuery (parityStore {0}) x = true ↔ x ∈ ({0} : Finset (Fin 4)) := by
  decide

/-! ### Too few bits -/

-- No two-bit dictionary stores the two-element subsets of a four-element universe.
example : ¬∃ (store : Finset (Fin 4) → Fin 2 → Bool) (query : (Fin 2 → Bool) → Fin 4 → Bool),
    ∀ S : Finset (Fin 4), S.card = 2 → ∀ x : Fin 4, query (store S) x = true ↔ x ∈ S := by
  rintro ⟨store, query, hquery⟩
  have h : infoBound (Fin 4) 2 ≤ 2 := infoBound_le store query hquery
  exact absurd h (by decide)

-- No six-bit dictionary stores the three-element subsets of a ten-element universe: there are
-- `C(10, 3) = 120` of them and only `2 ^ 6 = 64` memory contents.
example (store : Finset (Fin 10) → Fin 6 → Bool) (query : (Fin 6 → Bool) → Fin 10 → Bool) :
    ¬∀ S : Finset (Fin 10), S.card = 3 → ∀ x : Fin 10, query (store S) x = true ↔ x ∈ S := by
  intro hquery
  have h : infoBound (Fin 10) 3 ≤ 6 := infoBound_le store query hquery
  exact absurd h (by decide)

/-! ### Corollaries for every universe -/

-- The characteristic vector is a dictionary with one bit per key, so the bound is at most `u`.
example (u n : ℕ) : infoBound (Fin u) n ≤ u :=
  infoBound_le (fun S i ↦ decide (i ∈ S)) (fun m x ↦ m x) fun S _ x ↦ by simp

-- The bound without rounding up, `log₂ C(|U|, n) ≤ s`.
example {U : Type*} [Fintype U] {n s : ℕ} (store : Finset U → Fin s → Bool)
    (query : (Fin s → Bool) → U → Bool)
    (hquery : ∀ S : Finset U, S.card = n → ∀ x : U, query (store S) x = true ↔ x ∈ S) :
    Real.logb 2 ((Fintype.card U).choose n) ≤ s := by
  have h : infoBound U n ≤ s := infoBound_le store query hquery
  rw [infoBound, ← Real.natCeil_logb_natCast] at h
  exact_mod_cast Nat.ceil_le.1 h

/-! ### No set of the prescribed size -/

-- When `|U| < n` there is no set to store: a memory of no bits serves, and the bound is `0`.
example {U : Type*} [Fintype U] {n : ℕ} (hn : Fintype.card U < n) : infoBound U n = 0 :=
  Nat.le_zero.1 <| infoBound_le (s := 0) (fun _ _ ↦ false) (fun _ _ ↦ false) fun S hS ↦
    absurd (hS ▸ S.card_le_univ) hn.not_ge

end CSLibExtTest.ComputerScience.DictionarySpaceInfoBoundLe
