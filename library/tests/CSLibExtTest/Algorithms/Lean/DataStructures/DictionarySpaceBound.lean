/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.DictionarySpaceBound
import Mathlib.Tactic.NormNum

/-!
# Tests for `Cslib.Algorithms.Lean.DictionarySpace.infoBound_le` and
`isBigO_infoBound_sub_of_card_eq_rpow`
-/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.DictionarySpaceBound

open Filter Cslib.Algorithms.Lean.DictionarySpace

/-- Positive test of `infoBound_le`: the 5-bit characteristic-vector dictionary on `Fin 5`
storing 2-element subsets satisfies `infoBound (Fin 5) 2 = 4 ≤ 5`. -/
theorem infoBound_le_bitvector_fin5 :
    infoBound (Fin 5) 2 = 4 ∧ infoBound (Fin 5) 2 ≤ 5 := by
  have hval : infoBound (Fin 5) 2 = 4 := by
    unfold infoBound
    decide
  have hle : infoBound (Fin 5) 2 ≤ 5 :=
    infoBound_le (U := Fin 5) (n := 2) (s := 5)
      (fun S i ↦ decide (i ∈ S)) (fun mem x ↦ mem x)
      (fun S _ x ↦ by simp)
  exact ⟨hval, hle⟩

/-- Positive test of `isBigO_infoBound_sub_of_card_eq_rpow` for quadratic universes
`U n = Fin (n ^ 2)` (`c = 2`): `infoBound (Fin (n ^ 2)) n - n * log₂ n = O(n)`. -/
theorem isBigO_quadratic_universe :
    (fun n : ℕ ↦ (infoBound (Fin (n ^ 2)) n : ℝ) - ((2 : ℝ) - 1) * n * Real.logb 2 n)
      =O[atTop ⊓ 𝓟 {n | (Fintype.card (Fin (n ^ 2)) : ℝ) = (n : ℝ) ^ (2 : ℝ)}] fun n ↦ (n : ℝ) :=
  isBigO_infoBound_sub_of_card_eq_rpow (by norm_num : (1 : ℝ) < 2) (fun n ↦ Fin (n ^ 2))

/-- Negative boundary test when `s < infoBound (Fin 5) 2 = 4`: no 3-bit dictionary `(store, query)`
can correctly answer membership queries for all 2-element subsets of `Fin 5`. -/
theorem no_three_bit_dictionary_fin5 :
    ¬∃ (store : Finset (Fin 5) → Fin 3 → Bool) (query : (Fin 3 → Bool) → Fin 5 → Bool),
      ∀ S : Finset (Fin 5), S.card = 2 → ∀ x : Fin 5, query (store S) x = true ↔ x ∈ S := by
  rintro ⟨store, query, hquery⟩
  have hle : infoBound (Fin 5) 2 ≤ 3 := infoBound_le store query hquery
  have hval : infoBound (Fin 5) 2 = 4 := by
    unfold infoBound
    decide
  omega

end CSLibExtTest.Algorithms.Lean.DataStructures.DictionarySpaceBound
