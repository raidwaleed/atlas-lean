/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranExistsOpxDIsBigORpow

/-!
# Tests for the power saving for continuous Turán numbers
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranExistsOpxDIsBigORpow

open MetaMathlibExt

private def corner : Set (Fin 3 → ℝ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 2, 0], ![0, 0, 3]}

example : ∃ α : ℝ, α < 3 ∧
    (fun n : ℕ => opxD 3 n corner) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
  obtain ⟨ε, hε, hbound⟩ := exists_opxD_isBigO_rpow (P := corner) (by simp [corner])
  exact ⟨3 - ε, sub_lt_self _ hε, by simpa using hbound⟩

example : ∃ ε : ℝ, 0 < ε ∧
    (fun n : ℕ => opxD 0 n {0}) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (-ε)) := by
  simpa using exists_opxD_isBigO_rpow (P := ({0} : Set (Fin 0 → ℝ))) (Set.finite_singleton _)

example : ∃ ε : ℝ, 0 < ε ∧
    (fun n : ℕ => opxD 2 n ∅) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (2 - ε)) := by
  simpa only [Nat.cast_ofNat] using
    exists_opxD_isBigO_rpow (P := (∅ : Set (Fin 2 → ℝ))) Set.finite_empty

end MathlibExtTest.Combinatorics.ContinuousTuranExistsOpxDIsBigORpow
