/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BeckFialaDiscrepancy

open MathlibExt.Combinatorics.BeckFialaDiscrepancyWanted

namespace MathlibExtTest.Combinatorics.BeckFialaDiscrepancy

/-- The degree-two system of the edges of a triangle has a signing within the universal bound. -/
example : ∃ C : ℝ, 0 < C ∧ ∃ chi : Fin 3 → ℝ, (∀ j, chi j = 1 ∨ chi j = -1) ∧
    |chi 0 + chi 1| ≤ C * Real.sqrt 2 ∧ |chi 1 + chi 2| ≤ C * Real.sqrt 2 ∧
      |chi 0 + chi 2| ≤ C * Real.sqrt 2 := by
  obtain ⟨C, hC, h⟩ := conjecture_holds
  obtain ⟨chi, hchi, hb⟩ := h 3 3 2 ![{0, 1}, {1, 2}, {0, 2}] (by decide)
  refine ⟨C, hC, chi, hchi, ?_, ?_, ?_⟩
  · simpa using hb 0
  · simpa using hb 1
  · simpa using hb 2

/-- The constant is uniform: one `C` serves the full system of all `2 ^ k` subsets of `Fin k`, in
which each element has degree at most `2 ^ k`, for every `k`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ chi : Fin k → ℝ, (∀ j, chi j = 1 ∨ chi j = -1) ∧
    ∀ T : Finset (Fin k), |∑ j ∈ T, chi j| ≤ C * Real.sqrt (2 ^ k : ℕ) := by
  obtain ⟨C, hC, h⟩ := conjecture_holds
  refine ⟨C, hC, fun k => ?_⟩
  let e : Finset (Fin k) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨chi, hchi, hb⟩ := h k (2 ^ k) (2 ^ k) e.symm
    fun j => (Finset.card_le_univ _).trans (by simp)
  exact ⟨chi, hchi, fun T => by simpa using hb (e T)⟩

/-- Pairwise disjoint sets have degree at most `1`, so some signing has every sum at most `C`,
however large the sets are. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)),
    (∀ i i', i ≠ i' → Disjoint (S i) (S i')) →
      ∃ chi : Fin n → ℝ, (∀ j, chi j = 1 ∨ chi j = -1) ∧ ∀ i, |∑ j ∈ S i, chi j| ≤ C := by
  obtain ⟨C, hC, h⟩ := conjecture_holds
  refine ⟨C, hC, fun n m S hS => ?_⟩
  obtain ⟨chi, hchi, hb⟩ := h n m 1 S fun j => Finset.card_le_one.mpr fun i hi i' hi' => by
    by_contra hne
    exact Finset.disjoint_left.mp (hS i i' hne) (by simpa using hi) (by simpa using hi')
  exact ⟨chi, hchi, fun i => by simpa using hb i⟩

/-- In degree `0` the bound is `0`, and it holds because every set is empty. -/
example (S : Fin 2 → Finset (Fin 3)) (hS : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ 0) :
    ∃ chi : Fin 3 → ℝ, (∀ j, chi j = 1 ∨ chi j = -1) ∧ ∀ i, ∑ j ∈ S i, chi j = 0 := by
  obtain ⟨C, -, h⟩ := conjecture_holds
  obtain ⟨chi, hchi, hb⟩ := h 3 2 0 S hS
  exact ⟨chi, hchi, fun i => by simpa using hb i⟩

end MathlibExtTest.Combinatorics.BeckFialaDiscrepancy
