/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GreedyInterleaving
import Mathlib.Tactic

/-!
# Tests for the greedy interleaving of nonincreasing sequences

Two nonincreasing sequences, $3, 1, 1, \dots$ and $2, 2, 0, 0, \dots$:
* the greedy order $0, 1, 1, 0, 0, \dots$ takes $3, 2, 2$ in its first three rounds;
* no order takes a larger sum in its first three rounds, as the
  finite bound says.

No example assumes a hypothesis.
-/

open Cslib.Algorithms.Lean.MarkovDecision.GreedyInterleaving

namespace CSLibExtTest.Algorithms.Lean.MDP.GreedyInterleaving

-- The sequences `3, 1, 1, …` and `2, 2, 0, 0, …`.
private def c : Fin 2 → ℕ → ℝ
  | 0, u => if u = 0 then 3 else 1
  | 1, u => if u ≤ 1 then 2 else 0

-- The greedy order `0, 1, 1, 0, 0, …`.
private def g : ℕ → Fin 2 := fun t => if t = 1 ∨ t = 2 then 1 else 0

-- Both sequences are nonincreasing.
private theorem antitone_c : ∀ i, Antitone (c i) := by
  intro i u v huv
  fin_cases i <;> simp only [c] <;> split_ifs <;> norm_num <;> omega

-- The counts and values of the greedy order in its first three rounds.
private theorem count_g : Nat.count (g · = 0) 0 = 0 ∧ Nat.count (g · = 1) 0 = 0 ∧
    Nat.count (g · = 0) 1 = 1 ∧ Nat.count (g · = 1) 1 = 0 ∧ Nat.count (g · = 0) 2 = 1 ∧
    Nat.count (g · = 1) 2 = 1 := by decide

private theorem interleave_g :
    interleave c g 0 = 3 ∧ interleave c g 1 = 2 ∧ interleave c g 2 = 2 := by
  obtain ⟨h₀, -, -, h₁, -, h₂⟩ := count_g
  refine ⟨?_, ?_, ?_⟩
  · change c (g 0) (Nat.count (g · = g 0) 0) = 3
    rw [show g 0 = 0 from rfl, h₀]
    simp [c]
  · change c (g 1) (Nat.count (g · = g 1) 1) = 2
    rw [show g 1 = 1 from rfl, h₁]
    simp [c]
  · change c (g 2) (Nat.count (g · = g 2) 2) = 2
    rw [show g 2 = 1 from rfl, h₂]
    simp [c]

/-- The greedy order takes $3, 2, 2$ in its first three rounds. -/
example : ∑ t ∈ Finset.range 3, interleave c g t = 7 := by
  obtain ⟨h₀, h₁, h₂⟩ := interleave_g
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h₀, h₁, h₂]
  norm_num

-- The greedy order is greedy in its first three rounds.
private theorem greedy_g : ∀ t < 3, ∀ i, c i (Nat.count (g · = i) t) ≤ interleave c g t := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅⟩ := count_g
  obtain ⟨h₀, h₁, h₂⟩ := interleave_g
  intro t ht i
  interval_cases t <;> fin_cases i <;> norm_num [c, c₀, c₁, c₂, c₃, c₄, c₅, h₀, h₁, h₂]

/-- Hence no order takes a larger sum in its first three rounds. -/
example (b : ℕ → Fin 2) : ∑ t ∈ Finset.range 3, interleave c b t ≤ 7 := by
  have h := sum_range_interleave_le antitone_c greedy_g b
  obtain ⟨h₀, h₁, h₂⟩ := interleave_g
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h₀, h₁, h₂] at h ⊢
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.GreedyInterleaving
