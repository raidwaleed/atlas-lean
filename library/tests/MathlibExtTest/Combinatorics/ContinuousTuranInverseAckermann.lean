/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranInverseAckermann
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for almost linear continuous Turán numbers

Check the diagonal convention at small thresholds and apply the bound to the empty
pattern and to a pattern that alternates between two columns.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranInverseAckermann

open MetaMathlibExt

example : inverseAckermann 0 = 0 := Nat.eq_zero_of_le_zero (inverseAckermann_le (Nat.zero_le _))

example : inverseAckermann 7 = 2 := by
  apply le_antisymm (inverseAckermann_le (by simp))
  by_contra! h
  have hle : inverseAckermann 7 ≤ 1 := by omega
  have h' := (le_ack_inverseAckermann 7).trans (ack_le_ack hle hle)
  simp at h'

example : inverseAckermann 8 = 3 := inverseAckermann_eight

example : ∃ t : ℕ, (fun n : ℕ => opx n ∅) =O[Filter.atTop]
    (fun n : ℕ => (n : ℝ) * 2 ^ (inverseAckermann n ^ t)) :=
  exists_opx_isBigO_inverseAckermann Set.finite_empty (by simp)

example : ∃ (t : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    opx n {(-2, 0), (1, 1), (-2, 3), (1, 7)} ≤
      C * ((n : ℝ) * 2 ^ (inverseAckermann n ^ t)) := by
  let P : Set (ℝ × ℝ) := {(-2, 0), (1, 1), (-2, 3), (1, 7)}
  have hrow : Set.InjOn Prod.snd P := by
    intro p hp q hq
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨t, ht⟩ := exists_opx_isBigO_inverseAckermann (by simp [P]) hrow
  obtain ⟨C, hC, h⟩ := ht.exists_pos
  refine ⟨t, C, hC, ?_⟩
  filter_upwards [h.bound] with n hn
  simpa only [Real.norm_of_nonneg (opx_nonneg _ _), Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ (n : ℝ) * 2 ^ (inverseAckermann n ^ t))] using hn

end MathlibExtTest.Combinatorics.ContinuousTuranInverseAckermann
