/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PerrinSignedSquares

namespace MetaMathlibExt

private def solutions : Set (ℕ × ℕ) :=
  {nm | 0 < nm.1 ∧ 0 < nm.2 ∧
    (perrinNeg nm.1 = (perrinSequence nm.2 : ℤ) ^ 2 ∨
      perrinNeg nm.1 = -((perrinSequence nm.2 : ℤ) ^ 2))}

example : (5, 2) ∈ solutions ∧ (5, 4) ∈ solutions ∧
    (18, 5) ∈ solutions ∧ (18, 6) ∈ solutions := by
  rw [solutions, perrinNeg_eq_pm_perrinSequence_sq]
  simp

-- Translating each exceptional residue pair by one period fails to give a solution.
example : (13442, 3353) ∉ solutions ∧ (13445, 3362) ∉ solutions := by
  rw [solutions, perrinNeg_eq_pm_perrinSequence_sq]
  simp

example {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : perrinNeg n = -((perrinSequence m : ℤ) ^ 2)) :
    False := by
  have hs : (n, m) ∈ solutions := ⟨hn, hm, Or.inr h⟩
  rw [solutions, perrinNeg_eq_pm_perrinSequence_sq] at hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact (by decide : ¬ _) h

end MetaMathlibExt
