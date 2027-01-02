/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PalindromeReciprocals
import Mathlib.Tactic.NormNum

open Finset PalindromicBlocks

/-- The first two ternary blocks have reciprocal sums `3 / 2` and `3 / 8`. -/
example : reciprocal 3 1 = 3 / 2 ∧ reciprocal 3 2 = 3 / 8 := by
  obtain ⟨h₁, h₂, _⟩ := reciprocal_bounds 3 (by decide)
  have hx : Ico 1 (3 : ℕ) = {1, 2} := by decide
  norm_num [hx] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- In base two the three-digit correction gives a lower bound of `7 / 24`. -/
example : 7 / 24 ≤ reciprocal 2 3 ∧ reciprocal 2 3 ≤ 5 / 12 := by
  obtain ⟨_, _, lo, hi, _⟩ := reciprocal_bounds 2 le_rfl
  have h : Ico 2 (4 : ℕ) = {2, 3} := by decide
  have h' : Ico 1 (2 : ℕ) = {1} := by decide
  convert And.intro lo hi using 2 <;> norm_num [h, h']

/-- Lengths four and five have the same bounds, although five has a free middle digit. -/
example (d : ℕ) (hd : d = 4 ∨ d = 5) :
    7 / 48 ≤ reciprocal 2 d ∧ reciprocal 2 d ≤ 5 / 24 := by
  have h := (reciprocal_bounds 2 le_rfl).2.2.2.2 d (by omega)
  have hy : Ico 2 (4 : ℕ) = {2, 3} := by decide
  have hz : Icc 3 (4 : ℕ) = {3, 4} := by decide
  norm_num [show d / 2 = 2 by omega, hy, hz] at h ⊢
  exact h
