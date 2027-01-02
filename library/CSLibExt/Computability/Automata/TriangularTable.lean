/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs

/-!
# Triangular tables with a left marker and right blanks

A row grows by one cell at each step. Row and column numbers start at zero, so `row n j`
represents column `j + 1` of the row of length `n + 1` when `j ≤ n`.
-/

@[expose] public section

namespace Cslib.Automata

/-- A triangular rule on a finite alphabet `α`. The marker `none` is distinct from every
letter `some x`. The start and blank may coincide, and any set of letters may be forbidden. -/
structure TriangularRule (α : Type*) [Finite α] where
  /-- The single letter in the initial row. -/
  start : α
  /-- The letter read beyond the right edge of a row. -/
  blank : α
  /-- Letters excluded from the displayed cells of an avoiding table. -/
  forbidden : Set α
  /-- The new letter as a function of the old left, central and right entries. -/
  step : Option α → α → α → α

namespace TriangularRule

variable {α : Type*} [Finite α] (r : TriangularRule α)

/-- Row `n` displays columns `0` through `n` and reads as blank farther right. Row zero
displays only the start letter. Each later row uses three adjacent entries of the previous
row, with `none` as the left input at column zero. -/
def row : ℕ → ℕ → α
  | 0 => fun j ↦ if j = 0 then r.start else r.blank
  | n + 1 => fun j ↦
    if j ≤ n + 1 then
      r.step (if j = 0 then none else some (row n (j - 1))) (row n j) (row n (j + 1))
    else r.blank

/-- A table avoids its forbidden letters when none occurs in any displayed cell, including
the start. The test does not inspect the padding. -/
def Avoids : Prop := ∀ n j : ℕ, j ≤ n → r.row n j ∉ r.forbidden

/-- Columns past the right edge read as blank. Each new row ends with the output on the old
last letter and two blanks. Avoidance tests the start and all displayed cells of later rows. -/
theorem last_cell_and_avoidance :
    (∀ n j : ℕ, n < j → r.row n j = r.blank) ∧
    (∀ n, r.row (n + 1) (n + 1) = r.step (some (r.row n n)) r.blank r.blank) ∧
    (r.Avoids ↔ r.start ∉ r.forbidden ∧
      ∀ n j : ℕ, j ≤ n + 1 → r.row (n + 1) j ∉ r.forbidden) := by
  have pad (n j : ℕ) (hj : n < j) : r.row n j = r.blank := by
    cases n with
    | zero => simp [row, Nat.ne_of_gt hj]
    | succ n => simp [row, Nat.not_le.mpr hj]
  refine ⟨pad, ?_, ?_⟩
  · intro n
    have hn := Nat.lt_succ_self n
    simp [row, pad n (n + 1) hn, pad n (n + 2) (Nat.lt_succ_of_lt hn)]
  · constructor
    · exact fun h ↦ ⟨h 0 0 (Nat.le_refl 0), fun n ↦ h (n + 1)⟩
    · rintro ⟨ha, hs⟩ (_ | n) j hj
      · obtain rfl := Nat.eq_zero_of_le_zero hj
        exact ha
      · exact hs n j hj

end TriangularRule

end Cslib.Automata
