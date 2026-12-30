/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.CoppersmithWinogradLaserMethod
import CSLibExt.Complexity.Algebraic.StothersDavieBound.Rating
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the laser method on powers of the Coppersmith–Winograd tensor
-/

set_option autoImplicit false

open Cslib.Complexity.Algebraic.LaserMethod

-- The power with no factor is the scalar `1`.
example (x y z : Fin 0 → Fin 7) : cwPow ℚ 5 (by decide) 0 x y z = 1 := by simp [cwPow]

-- A coefficient of a power is `1` only if every position is supported.
example : cwPow ℚ 5 (by decide) 2 ![0, 1] ![3, 0] ![3, 1] = 1 ∧
    cwPow ℚ 5 (by decide) 2 ![0, 1] ![3, 0] ![3, 2] = 0 := by
  simp (config := { decide := true }) [cwPow_five]

-- Copies with different numbers do not interact.
example : copies ℚ 2 1 1 1 (0, 0, 0) (0, 0, 0) (0, 0, 0) = 1 ∧
    copies ℚ 2 1 1 1 (0, 0, 0) (1, 0, 0) (0, 0, 0) = 0 := by
  simp [copies, Cslib.Complexity.Algebraic.MatrixMultiplicationExponent.matrixMultiplicationTensor]

-- Restrictions compose.
example {F A B C A' B' C' A'' B'' C'' : Type} {T : A → B → C → F} {S : A' → B' → C' → F}
    {R : A'' → B'' → C'' → F} (h : Restricts T S) (h' : Restricts S R) : Restricts T R := by
  obtain ⟨L, M, D, h⟩ := h
  obtain ⟨L', M', D', h'⟩ := h'
  exact ⟨L ∘ L', M ∘ M', D ∘ D', fun a b c => (h' a b c).trans (h _ _ _)⟩

-- The zero tensor restricts to nothing but zero.
example : ¬ Restricts (fun _ _ _ : Unit => (0 : ℚ)) (fun _ _ _ : Unit => (1 : ℚ)) := by
  rintro ⟨L, M, D, h⟩
  exact one_ne_zero (h () () ())

-- The labels must add up at every position, and a common sequence must be in the same factor.
example : Valid 2 ((![0, 1], ![1, 1], ![1, 0]) : Tri 2) ∧
    ¬ Valid 2 ((![0, 1], ![1, 1], ![1, 1]) : Tri 2) := by
  simp [Valid]

example : Shares ((![0], ![1], ![1]) : Tri 1) (![0], ![2], ![0]) ∧
    ¬ Shares ((![0], ![1], ![1]) : Tri 1) (![1], ![0], ![0]) := by
  simp [Shares]

-- One valid triple is an independent set by itself, so the selection keeps it.
example (N d : ℕ) (x : Tri N) (hx : Valid d x) :
    ∃ D ⊆ ({x} : Finset (Tri N)), 0 < D.card := by
  classical
  obtain ⟨D, hD, -, h⟩ := laser_matching_bound (d := d) {x} {x} subset_rfl
    (by simpa using hx) (by simp) 0 (by simp)
  refine ⟨D, hD, Nat.pos_of_ne_zero fun h0 => ?_⟩
  rw [h0, Finset.card_singleton] at h
  norm_num at h

-- A table with one group of two cells, of frequencies `1` and `2`. The cells have different first
-- labels and the same second label.
private def freq (_ : Unit) : Fin 2 → ℕ := ![1, 2]

private def entry (_ : Unit) : Fin 2 → ℕ × ℕ := ![(0, 5), (1, 5)]

example : board freq freq = 4 ∧ marginal entry freq Prod.fst () 0 = 1 ∧
    marginal entry freq Prod.snd () 0 = 3 := by
  simp [board, marginal, freq, entry]

-- Three slots for every unit of the scale, and none at scale `0`.
example : Len freq 2 = 6 ∧ Len freq 0 = 0 := by decide

-- Every dealt word has the same score.
example (n : ℕ) (π : Deck freq n) : score (deal π) = 4 ^ n :=
  (board_prod π freq).trans (by simp [board, freq])

-- A deck that sends the slot of the first cell to a slot of the second deals the second cell there.
example (π : Deck freq 1) (j : Fin (freq () 1 * 1)) (h : π () ⟨0, 0, by decide⟩ = ⟨1, j⟩) :
    deal π ⟨(), 0, 0, by decide⟩ = (1 : Fin 2) :=
  congrArg Sigma.fst h

-- Three slots are dealt in at least `3! / (1! 2!) = 3` ways.
example (N : ℕ) (hN : N = (Finset.univ.image fun π : Deck freq 1 =>
    ((readAt entry (deal π) Prod.fst, readAt entry (deal π) Prod.snd,
      readAt entry (deal π) Prod.fst) : Tri (Len freq 1))).card) : 3 ≤ N := by
  have h := target_card (row := entry) (w := freq) (x := Prod.fst) (y := Prod.snd) (z := Prod.fst)
    (by decide) 1
  rw [← hN] at h
  simp [freq, Nat.factorial] at h
  omega

-- The labels of a supported triple of coordinates add up to `2`.
example : ∀ a b c : Fin 7, Accept a b c → cwWeight a + cwWeight b + cwWeight c = 2 := by decide

example : ∀ a b : Fin 7, Accept 0 a b ↔ b = cwReverse a := by decide
