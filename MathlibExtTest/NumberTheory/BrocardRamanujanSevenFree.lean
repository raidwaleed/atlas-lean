/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BrocardRamanujanSevenFree
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.NumberTheory.BrocardRamanujanSevenFree` -/

namespace MathlibExtTest.BrocardRamanujanSevenFree

open MetaMathlibExt Nat

private theorem isPowerFree_seven_of_lt {y : ℕ} (hy0 : 0 < y) (hy : y < 128) :
    y.IsPowerFree 7 := by
  refine ⟨by decide, hy0, fun p hp hdvd => ?_⟩
  have h1 : 128 ≤ p ^ 7 := by
    calc
      128 = 2 ^ 7 := by decide
      _ ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
  have h2 : p ^ 7 ≤ y := Nat.le_of_dvd hy0 hdvd
  omega

-- Positive tests: each known solution satisfies the 7-free Brocard-Ramanujan condition,
-- and `brocardRamanujan_sevenFree_subset` places it in `{(4, 5), (5, 11), (7, 71)}`.
example : ((4, 5) : ℕ × ℕ) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) :=
  brocardRamanujan_sevenFree_subset ⟨by decide, Or.inl (isPowerFree_seven_of_lt (by decide)
    (by decide))⟩

example : ((5, 11) : ℕ × ℕ) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) :=
  brocardRamanujan_sevenFree_subset ⟨by decide, Or.inl (isPowerFree_seven_of_lt (by decide)
    (by decide))⟩

example : ((7, 71) : ℕ × ℕ) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) :=
  brocardRamanujan_sevenFree_subset ⟨by decide, Or.inr (isPowerFree_seven_of_lt (by decide)
    (by decide))⟩

-- Edge-case positive test: `64 = 2 ^ 6` is 7-free, while `128 = 2 ^ 7` is not 7-free.
example : (64 : ℕ).IsPowerFree 7 :=
  isPowerFree_seven_of_lt (by decide) (by decide)

example : ¬ (128 : ℕ).IsPowerFree 7 := by
  intro h
  exact h.not_dvd Nat.prime_two (by decide)

-- Negative tests: non-solutions fail the Brocard-Ramanujan equation even when neighbours
-- are 7-free, and `x = 0` is never a solution.
example : ((6, 26) : ℕ × ℕ) ∉
    {p : ℕ × ℕ | p.1 ! + 1 = p.2 ^ 2 ∧
      ((p.2 - 1).IsPowerFree 7 ∨ (p.2 + 1).IsPowerFree 7)} := by
  intro ⟨hsol, _⟩
  norm_num [Nat.factorial] at hsol

example : ((0, 1) : ℕ × ℕ) ∉
    {p : ℕ × ℕ | p.1 ! + 1 = p.2 ^ 2 ∧
      ((p.2 - 1).IsPowerFree 7 ∨ (p.2 + 1).IsPowerFree 7)} := by
  intro ⟨hsol, _⟩
  norm_num [Nat.factorial] at hsol

example (n : ℕ) : ((n, 0) : ℕ × ℕ) ∉
    {p : ℕ × ℕ | p.1 ! + 1 = p.2 ^ 2 ∧
      ((p.2 - 1).IsPowerFree 7 ∨ (p.2 + 1).IsPowerFree 7)} := by
  intro ⟨hsol, _⟩
  simp at hsol

end MathlibExtTest.BrocardRamanujanSevenFree
