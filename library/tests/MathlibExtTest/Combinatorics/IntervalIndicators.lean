/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IntervalIndicators

/-! # Boundary cases for signed interval decompositions -/

open Finset MathlibExt

private def lengths (n : ℕ) (w : ℕ → ℤ) : Set ℕ :=
  {k | ∃ s t : Fin k → ℕ, ∃ ε : Fin k → ℤ,
    (∀ j, 1 ≤ s j ∧ s j ≤ t j ∧ t j ≤ n ∧ (ε j = 1 ∨ ε j = -1)) ∧
    ∀ i ∈ Icc 1 n, w i = ∑ j, if s j ≤ i ∧ i ≤ t j then ε j else 0}

/-- With no positions, arbitrary values past the padding have no effect. -/
example (w : ℕ → ℤ) (h₀ : w 0 = 0) (h₁ : w 1 = 0) : IsLeast (lengths 0 w) 0 := by
  obtain ⟨k, h, _, _, hz⟩ := minimum_signed_intervals_variation 0 w h₀ h₁
  exact hz (by simp) ▸ h

/-- A zero vector of any length needs no intervals. -/
example (n : ℕ) : IsLeast (lengths n (fun _ => 0)) 0 := by
  obtain ⟨k, h, _, _, hz⟩ := minimum_signed_intervals_variation n (fun _ => 0) rfl rfl
  exact hz (fun _ _ => rfl) ▸ h

/-- A single entry of either sign needs its absolute value in repeated singleton intervals. -/
example (a : ℤ) : IsLeast (lengths 1 (fun i => if i = 1 then a else 0)) a.natAbs := by
  obtain ⟨k, h, _, he, _⟩ := minimum_signed_intervals_variation 1
    (fun i => if i = 1 then a else 0) (by simp) (by simp)
  simp [sum_range_succ] at he
  exact (by omega : k = a.natAbs) ▸ h

/-- The plateau followed by a sign change in `(2, 2, -1)` costs exactly three terms. -/
example :
    IsLeast (lengths 3 (fun i => if i = 1 ∨ i = 2 then 2 else if i = 3 then -1 else 0)) 3 := by
  obtain ⟨k, h, hk, _, _⟩ := minimum_signed_intervals_variation 3
    (fun i => if i = 1 ∨ i = 2 then 2 else if i = 3 then -1 else 0) (by decide) (by decide)
  have h₃ : k = 3 := hk.trans (by decide)
  exact h₃ ▸ h
