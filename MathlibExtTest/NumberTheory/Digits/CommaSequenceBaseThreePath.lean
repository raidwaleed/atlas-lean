/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaSequenceBaseThreePath

/-! # Tests for `MathlibExt.NumberTheory.Digits.CommaSequenceBaseThreePath` -/

namespace MathlibExtTest.NumberTheory.Digits.CommaSequenceBaseThreePath

open MetaMathlibExt

-- Positive test: direct existence from `existsUnique_commaChild_path_base_three`.
example : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧ a (i + 1) = a i + 3 * (a i % 3) + y.val :=
  existsUnique_commaChild_path_base_three.exists

-- Positive test: uniqueness forces any two infinite base-3 comma-child paths from `1` to agree.
example (a b : ℕ → ℕ)
    (ha0 : a 0 = 1)
    (ha : ∀ i, ∃ y : Fin 3,
      IsCommaCandidate 3 (a i) y ∧ a (i + 1) = a i + 3 * (a i % 3) + y.val)
    (hb0 : b 0 = 1)
    (hb : ∀ i, ∃ y : Fin 3,
      IsCommaCandidate 3 (b i) y ∧ b (i + 1) = b i + 3 * (b i % 3) + y.val) :
    a = b :=
  existsUnique_commaChild_path_base_three.unique ⟨ha0, ha⟩ ⟨hb0, hb⟩

-- Positive test: extracting the unique path yields a valid first step `5` or `6`.
example : ∃ a : ℕ → ℕ, a 0 = 1 ∧ (a 1 = 5 ∨ a 1 = 6) := by
  obtain ⟨a, ⟨ha0, hstep⟩, _⟩ := existsUnique_commaChild_path_base_three
  obtain ⟨⟨y, hy⟩, hc, ha1⟩ := hstep 0
  rw [ha0] at hc ha1
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
  · exfalso
    have h0 : ¬ IsCommaCandidate 3 1 ⟨0, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h0 hc
  · rw [Nat.zero_add] at ha1
    dsimp only at ha1
    exact ⟨a, ha0, Or.inl (by omega)⟩
  · rw [Nat.zero_add] at ha1
    dsimp only at ha1
    exact ⟨a, ha0, Or.inr (by omega)⟩

-- Edge case: `1` locally has two candidates (`1` and `2`), and `0` is not a candidate.
example : ¬ IsCommaCandidate 3 1 ⟨0, by decide⟩ ∧
    IsCommaCandidate 3 1 ⟨1, by decide⟩ ∧ IsCommaCandidate 3 1 ⟨2, by decide⟩ := by
  unfold IsCommaCandidate commaMsd
  decide

-- Negative test: terminal value `4 = 3^2 - 5` has no base-3 comma-child path.
example : ¬ ∃ a : ℕ → ℕ, a 0 = 4 ∧
    ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧ a (i + 1) = a i + 3 * (a i % 3) + y.val := by
  rintro ⟨a, ha0, hstep⟩
  obtain ⟨⟨y, hy⟩, hc, _⟩ := hstep 0
  rw [ha0] at hc
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
  · have h : ¬ IsCommaCandidate 3 4 ⟨0, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h hc
  · have h : ¬ IsCommaCandidate 3 4 ⟨1, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h hc
  · have h : ¬ IsCommaCandidate 3 4 ⟨2, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h hc

-- Negative test: terminal value `22 = 3^3 - 5` admits no unique infinite path either.
example : ¬ ∃! a : ℕ → ℕ, a 0 = 22 ∧
    ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧ a (i + 1) = a i + 3 * (a i % 3) + y.val := by
  rintro ⟨a, ⟨ha0, hstep⟩, _⟩
  obtain ⟨⟨y, hy⟩, hc, _⟩ := hstep 0
  rw [ha0] at hc
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
  · have h : ¬ IsCommaCandidate 3 22 ⟨0, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h hc
  · have h : ¬ IsCommaCandidate 3 22 ⟨1, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h hc
  · have h : ¬ IsCommaCandidate 3 22 ⟨2, by decide⟩ := by
      unfold IsCommaCandidate commaMsd
      decide
    exact h hc

end MathlibExtTest.NumberTheory.Digits.CommaSequenceBaseThreePath
