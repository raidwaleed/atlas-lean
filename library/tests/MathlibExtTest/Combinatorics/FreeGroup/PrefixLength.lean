/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FreeGroup.PrefixLength

/-! # Tests for counts of free words with prescribed prefix lengths -/

open MathlibExt

private noncomputable def count (d n : ℕ) (h : ℕ → ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin d × Bool //
    ∀ i ≤ n, (FreeGroup.mk ((List.ofFn w).take i)).toWord.length = h i}

-- The empty word is counted once, and no value after the end of a word is tested.
example : count 1 0 (fun i ↦ 5 * i) = 1 := by
  unfold count
  rw [words_with_reduced_prefix_lengths 1 0 _ le_rfl]
  decide

-- Heights 0, 1, 0, 1, 2: four choices, a forced cancellation, four again, then three.
example : count 2 4 (fun i ↦ if i < 2 then i else i - 2) = 48 := by
  unfold count
  rw [words_with_reduced_prefix_lengths 2 4 _ (by decide)]
  decide

-- A jump from one to three is impossible.
example : count 2 2 (fun i ↦ if i ≤ 1 then i else 3) = 0 := by
  unfold count
  rw [words_with_reduced_prefix_lengths 2 2 _ (by decide)]
  decide
