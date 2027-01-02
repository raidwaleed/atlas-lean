/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.BooleanAlgebra.ExistingJoins
import Mathlib.Data.Finset.SDiff
import Mathlib.Order.Bounds.Basic

/-! # Tests for meets and existing joins -/

-- Both existence and the value of the join, with only a Boolean algebra instance.
example {α : Type*} [BooleanAlgebra α] {s : Set α} {b : α} (h : IsLUB s b) (a : α) :
    ∃ c, IsLUB ((a ⊓ ·) '' s) c ∧ a ⊓ b = c :=
  ⟨_, h.inf_left a, rfl⟩

example {α : Type*} [GeneralizedBooleanAlgebra α] (a : α) :
    IsLUB ((a ⊓ ·) '' (∅ : Set α)) ⊥ := by
  simpa only [inf_bot_eq] using isLUB_empty.inf_left a

-- Finite subsets of ℕ have no greatest element. The join need not contain `a`.
example (a x y : Finset ℕ) : IsLUB ((a ∩ ·) '' {x, y}) (a ∩ (x ∪ y)) :=
  isLUB_pair.inf_left a
