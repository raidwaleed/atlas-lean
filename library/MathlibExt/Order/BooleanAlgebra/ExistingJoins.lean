/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Order.GaloisConnection.Basic

/-!
# Meets distribute over existing joins in a generalized Boolean algebra

`IsLUB.inf_left` says that meeting with a fixed element preserves every join that exists,
including the empty join. Neither a greatest element nor completeness is required.
-/

public section

/-- In a generalized Boolean algebra, let $b$ be the least upper bound of a subset $s$.
For every element $a$, the set $\{a \wedge x : x \in s\}$ has least upper bound $a \wedge b$.
This includes the empty set and requires neither a greatest element nor completeness.

Source: derived here from Mathlib's `sdiff_sdiff_right'` and `GaloisConnection.isLUB_l_image`.
-/
theorem IsLUB.inf_left {α : Type*} [GeneralizedBooleanAlgebra α] {s : Set α} {b : α}
    (h : IsLUB s b) (a : α) : IsLUB ((a ⊓ ·) '' s) (a ⊓ b) := by
  have heq : s.EqOn (a ⊓ ·) (· \ (b \ a)) := by
    intro x hx
    simp only [sdiff_sdiff_right', sdiff_eq_bot_iff.mpr (h.1 hx), bot_sup_eq, inf_comm]
  rw [heq.image_eq, inf_comm, ← sdiff_sdiff_right_self]
  exact gc_sdiff_sup.isLUB_l_image h
