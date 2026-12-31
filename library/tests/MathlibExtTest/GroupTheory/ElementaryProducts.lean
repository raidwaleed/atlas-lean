/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ElementaryProducts
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.TypeTags.Finite

/-! Elementary products with nontrivial factors and with both factors trivial. -/

open ElementaryProducts

-- The 2-group factor need not be cyclic.
example : atPrime 2 ((Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
    Multiplicative (ZMod 3)) := by
  refine ⟨Nat.prime_two, Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
    Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance, inferInstance,
    IsPGroup.iff_card.mpr ⟨2, ?_⟩, inferInstance, ?_, ⟨MulEquiv.refl _⟩⟩
  · simp [Nat.card_eq_fintype_card, ZMod.card, pow_two]
  · simp [Nat.card_eq_fintype_card, ZMod.card]

-- The trivial subgroup qualifies with exponent zero.
example : elementary (⊥ : Subgroup (Multiplicative (ZMod 6))) := by
  refine ⟨2, Nat.prime_two, ↥(⊥ : Subgroup (Multiplicative (ZMod 6))), Unit,
    inferInstance, inferInstance, inferInstance, inferInstance, IsPGroup.iff_card.mpr ⟨0, ?_⟩,
    inferInstance, ?_, ⟨MulEquiv.prodUnique.symm⟩⟩
  · rw [Subgroup.card_bot, pow_zero]
  · simp [Nat.card_eq_fintype_card]

example : ¬ atPrime 4 Unit := fun h => (by decide : ¬ Nat.Prime 4) h.1
