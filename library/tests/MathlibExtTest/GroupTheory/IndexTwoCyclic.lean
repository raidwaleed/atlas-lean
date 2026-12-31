/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IndexTwoCyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion

open Subgroup IndexTwoCyclic

-- Includes the case of a trivial cyclic subgroup.
example {G : Type*} [Group G] [Finite G] (x : G) (hi : (zpowers x).index = 2)
    (k : ℕ) (hk : Nat.card (zpowers x) = 2 ^ k) : Group.IsNilpotent G := by
  by_contra hn
  exact (exists_odd_primary_inversion x hi hn).2 ⟨k, hk⟩

open QuaternionGroup

-- In the group of order twelve, the inverting witness has order four, not two.
example : QuotientData (zpowers (a 1 : QuaternionGroup 3)) (a 1) 3 := by
  have hi : (zpowers (a 1 : QuaternionGroup 3)).index = 2 := by
    have h := (zpowers (a 1 : QuaternionGroup 3)).index_mul_card
    rw [Nat.card_zpowers, orderOf_a_one, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
    omega
  apply (exists_dihedral_quotient _ hi).2 3 (by decide) (by decide)
  · rw [Nat.card_zpowers, orderOf_a_one]
    decide
  refine ⟨xa 0, ?_, -1, ?_, Int.ModEq.refl _⟩
  · intro h
    have hd := orderOf_dvd_of_mem_zpowers h
    rw [orderOf_xa, orderOf_a_one] at hd
    exact (by decide : ¬4 ∣ 2 * 3) hd
  · rw [zpow_neg_one, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    simp
