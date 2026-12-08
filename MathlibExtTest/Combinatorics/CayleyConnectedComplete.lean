/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CayleyConnectedComplete
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

namespace MathlibExt.Combinatorics.CayleyConnectedCompleteTest

open MathlibExt.Combinatorics.CayleyConnectedWanted.Combinatorics

/-- Positive test on the cyclic group `Multiplicative (ZMod 5)` with generator `1`:
the Cayley graph is connected. -/
example :
    (SimpleGraph.mulCayley
      ({Multiplicative.ofAdd (1 : ZMod 5)} : Set (Multiplicative (ZMod 5)))).Connected := by
  rw [mulCayley_connected_iff_closure_eq_top, eq_top_iff]
  intro x _
  have h1 : Multiplicative.ofAdd (1 : ZMod 5) ∈
      Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod 5)} : Set (Multiplicative (ZMod 5))) :=
    Subgroup.subset_closure rfl
  have hpow := Subgroup.pow_mem _ h1 (Multiplicative.toAdd x).val
  have heq : (Multiplicative.ofAdd (1 : ZMod 5)) ^ (Multiplicative.toAdd x).val = x := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  exact heq ▸ hpow

/-- Positive test on the infinite cyclic group `Multiplicative ℤ` with generator `1`:
the Cayley graph is connected. -/
example :
    (SimpleGraph.mulCayley
      ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))).Connected := by
  rw [mulCayley_connected_iff_closure_eq_top, eq_top_iff]
  intro x _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
      Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
    Subgroup.subset_closure rfl
  have hzpow := Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)
  have heq : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) = x := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]
  exact heq ▸ hzpow

/-- Genuine negative boundary test: on `Multiplicative (ZMod 4)` with the nonempty non-generating
subset `{2}`, the Cayley graph is NOT connected. -/
example :
    ¬ (SimpleGraph.mulCayley
      ({Multiplicative.ofAdd (2 : ZMod 4)} : Set (Multiplicative (ZMod 4)))).Connected := by
  rw [mulCayley_connected_iff_closure_eq_top]
  intro htop
  have hsub : Subgroup.closure
      ({Multiplicative.ofAdd (2 : ZMod 4)} : Set (Multiplicative (ZMod 4))) ≤
      { carrier := {x | (Multiplicative.toAdd x) = 0 ∨ (Multiplicative.toAdd x) = 2}
        mul_mem' := by
          rintro a b (ha | ha) (hb | hb)
          · left; simp [ha, hb]
          · right; simp [ha, hb]
          · right; simp [ha, hb]
          · left; simp [ha, hb]; decide
        one_mem' := by simp
        inv_mem' := by
          rintro a (ha | ha)
          · left; simp [ha]
          · right; simp [ha]; decide } := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp
  have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈
      Subgroup.closure ({Multiplicative.ofAdd (2 : ZMod 4)} : Set (Multiplicative (ZMod 4))) := by
    rw [htop]
    trivial
  have hmem := hsub h1
  simp only [Subgroup.mem_mk] at hmem
  rcases hmem with h | h <;> exact absurd h (by decide)

end MathlibExt.Combinatorics.CayleyConnectedCompleteTest
