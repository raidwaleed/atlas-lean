/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Generation

/-! # A cover with coincident translates -/

namespace MathlibExt.GroupTheory.PrefixPerm

example (L : Subgroup (Equiv.Perm ℕ)) (h : L ≤ groupV)
    (U J : Set ℕ) (p : Patch U) (q : Patch J) (n : J.Nonempty) (c : U ∪ J = Set.univ)
    (k : Full L (U ∪ J)) : groupV ≤ L := by
  obtain ⟨x, hx⟩ := n
  apply cover_group h (L.one_mem) p q ⟨x, hx, hx⟩ _ k
  intro y
  have hy : y ∈ U ∪ J := by rw [c]; trivial
  exact hy.elim (fun hu ↦ .inr (.inr (.inr (.inl hu)))) Or.inl

example (a : Equiv.Perm ℕ) (ha : a ∈ groupV) (h : a * a ≠ 1) :
    ∃ b ∈ groupV, Subgroup.closure {a, b * a * b⁻¹} = groupV := by
  obtain ⟨b, hb, gen⟩ := generates ha h
  have le : Subgroup.closure {a, b * a * b⁻¹} ≤ groupV := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl | h')
    · exact ha
    rw [Set.mem_singleton_iff] at h'
    rw [h']
    exact groupV.mul_mem (groupV.mul_mem hb ha) (groupV.inv_mem hb)
  exact ⟨b, hb, le_antisymm le (gen _ le (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)))⟩

end MathlibExt.GroupTheory.PrefixPerm
