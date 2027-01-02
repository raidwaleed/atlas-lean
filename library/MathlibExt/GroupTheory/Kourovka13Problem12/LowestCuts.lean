/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.LineSystem

/-!
# A cut of a line system depends only on the class of the cutting set
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

open EndAlg Filter

/- The lines separated by a set depend only on its class. -/
theorem cut_congr_of_lines {S : EdgeSystem.{u, v} G} (hS : S.IsLineSystem) {A B : Set G}
    (hA : AlmostInvariant A) (hB : AlmostInvariant B) (he : EndAlg.mk B hB = EndAlg.mk A hA) :
    S.cut A = S.cut B := by
  ext e
  obtain ⟨u, hu, h⟩ := hS e
  have hinj := injective_pow_iff_not_isOfFinOrder.mpr hu
  rw [mk_eq_mk] at he
  have hfin : (A \ B ∪ B \ A).Finite := he.2.union he.1
  have key {s : ℕ → G} (hs : Function.Injective s) : ∀ᶠ n in atTop, (s n ∈ A ↔ s n ∈ B) := by
    rw [← Nat.cofinite_eq_atTop]
    refine (hfin.preimage hs.injOn).subset fun n hn => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union,
      Set.mem_sdiff] at hn ⊢
    tauto
  have e₁ : A ∈ S.src e ↔ B ∈ S.src e := by
    rw [(h A hA).1, (h B hB).1]
    exact eventually_congr (key (s := fun n => (u ^ n)⁻¹) (inv_injective.comp hinj))
  have e₂ : A ∈ S.tgt e ↔ B ∈ S.tgt e := by
    rw [(h A hA).2, (h B hB).2]
    exact eventually_congr (key hinj)
  simp only [EdgeSystem.cut, Set.mem_ofPred_eq, e₁, e₂]

/- The size counting lines depends only on the class. -/
theorem size_eq_level_of_lines {S : EdgeSystem.{u, v} G} (hS : S.IsLineSystem)
    {A : Set G} (hA : AlmostInvariant A) : S.size A = S.level (EndAlg.mk A hA) := by
  obtain ⟨B, hB, he, hs⟩ := S.exists_level_eq (EndAlg.mk A hA)
  rw [← hs, EdgeSystem.size, EdgeSystem.size, cut_congr_of_lines hS hA hB he]

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
