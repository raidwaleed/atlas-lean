/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Charts

/-! # Exchange and gluing at the two halves of a cylinder -/

namespace MathlibExt.GroupTheory.PrefixPerm

example (u : List Bool) :
    ∃ a ∈ groupV, ∀ x, a (put u (Nat.bit false x)) = put u (Nat.bit true x) := by
  obtain ⟨a, ha, ht⟩ := chart_trade (put_inj (u ++ [false])) (put_inj (u ++ [true]))
    (table_put _) (table_put _) (by rw [put_append, put_append]; exact halves (put_inj u))
  rw [put_append, put_append] at ht
  exact ⟨a, ha, ht.left⟩

example (L : Subgroup (Equiv.Perm ℕ)) (U W : Set ℕ) (hu : Patch U) (hw : Patch W)
    (a : Full L U) (b : Full L W) (x : ℕ) (hx : x ∈ U ∩ W) (h : U ∪ W = Set.univ) :
    groupV ≤ L := by
  have k := a.glue b hu hw ⟨x, hx⟩
  rw [h] at k
  exact k.top

end MathlibExt.GroupTheory.PrefixPerm
