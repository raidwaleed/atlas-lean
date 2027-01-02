/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Tower

/-! # The residual set and its translate -/

namespace MathlibExt.GroupTheory.PrefixPerm

example (a : Equiv.Perm ℕ) (ha : a ∈ groupV) (x : ℕ) (h : a (a x) ≠ x) :
    ∃ J, Patch J ∧ (J ∩ a '' J).Nonempty := by
  obtain ⟨_, J, t⟩ := tower ha (fun e ↦ h (Equiv.Perm.ext_iff.mp e x))
  obtain ⟨y, hy, hy'⟩ := t.overlap
  exact ⟨J, t.patch, a y, hy', y, hy, rfl⟩

example (a : Equiv.Perm ℕ) (U B J : Set ℕ) (t : Tower a U B J) (x : ℕ)
    (hx : x ∈ J) : a x ∉ U ∪ B := by
  rintro (h | h)
  · exact t.forward _ hx h
  rw [← t.middle] at h
  exact Set.disjoint_left.mp t.ju hx (by simpa using Set.mem_image_equiv.mp h)

end MathlibExt.GroupTheory.PrefixPerm
