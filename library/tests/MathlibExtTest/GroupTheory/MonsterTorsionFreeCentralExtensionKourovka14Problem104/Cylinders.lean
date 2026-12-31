/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Cylinders

/-! # Low bits, separation, and disconnected chart images -/

namespace MathlibExt.GroupTheory.PrefixPerm

example (t : ℕ) : put [false, true] t = 4 * t + 2 := by
  simp [put]
  omega

example : 0 ∈ Set.range (put [false, false]) ∧ 2 ∉ Set.range (put [false, false]) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  simp [put] at hx
  omega

example : ∃ e : ℕ ↪ ℕ, Table e ∧
    Set.range e = Set.range (put [true]) ∪ Set.range (put [false, false]) :=
  ((patch_put _).union (patch_put _)).chart ⟨1, .inl ⟨0, rfl⟩⟩

end MathlibExt.GroupTheory.PrefixPerm
