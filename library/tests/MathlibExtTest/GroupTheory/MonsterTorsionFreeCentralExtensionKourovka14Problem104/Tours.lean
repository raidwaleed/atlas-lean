/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Tours

/-! # Boundary cases for the two tours -/

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Sym" => Equiv.Perm ℕ

variable (g : ℕ → Sym)

example : payload g 6 = g 0 ∧ payload g 7 = g 0 := by
  simp [payload, mark]

example : payload g 1350 = g 224 ∧ payload g 1351 = g 224 ∧ payload g 1352 = 1 := by
  simp [payload, mark]

variable {s : ℕ → ℕ → ℕ} {c q r : Sym} {E J : Set ℕ} (h : Tour g s c q r E J)

include h in
example (x : ℕ) : (c ^ 5) (s 5 x) = s 5 x := h.short 5 (by decide) le_rfl x

include h in
example (x : ℕ) : ∃ j ≤ 2, (c ^ (1502 + j)) (s 6 x) = s 6 x :=
  h.long 6 (by decide) x

include h in
example (x : ℕ) (hx : x ∈ J) :
    (c ^ 2) x = x ∨ ∃ j ≤ 2, (c ^ (1502 + j)) x = x := h.exterior x (h.residual hx)

include h in
example (U : Set ℕ) (p : Sym)
    (cover : ∀ x ∉ U, x ∈ E ∨ ∃ i ≤ 1506, x ∈ Set.range (s i))
    (idle : ∀ x ∉ U, p x = x) (act : ∀ x ∈ U, c x = p x)
    (period : ∀ x ∈ U, (c ^ 1507) x = x) :
    ∃ m : ℕ, ∀ x, (c ^ m) (s 1 x) = s 5 x := by
  obtain ⟨m, hm, _⟩ := (h.extract U p cover idle act period).2
  exact ⟨m, fun x ↦ (hm _ ⟨1, le_rfl, by decide, x, rfl⟩).trans (h.one x)⟩

end MathlibExt.GroupTheory.PrefixPerm
