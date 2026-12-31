/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Slots

/-! # Endpoint tests for charted slots -/

namespace MathlibExt.GroupTheory.PrefixPerm

example (u : List Bool) : ∃ s, Row s 0 (Set.range (put u)) :=
  (partition 0 u).imp fun _ h ↦ h.1

example (u : List Bool) :
    ∃ p ∈ groupV, ∃ x ∈ Set.range (put u), p x ≠ x ∧ p (p x) = x := by
  obtain ⟨s, h, _⟩ := partition 1 u
  obtain ⟨p, hp, step, last, _⟩ := h.cycle
  refine ⟨p, hp, s 0 0, h.sub 0 (by decide) (Set.mem_range_self _), ?_, ?_⟩
  · rw [step _ (by decide)]
    exact Set.disjoint_range_iff.mp (h.dis 1 le_rfl 0 (by decide) (by decide)) 0 0
  · exact (congrArg p (step 0 (by decide) 0)).trans (last 0)

example (s : ℕ → ℕ ↪ ℕ) (U J : Set ℕ) (h : Row s 1506 U) (d : Disjoint U J)
    (p : Patch J) (n : J.Nonempty) :
    ∃ q ∈ groupV, (∃ x, q (s 1506 x) = s 1506 x) ∧ ∀ y ∈ J, q y ∈ Set.range (s 1506) := by
  obtain ⟨q, hq, e⟩ := h.encode d p n (fun _ ↦ 1) (fun _ ↦ groupV.one_mem) (fun _ _ ↦ rfl)
  exact ⟨q, hq, e.stay, e.enter⟩

end MathlibExt.GroupTheory.PrefixPerm
