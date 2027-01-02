/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StronglyChordalSeparatingSets

/-! # Tests for the separating-set criterion for strong chordality -/

namespace CSLibExtTest.Complexity.NPComplete.StronglyChordalSeparatingSets

open MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath
open _root_.SimpleGraph

example {V : Type*} : IsStronglyChordal (⊤ : SimpleGraph V) := by
  apply (isStronglyChordal_iff_separating_sets _).mpr
  intro _ a b c _ _
  refine ⟨fun _ => True, fun _ => True, trivial, fun x y => ⟨by simp, by simp, ?_⟩⟩
  intro _ _
  exact eq_or_ne a x

-- A four-cycle fails the ordinary chordality condition, despite having no six-cycle.
example : ¬IsStronglyChordal (cycleGraph 4) := fun h => h.1 4 le_rfl .rfl

-- A six-cycle with the three even vertices joined pairwise. None of the three added
-- edges has odd span. A row for 0, 5, 4 forces 3 into the odd set, but 0 misses 3.
private def sun : SimpleGraph (Fin 6) where
  Adj i j := (cycleGraph 6).Adj i j ∨ i ≠ j ∧ i.val % 2 = 0 ∧ j.val % 2 = 0
  symm := ⟨by
    rintro i j (h | ⟨h, hi, hj⟩)
    · exact .inl h.symm
    · exact .inr ⟨h.symm, hj, hi⟩⟩
  loopless := ⟨by simp⟩

example : ¬IsStronglyChordal sun := by
  intro h
  obtain ⟨S, T, hs, step⟩ := (isStronglyChordal_iff_separating_sets sun).mp h 0 5 4
    (by unfold sun; decide) (by unfold sun; decide)
  have h₁ := (step 0 1).1 hs (.inl rfl) (by unfold sun; decide)
  have h₂ := (step 1 2).2.1 h₁ (by unfold sun; decide) (by unfold sun; decide)
  have h₃ := (step 2 3).1 h₂ (.inr (by unfold sun; decide)) (by unfold sun; decide)
  have hn : ¬((0 : Fin 6) = 3 ∨ sun.Adj 0 3) := by unfold sun; decide
  exact hn ((step 3 3).2.2 (.inl h₃) (by unfold sun; decide))

end CSLibExtTest.Complexity.NPComplete.StronglyChordalSeparatingSets
