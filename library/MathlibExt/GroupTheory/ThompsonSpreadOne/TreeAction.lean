/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.LineAction
public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreePairs

/-!
# The two-generator presentation acts by ordered tree pairs

The choice of the inverses of the root and right rotations matches the convention of the
presentation. The image consists of all ordered tree pairs.
-/

@[expose] public noncomputable section

namespace ThompsonSpreadOne

open ThompsonV ThompsonV.Cantor CannonFloydParry

private abbrev a := modelGens.x0
private abbrev b := modelGens.x1

private theorem base₂ : Commute (a⁻¹ * b) (modelGens.x 2) :=
  modelGens_baseRels _ (List.Mem.head _)

private theorem base₃ : Commute (a⁻¹ * b) (modelGens.x 3) :=
  modelGens_baseRels _ (List.Mem.tail _ (List.Mem.head _))

/-- The representation of the two-generator presentation by binary prefix substitutions. -/
def treeAction : ThompsonGroupF →* Equiv.Perm Cantor := liftPair modelGens.x0⁻¹ modelGens.x1⁻¹ (by
  simpa [a, b, Gens.x, Gens.shiftSeq, mul_assoc] using base₂.inv_right) (by
  simpa [a, b, Gens.x, Gens.shiftSeq, pow_two, mul_assoc] using base₃.inv_right)

/-- All ordered tree pairs occur in the image of the presentation. -/
theorem range_treeAction : treeAction.range = treeGroup := by
  rw [treeGroup_eq_closure]
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    let K := Subgroup.closure ({x0, iota [true] x0} : Set (Equiv.Perm Cantor))
    change g ∈ K.comap treeAction
    apply PresentedGroup.generated_by _ _ _ g
    intro i
    change treeAction (PresentedGroup.of i) ∈ K
    simp only [treeAction, liftPair_of]
    split
    · exact K.inv_mem (Subgroup.subset_closure (Set.mem_insert ..))
    · exact K.inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · apply (Subgroup.closure_le _).2
    refine Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_)
    · exact ⟨(PresentedGroup.of 0)⁻¹, by simp [treeAction, liftPair_of, modelGens]⟩
    · exact ⟨(PresentedGroup.of 1)⁻¹, by simp [treeAction, liftPair_of, modelGens]⟩

end ThompsonSpreadOne
