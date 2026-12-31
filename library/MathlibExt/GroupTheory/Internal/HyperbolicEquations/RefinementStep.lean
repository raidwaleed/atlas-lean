/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GuardedResolution

/-!
# Passing from one refinement at a time to arbitrary finite families
-/

@[expose] public section

open Set

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {F : Type*} [Group F] {K : Subgroup F} [K.Normal]
  {B C H : Set (Subgroup F)}

private theorem Refines.trans (h : Refines K B C) (h' : Refines K C H) : Refines K B H := by
  intro A ha
  obtain ⟨_, ⟨L, hl, g, rfl⟩, hA⟩ := h A ha
  obtain ⟨L', hl', hL⟩ := h' L hl
  exact ⟨_, conjugates_closed hl' g, hA.trans (Subgroup.map_mono hL)⟩

-- Compatibility of a marking with finite refinements of the given family.
def Allows (K : Subgroup F) [K.Normal] (Good : Set (Set (Subgroup F))) (H : Set (Subgroup F)) :
    Prop := ∀ B ∈ Good, ∃ C ∈ Good, Refines K C B ∧ Refines K C H

private theorem allows_finite {Good : Set (Set (Subgroup F))} (hn : Good.Nonempty)
    {d : Set (Set (Subgroup F))} (hf : d.Finite) (h : ∀ H ∈ d, Allows K Good H) :
    ∃ B ∈ Good, ∀ H ∈ d, Refines K B H := by
  induction d, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨B, hb⟩ := hn
    exact ⟨B, hb, by simp⟩
  | @insert H d _ hf ih =>
    obtain ⟨B, hb, hr⟩ := ih fun A ha => h A (mem_insert_of_mem _ ha)
    obtain ⟨C, hc, hB, hH⟩ := h H (mem_insert _ _) B hb
    refine ⟨C, hc, fun A ha => ?_⟩
    rcases mem_insert_iff.mp ha with rfl | hA
    · exact hH
    · exact hB.trans (hr A hA)

variable {κ : Type*} {K : Subgroup (FreeGroup κ)} [K.Normal]

-- Finite simultaneous refinements give the required refinement property.
theorem refinable_allows {Good : Set (Set (Subgroup (FreeGroup κ)))} (hn : Good.Nonempty)
    (hp : ∀ B ∈ Good, PresentationAlternative K B) : Refinable K {H | Allows K Good H} := by
  intro d hd hf
  obtain ⟨B, hb, h⟩ := allows_finite hn hf (fun _ h => hd h)
  exact ⟨B, hp B hb, h⟩

end MathlibExt.GroupTheory.Shortening.Internal
