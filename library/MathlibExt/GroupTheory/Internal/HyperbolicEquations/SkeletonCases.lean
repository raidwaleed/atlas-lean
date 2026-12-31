/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GeometricResolution

/-!
# Reductions for the skeleton of an action
-/

@[expose] public section

universe u v

open Set Metric MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

open Metric.TreeAction.Internal

variable {G : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]

-- An action with a global fixed point admits a skeleton.
theorem skeleton_of_fixed {x : T} (hx : ∀ g : G, g • x = x) : Skeleton G T := by
  let a : MulAction G PUnit.{v+1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine ⟨PUnit.{v+1}, inferInstance, a, ⊥, SimpleGraph.IsTree.of_subsingleton,
    fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h, ?_, ?_, fun _ => ?_⟩
  · rintro _ ⟨_, _, h, -⟩; exact False.elim h
  · exact fun _ _ => ⟨PUnit.unit, fun _ _ => Subsingleton.elim _ _⟩
  · exact Or.inl ⟨x, fun g => hx g⟩

variable [IsIsometricSMul G T]

private theorem exists_hyperbolic_of_no_fixed [Group.FG G] (hT : Tame G T)
    (hn : ¬ ∃ t : T, ∀ g : G, g • t = t) : ∃ g : G, ∀ t : T, g • t ≠ t := by
  classical
  by_contra! h
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let I := insert 1 S
  have : Finite I := (hf.insert 1).to_subtype
  have : Nonempty I := ⟨⟨1, mem_insert _ _⟩⟩
  obtain ⟨t, ht⟩ := hT.2.1.2.exists_forall_fixed hT.2.1.1 (fun i : I => (i : G))
    (fun i => h i) (fun i j => h (i.val * j.val))
  apply hn
  have hle : Subgroup.closure S ≤ stabilizer G t := (Subgroup.closure_le _).mpr
    fun g hg => ht ⟨g, mem_insert_of_mem 1 hg⟩
  rw [hs] at hle
  exact ⟨t, fun g => hle (Subgroup.mem_top g)⟩

omit [IsIsometricSMul G T] in
-- The pointwise stabilizer of a nondegenerate tripod is finite.
theorem Tame.finite_tripod (h : Tame G T) {a b c z : T}
    (hab : gromovProduct z a b = 0) (hbc : gromovProduct z b c = 0)
    (hac : gromovProduct z a c = 0) (ha : 0 < dist z a) (hb : 0 < dist z b) (hc : 0 < dist z c) :
    Finite (arc G a b ⊓ stabilizer G c : Subgroup G) := by
  obtain ⟨-, -, _, _, hctrl⟩ := h
  refine (Set.Finite.subset (finite_of_encard_le_coe
    (hctrl.tripod a b c z hab hbc hac ha hb hc)) ?_).to_subtype
  exact fun _ hg => ⟨hg.1.1, hg.1.2, hg.2⟩

omit [IsIsometricSMul G T] in
-- A minimal invariant nonempty convex part of the tree.
def MinimalPart (G : Type*) [Group G] (Y : Set T) [MulAction G T] : Prop :=
  Y.Nonempty ∧ IsConvexSubtree Y ∧ (∀ g : G, ∀ t ∈ Y, g • t ∈ Y) ∧
    ∀ C : Set T, C.Nonempty → IsConvexSubtree C → (∀ g : G, ∀ t ∈ C, g • t ∈ C) → Y ⊆ C

-- A finitely generated group acting tamely by isometries without a global fixed point has a
-- nontrivial minimal part.
theorem Tame.minimal_part [Group.FG G] (h : Tame G T)
    (hn : ¬ ∃ t : T, ∀ g : G, g • t = t) :
      ∃ Y : Set T, MinimalPart G Y ∧ ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b := by
  have : Nonempty T := h.1
  obtain ⟨g, hg⟩ := exists_hyperbolic_of_no_fixed h hn
  let Y := ⋂₀ {C : Set T | C.Nonempty ∧ IsConvexSubtree C ∧ ∀ g : G, ∀ t ∈ C, g • t ∈ C}
  obtain ⟨hne, hcv, hinv⟩ := h.2.1.exists_minimal_subtree hg
  obtain ⟨a, ha⟩ := hne
  exact ⟨Y, ⟨⟨a, ha⟩, hcv, hinv, fun C h₁ h₂ h₃ => Set.sInter_subset_of_mem ⟨h₁, h₂, h₃⟩⟩,
    a, ha, g • a, hinv g a ha, (hg a).symm⟩

end MathlibExt.GroupTheory.Shortening.Internal
