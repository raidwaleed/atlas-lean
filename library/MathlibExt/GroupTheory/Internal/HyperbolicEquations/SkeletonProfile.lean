/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PieceProfile
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreePieces

/-!
# Assembly on the incidence tree of a transverse covering
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Set MulAction Metric
open scoped Pointwise

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G I J : Type v} [Group G] {A : Subgroup G} {T : Type u} [MetricSpace T]
  [MulAction G T] [IsIsometricSMul G T] {D : Set T}

section Incidence

variable [MulAction A I] [MulAction A J] {Y : I → Set T} {r : J → T}

omit [IsIsometricSMul G T] in
private theorem right_elliptic (h : EquivariantCover A D Y r) (j : J) :
    vertex A (Sum.inr j : I ⊕ J) ∈ Elliptic G T := by
  refine ⟨r j, ?_⟩
  rintro _ ⟨g, hg, rfl⟩; exact h.right_vertex j ⟨g, hg⟩

private theorem left_good (ht : Tame G T) (hd : Detects G) (hc : SmallCommutators G)
    (i : I) (hi : PieceKind (stabilizer A i) T) :
    GoodPiece (vertex A (Sum.inl i : I ⊕ J)) T := by
  have he : stabilizer A (Sum.inl i : I ⊕ J) = stabilizer A i := by
    ext g
    exact ⟨fun h => Sum.inl.inj h, fun h => congrArg (Sum.inl (β := J)) h⟩
  rw [vertex, he]
  exact hi.good ht hd hc ((stabilizer A i).equivMapOfInjective A.subtype A.subtype_injective)
    (fun _ _ => rfl)

private theorem incidence_profile (ht : Tame G T) (hd : Detects G) (hc : SmallCommutators G)
    (ha : RelativeFG A) (h : EquivariantCover A D Y r)
    (hi : ∀ i : I, PieceKind (stabilizer A i) T) : FirstProfile A (Elliptic G T) := by
  have hl (i : I) : GoodPiece (vertex A (Sum.inl i : I ⊕ J)) T :=
    left_good ht hd hc i (hi i)
  have hr (j : J) := right_elliptic h j
  have he (x y : I ⊕ J) (hxy : (incidence Y r).Adj x y) :
      vertex A x ⊓ vertex A y ∈ Elliptic G T := by
    obtain ⟨t, hh⟩ := h.edges (show stabilizer A x ⊓ stabilizer A y ∈
      edgeStabilizers A (incidence Y r) from ⟨x, y, hxy, rfl⟩)
    rw [vertex, vertex, ← Subgroup.map_inf _ _ _ A.subtype_injective]
    refine ⟨t, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; exact hh hg
  have hfix (E : Subgroup G) (hf : E ∈ Elliptic G T) (hle : E ≤ A) :
      ∃ x : I ⊕ J, E ≤ vertex A x := by
    obtain ⟨x, hx⟩ := h.elliptics (elliptic_subgroupOf hf A)
    exact ⟨x, (Subgroup.map_subgroupOf_eq_of_le hle).ge.trans (Subgroup.map_mono hx)⟩
  have hfg (x y : I ⊕ J) (hxy : (incidence Y r).Adj x y) (E : Subgroup G)
      (hle : E ≤ vertex A x ⊓ vertex A y) : RelativeFG E := by
    obtain ⟨t, ht⟩ := he x y hxy
    have hh : E ∈ Elliptic G T := ⟨t, hle.trans ht⟩
    rcases x with i | j
    · exact (hl i).2 _ hh (hle.trans inf_le_left)
    · rcases y with i | k
      · exact (hl i).2 _ hh (hle.trans inf_le_right)
      · exact False.elim hxy
  have hT := h.tree ht.2.1
  have hcap := captures_skeleton ht hT h.adjacency he hfix
  have hni : ∀ g : A, ∀ x y, (incidence Y r).Adj x y → g • x = y → g • y ≠ x := by
    rintro g (i | j) (k | l) hxy he
    · exact False.elim hxy
    · exact False.elim (Sum.inl_ne_inr he)
    · exact False.elim (Sum.inr_ne_inl he)
    · exact False.elim hxy
  refine ⟨complete_of_action hd hcap ha hT h.adjacency hni (fun x y h => hfg x y h _ le_rfl)
    (fun _ h => elliptic_conj h) hfix ?_, fun hs => hereditary_of_action hd hcap hT
      h.adjacency hni hfg ?_⟩
  · rintro (i | j) hf
    · exact (hl i).1.1
    · exact complete_fixed (hr j) hf
  · rintro (i | j)
    · exact (hl i).1.2 hs
    · exact hereditary_fixed (hr j)

end Incidence

-- Suppose `G` satisfies `Detects` and `SmallCommutators` and acts tamely by isometries. A
-- relatively finitely generated subgroup with a `TreePieces` cover of its minimal part has a first
-- profile over `Elliptic G T`.
theorem TreePieces.profile (ht : Tame G T) (hd : Detects G) (hc : SmallCommutators G)
    (ha : RelativeFG A) (hD : MinimalPart A D) {C : Set (Set T)} (h : TreePieces A D C) :
    FirstProfile A (Elliptic G T) := by
  have : IsIsometricSMul A T := ⟨fun g => Isometry.of_dist_eq fun a b => dist_smul (g : G) a b⟩
  obtain ⟨I, J, _, _, aI, aJ, Y, r, ⟨hw⟩, he⟩ := h.indexed hD (ht.subgroup A)
  refine incidence_profile ht hd hc ha hw fun i => ?_
  obtain ⟨B, hb, hh⟩ := he i
  rw [hh]; exact h.kind _ hb

end MathlibExt.GroupTheory.Shortening.Internal
