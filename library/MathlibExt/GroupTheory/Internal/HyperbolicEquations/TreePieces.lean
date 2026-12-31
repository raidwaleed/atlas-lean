/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PieceClasses
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableArcs
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TransverseAction

/-!
# Equivariant indexing of the pieces of a tree and their junctions
-/

@[expose] public section

universe u v

open Set Metric MulAction
open scoped Pointwise

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G : Type v} [Group G] {T : Type u} [MulAction G T]

-- Index an invariant countable set equivariantly by a small type.
theorem exists_index {C : Set T} (hc : C.Countable) (hi : ∀ g : G, ∀ x ∈ C, g • x ∈ C) :
    ∃ (I : Type v) (_ : Countable I) (_ : MulAction G I) (f : I → T),
      Function.Injective f ∧ range f = C ∧ ∀ g : G, ∀ i, f (g • i) = g • f i := by
  have : Countable C := hc.to_subtype
  obtain ⟨_, h⟩ := Countable.exists_injective_nat C
  have : Small.{v} C := small_of_injective h
  let I := Shrink.{v} C
  let e : I ≃ C := (equivShrink C).symm
  let a : MulAction G C := {
    smul := fun g x => ⟨g • x.val, hi g x x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g k x.val) }
  let b : MulAction G I := e.mulAction G
  refine ⟨I, Countable.of_equiv C e.symm, b, fun i => (e i).val,
    Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  · intro g i
    exact congrArg Subtype.val (e.apply_symm_apply (g • e i))

-- Points shared by distinct members of the family.
private def junctions (C : Set (Set T)) : Set T :=
  {x | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ x ∈ A ∩ B}

private theorem junctions_countable {C : Set (Set T)} (hc : C.Countable)
    (htr : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Subsingleton) :
    (junctions C).Countable := by
  refine (hc.biUnion (t := fun A _ => ⋃ B ∈ C \ {A}, A ∩ B) (fun A ha =>
    (hc.mono sdiff_subset).biUnion fun B hb =>
      (htr A ha B hb.1 (Ne.symm hb.2)).countable)).mono ?_
  rintro x ⟨A, ha, B, hb, hne, hx⟩
  exact mem_iUnion₂.mpr ⟨A, ha, mem_iUnion₂.mpr ⟨B, ⟨hb, hne.symm⟩, hx⟩⟩

private theorem junctions_invariant {C : Set (Set T)} (hi : ∀ g : G, ∀ A ∈ C, g • A ∈ C) :
    ∀ g : G, ∀ x ∈ junctions C, g • x ∈ junctions C := by
  rintro g x ⟨A, ha, B, hb, hne, hx, hy⟩
  exact ⟨_, hi g A ha, _, hi g B hb, fun he => hne (MulAction.injective g he),
    smul_mem_smul_set hx, smul_mem_smul_set hy⟩

variable [MetricSpace T]

-- The arc is covered by a finite subfamily of the indicated sets.
def Joined (C : Set (Set T)) (x y : T) : Prop :=
  ∃ F ⊆ C, F.Finite ∧ ∀ z, dist x z + dist z y = dist x y → ∃ A ∈ F, z ∈ A

-- An invariant family of pieces with the stated coverage and stabilizer data.
structure TreePieces (G : Type v) [Group G] [MulAction G T] (D : Set T)
    (C : Set (Set T)) : Prop where
  countable : C.Countable
  invariant : ∀ g : G, ∀ A ∈ C, g • A ∈ C
  convex : ∀ A ∈ C, IsConvexSubtree A
  closed : ∀ A ∈ C, IsClosed A
  meets : ∀ A ∈ C, ∃ x ∈ D, x ∈ A
  transverse : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Subsingleton
  covers : ∀ a ∈ D, ∀ b ∈ D, Joined C a b
  -- The stabilizer of each piece acts in one of the three prescribed ways.
  kind : ∀ A ∈ C, PieceKind (stabilizer G A) T

-- In a tame isometric action, tree pieces of the minimal part give a countable equivariant cover
-- in which each piece index has the same stabilizer as some member of the original family.
theorem TreePieces.indexed [IsIsometricSMul G T] {D : Set T} {C : Set (Set T)}
    (h : TreePieces G D C) (hd : MinimalPart G D) (ht : Tame G T) :
    ∃ (I J : Type v) (_ : Countable I) (_ : Countable J) (_ : MulAction G I) (_ : MulAction G J)
      (Y : I → Set T) (r : J → T), Nonempty (EquivariantCover G D Y r) ∧
        ∀ i : I, ∃ A ∈ C, stabilizer G i = stabilizer G A := by
  obtain ⟨I, hI, aI, Y, hY, hC, he⟩ := exists_index h.countable h.invariant
  obtain ⟨J, hJ, aJ, r, hr, hj, hp⟩ := exists_index (junctions_countable h.countable h.transverse)
    (junctions_invariant h.invariant)
  have hmem (i : I) : Y i ∈ C := hC ▸ mem_range_self i
  have hb (i : I) : stabilizer G i = stabilizer G (Y i) := by
    ext g
    change g • i = i ↔ g • Y i = Y i
    rw [← he, hY.eq_iff]
  refine ⟨I, J, hI, hJ, aI, aJ, Y, r, ⟨?_⟩, fun i => ⟨_, hmem i, hb i⟩⟩
  refine { nonempty := ?_
           transverse := ?_
           convex := fun i => h.convex _ (hmem i)
           closed := fun i => h.closed _ (hmem i)
           intersects := fun i => h.meets _ (hmem i)
           marks := ?_
           injective := hr
           incident := ?_
           finite_on := ?_
           point := hp
           piece := ?_
           fixed := hd.fixed ht }
  · obtain ⟨x, hx⟩ := hd.1
    obtain ⟨F, hF, -, hf⟩ := h.covers x hx x hx
    obtain ⟨A, ha, -⟩ := hf x (by simp)
    obtain ⟨i, -⟩ : A ∈ range Y := hC.symm ▸ hF ha
    exact ⟨i⟩
  · exact fun i k hn _ hx hy _ hx' hy' =>
      h.transverse _ (hmem i) _ (hmem k) (hY.ne hn) ⟨hx, hy⟩ ⟨hx', hy'⟩
  · intro i k hn x hx hy
    rw [hj]; exact ⟨_, hmem i, _, hmem k, hY.ne hn, hx, hy⟩
  · intro j
    have hm : r j ∈ junctions C := hj ▸ mem_range_self j
    obtain ⟨A, ha, _, -, -, hx, -⟩ := hm
    rw [← hC] at ha
    obtain ⟨i, rfl⟩ := ha
    exact ⟨i, hx⟩
  · intro x hx y hy
    obtain ⟨F, hF, hf, hxy⟩ := h.covers x hx y hy
    refine ⟨Y ⁻¹' F, hf.preimage hY.injOn, ?_⟩
    intro z hz
    obtain ⟨A, ha, hm⟩ := hxy z hz
    obtain ⟨i, rfl⟩ : A ∈ range Y := hC.symm ▸ hF ha
    exact ⟨i, ha, hm⟩
  · intro g i x hx
    rw [he]; exact smul_mem_smul_set hx

-- A transverse decomposition of the minimal part gives a simplicial skeleton.
theorem TreePieces.skeleton [IsIsometricSMul G T] {D : Set T} {C : Set (Set T)}
    (h : TreePieces G D C) (hd : MinimalPart G D) (ht : Tame G T) : Skeleton G T := by
  obtain ⟨I, J, hI, hJ, aI, aJ, Y, r, ⟨hw⟩, he⟩ := h.indexed hd ht
  refine hw.skeleton ht.2.1 fun i => ?_
  obtain ⟨A, ha, hh⟩ := he i
  rw [hh]
  have : IsIsometricSMul (stabilizer G A) T :=
    ⟨fun g => Isometry.of_dist_eq fun a b => dist_smul (g : G) a b⟩
  exact (h.kind _ ha).basic ht.2.1

end MathlibExt.GroupTheory.Shortening.Internal
