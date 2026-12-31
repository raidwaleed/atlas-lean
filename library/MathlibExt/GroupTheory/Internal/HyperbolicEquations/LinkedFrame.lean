/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GeometricResolution
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.InternalRelativeClass
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.RelativeMinimum

/-!
# Passing from presentations on enlarged alphabets to finite frames
-/

@[expose] public section

open Filter Set Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open Words StableKernel.Internal

variable {G Γ : Type*} [Group G] [Group Γ] {H : Set (Subgroup G)} {K : Subgroup G}

-- A finite presentation relative to a finite family of marked groups in the quotient. The
-- marked groups need not be finitely generated before projection.
def PresentedOver (K : Subgroup G) (H : Set (Subgroup G)) : Prop :=
  H.Finite ∧ ∃ R : Set (Words H), R.Finite ∧
    K.comap (Words.read H) = Subgroup.normalClosure (tables K H ∪ R)

private theorem small_lift [K.Normal] {A : Subgroup G}
    (hA : (A.map (QuotientGroup.mk' K)).FG) :
    ∃ B : Subgroup G, B.FG ∧ B.map (QuotientGroup.mk' K) = A.map (QuotientGroup.mk' K) := by
  let q := QuotientGroup.mk' K
  obtain ⟨S, hs, hf⟩ := (Subgroup.fg_iff _).mp hA
  have hle : S ⊆ q '' A := by
    change S ⊆ A.map (QuotientGroup.mk' K)
    rw [← hs]; exact Subgroup.subset_closure
  obtain ⟨D, -, hd, he⟩ := hf.exists_subset_finite_image_eq hle
  exact ⟨Subgroup.closure D, (Subgroup.fg_iff _).mpr ⟨D, rfl, hd⟩, by
    rw [MonoidHom.map_closure, he, hs]⟩

private theorem exists_relabel [K.Normal] (B : H → Subgroup G)
    (he : ∀ A : H, (B A).map (QuotientGroup.mk' K) = A.val.map (QuotientGroup.mk' K)) :
    ∃ p : Words H →* G, (∀ g : G, p (base H g) = g) ∧
      (∀ A : H, ∀ a : A.val, p (letter A a) ∈ B A) ∧
      (QuotientGroup.mk' K).comp p = (QuotientGroup.mk' K).comp (Words.read H) := by
  let q := QuotientGroup.mk' K
  have h (A : H) (a : A.val) : ∃ x ∈ B A, q x = q a := by
    change q a ∈ (B A).map (QuotientGroup.mk' K)
    rw [he]
    exact Subgroup.mem_map_of_mem q a.property
  choose x hx hq using h
  let p : Words H →* G := FreeGroup.lift (Sum.elim id fun z => x z.1 z.2)
  have hp (g : G) : p (base H g) = g := FreeGroup.lift_apply_of
  have hl (A : H) (a : A.val) : p (letter A a) = x A a := FreeGroup.lift_apply_of
  refine ⟨p, hp, fun A a => by rw [hl]; exact hx A a, FreeGroup.ext_hom _ _ ?_⟩
  rintro (g | ⟨A, a⟩)
  · change q (p (base H g)) = q (Words.read H (base H g))
    rw [read_base, hp]
  · change q (p (letter A a)) = q (Words.read H (letter A a))
    rw [read_letter, hl, hq]

-- If the marked groups of a finite relative presentation have finitely generated images in
-- the quotient by a normal subgroup, that subgroup has a frame of finitely many finitely generated
-- pieces with exactly those images.
theorem PresentedOver.frame [K.Normal] (h : PresentedOver K H)
    (hfg : ∀ A ∈ H, (A.map (QuotientGroup.mk' K)).FG) :
    ∃ B : Frame K, B.FinitePieces ∧ images K B.pieces = images K H := by
  obtain ⟨hf, R, hR, hr⟩ := h
  have : Finite H := hf.to_subtype
  choose B hB he using fun A : H => small_lift (hfg A A.property)
  obtain ⟨p, hp, hl, hq⟩ := exists_relabel B he
  have hm : ∀ w : Words H, Words.read H w ∈ K → p w ∈ K := by
    intro w hw
    rw [← QuotientGroup.eq_one_iff]
    exact (DFunLike.congr_fun hq w).trans ((QuotientGroup.eq_one_iff _).mpr hw)
  have hs : p '' R ⊆ K := by
    rintro _ ⟨w, hw, rfl⟩
    apply hm
    change w ∈ K.comap (Words.read H)
    rw [hr]
    exact Subgroup.subset_normalClosure (Or.inr hw)
  let D : Set G := p '' R ∪ ⋃ A ∈ range B, ((K ⊓ A : Subgroup G) : Set G)
  have ht : tables K H ∪ R ⊆ (Subgroup.normalClosure D).comap p := by
    rintro w ((⟨hw, hw'⟩ | ⟨A, hw, hw'⟩) | hw)
    · have hh : EqOn p (Words.read H) (range (base H)) := by
        rintro _ ⟨g, rfl⟩; rw [hp, read_base]
      rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.eqOn_closure hh hw, hw']
      exact Subgroup.one_mem _
    · have hle : Subgroup.closure (range (letter A)) ≤ (B A).comap p := by
        rw [Subgroup.closure_le]
        rintro _ ⟨a, rfl⟩; exact hl A a
      exact Subgroup.subset_normalClosure (Or.inr (mem_iUnion₂.mpr
        ⟨B A, mem_range_self A, hm _ hw', hle hw⟩))
    · exact Subgroup.subset_normalClosure (Or.inl ⟨w, hw, rfl⟩)
  have hle : K ≤ Subgroup.normalClosure D := by
    intro g hg
    have hw : base H g ∈ K.comap (Words.read H) := by rw [Subgroup.mem_comap, read_base]; exact hg
    rw [hr] at hw
    have h' : p (base H g) ∈ Subgroup.normalClosure D := Subgroup.normalClosure_le_normal ht hw
    rwa [hp] at h'
  refine ⟨⟨p '' R, hR.image _, hs, range B, hle⟩,
    ⟨finite_range B, by rintro _ ⟨A, rfl⟩; exact hB A⟩, ?_⟩
  change images K (range B) = images K H
  ext L
  constructor
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩; exact ⟨A.val, A.property, (he A).symm⟩
  · rintro ⟨A, hA, rfl⟩; exact ⟨_, mem_range_self ⟨A, hA⟩, he _⟩

-- The marked family in the structural criterion has a finite relative presentation and finitely
-- generated images if the quotient has no large abelian subgroup. Otherwise it has a linked
-- presentation and a marked subgroup with large abelian image.
def PresentationAlternative (K : Subgroup G) [K.Normal] (H : Set (Subgroup G)) : Prop :=
  ((¬ Large K) → PresentedOver K H ∧ ∀ A ∈ H, (A.map (QuotientGroup.mk' K)).FG) ∧
  (Large K → Nonempty (Linked K H) ∧ ∃ A ∈ H, LargeOn K A)

end MathlibExt.GroupTheory.Shortening.Internal
