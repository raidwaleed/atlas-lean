/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PresentationLift
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.RefinementStep

/-!
# Assembly over families of subgroups in a quotient
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set
open scoped commutatorElement

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx Presentation
open Subgroup (map_comap_eq_self_of_surjective)
open QuotientGroup (mk'_surjective)

variable {F : Type*} [Group F] {K : Subgroup F} [K.Normal]
  {G : Type*} [Group G] {M : Set (Subgroup (F ⧸ K))}

-- Preimages of a family of subgroups under the quotient map.
def pullMarks (K : Subgroup F) [K.Normal] (M : Set (Subgroup (F ⧸ K))) : Set (Subgroup F) :=
  (fun A : Subgroup (F ⧸ K) => A.comap (QuotientGroup.mk' K)) '' M

-- The images of the pulled-back marks are exactly the original family.
theorem images_pull (M : Set (Subgroup (F ⧸ K))) : images K (pullMarks K M) = M := by
  ext A
  constructor
  · rintro ⟨_, ⟨B, hb, rfl⟩, rfl⟩
    simpa only [map_comap_eq_self_of_surjective (mk'_surjective K)] using hb
  · exact fun h => ⟨_, ⟨A, h, rfl⟩, map_comap_eq_self_of_surjective (mk'_surjective K) _⟩

private theorem pull_inj (M : Set (Subgroup (F ⧸ K))) :
    InjOn (fun A : Subgroup F => A.map (QuotientGroup.mk' K)) (pullMarks K M) := by
  rintro _ ⟨A, -, rfl⟩ _ ⟨B, -, rfl⟩ h
  dsimp only at h
  simp only [map_comap_eq_self_of_surjective (mk'_surjective K)] at h
  rw [h]

private theorem largeOn_pull {A : Subgroup (F ⧸ K)} (ha : Approx.IsAbelian A) (hn : ¬ A.FG) :
    LargeOn K (A.comap (QuotientGroup.mk' K)) := by
  rw [largeOn_iff_map, map_comap_eq_self_of_surjective (mk'_surjective K)]
  refine ⟨fun x hx y hy => (QuotientGroup.eq_one_iff _).mp ?_, hn⟩
  change QuotientGroup.mk' K ⁅x, y⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact ha _ hx _ hy

private theorem small_iff_not_large : SmallAbelian (F ⧸ K) ↔ ¬ Large K := by
  constructor
  · intro h
    have h' := not_large_of_ker h (QuotientGroup.mk' K)
    rwa [QuotientGroup.ker_mk'] at h'
  · intro h A ha
    by_contra hn
    exact h ⟨_, largeOn_pull ha hn⟩

private theorem _root_.MathlibExt.GroupTheory.TreeAction.Internal.Assembles.stage
    [Group.FG F] (h : Assembles M) (hf : M.Finite) :
    ∃ s : Stage K (pullMarks K M), K.comap (Words.read _) ≤ kernel s :=
  exists_stage (hf.image _) (by rwa [images_pull]) (pull_inj M)

-- Assembly over finitely many marks provides a supported presentation.
theorem _root_.MathlibExt.GroupTheory.TreeAction.Internal.Assembles.supported
    [Group.FG F] (h : Assembles M) (hf : M.Finite) :
    Supported K (pullMarks K M) := by
  obtain ⟨s, hs⟩ := h.stage hf
  exact supported_of_stage hs

-- A finite assembling family with the required generation properties.
structure BasisFamily (M : Set (Subgroup G)) : Prop where
  finite : M.Finite
  assembly : Assembles M
  small : SmallAbelian G → ∀ A ∈ M, A.FG
  large : ¬ SmallAbelian G → ∃ A ∈ M, Approx.IsAbelian A ∧ ¬ A.FG

-- A basis family satisfies the two presentation requirements.
theorem BasisFamily.alternative [Group.FG F] (h : BasisFamily M) :
    PresentationAlternative K (pullMarks K M) := by
  obtain ⟨s, hs⟩ := h.assembly.stage h.finite
  constructor
  · intro hl
    have hsmall := small_iff_not_large.mpr hl
    refine ⟨presented_of_stage hs (h.finite.image _) (fun E ht => ht.2.1 (hsmall E ht.1)), ?_⟩
    rintro _ ⟨A, ha, rfl⟩
    rw [map_comap_eq_self_of_surjective (mk'_surjective K)]; exact h.small hsmall A ha
  · intro hl
    obtain ⟨A, ha, hc, hn⟩ := h.large fun h => small_iff_not_large.mp h hl
    obtain ⟨D, -⟩ := supported_of_stage hs
    exact ⟨⟨D⟩, _, ⟨A, ha, rfl⟩, largeOn_pull hc hn⟩

-- Each mark is contained in an old mark up to conjugacy.
def Below (M N : Set (Subgroup G)) : Prop :=
  ∀ A ∈ M, ∃ B ∈ Conjugates N, A ≤ B

-- Compare refinement of pulled-back families with inclusion up to conjugacy.
theorem refines_pull {N : Set (Subgroup (F ⧸ K))} :
    Refines K (pullMarks K M) (pullMarks K N) ↔ Below M N := by
  unfold Refines
  rw [images_pull, images_pull]; rfl

end MathlibExt.GroupTheory.Shortening.Internal
