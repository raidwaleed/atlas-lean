/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.SiteRank

/-!
# Coverings by open families

If a family of opens covers a smooth scheme `X`, the maps to `X` whose image lies in a member of the
family form a Nisnevich covering sieve (`openFamily`, `openFamily_mem`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open MathlibExt.NisSource.AlgebraicGeometry.Scheme
open Restriction

variable {k : Type} [Field k] {X Y : SmoothScheme k} {ι : Type*}

/- The sieve of maps whose range is contained in a single member of an open family. -/
def openFamily (U : ι → X.scheme.left.Opens) : Sieve X where
  arrows _ f := ∃ i, Set.range f.left ⊆ U i
  downward_closed := by
    rintro Y Z f ⟨i, hi⟩ g
    exact ⟨i, by rintro _ ⟨x, rfl⟩; exact hi ⟨g.left x, rfl⟩⟩

theorem openFamily_eq (U : ι → X.scheme.left.Opens) :
    openFamily (X := X) U = Sieve.generate
      (Presieve.ofArrows _ (fun i => incl X (U i).ι)) := by
  apply le_antisymm
  · rintro Y f ⟨i, hi⟩
    obtain ⟨a, ha⟩ := factor_open f (incl X (U i).ι)
      (inferInstanceAs (IsOpenImmersion (U i).ι)) (by
        change _ ⊆ Set.range (U i).ι; rw [(U i).range_ι]; exact hi)
    exact ⟨_, a, _, .mk i, ha⟩
  · rintro Z _ ⟨Y, g, f, ⟨i⟩, rfl⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (U i).range_ι.le ⟨g.left x, rfl⟩

private theorem openFamily_pull (U : ι → X.scheme.left.Opens) (f : Y ⟶ X) :
    (openFamily (X := X) U).pullback f = openFamily (X := Y) (fun i => f.left ⁻¹ᵁ U i) := by
  ext Z g
  change (∃ i, Set.range (g ≫ f).left ⊆ U i) ↔ ∃ i, Set.range g.left ⊆ f.left ⁻¹ᵁ U i
  simp only [Set.range_subset_iff]
  rfl

/- For the forgetful functor, compatibility on smooth opens suffices for
compatibility against all scheme test objects, by using their intersections. -/
private theorem openFamily_sheaf (U : ι → X.scheme.left.Opens) (hc : ∀ x, ∃ i, x ∈ U i)
    (L : Sheaf MathlibExt.NisSource.AlgebraicGeometry.Scheme.nisnevichTopology (Type 1)) :
    Presieve.IsSheafFor (schemeFunctor.op ⋙ L.obj) (openFamily (X := X) U).arrows := by
  rw [openFamily_eq, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro s hs
  let f := fun i => (U i).ι
  have hcov : IsNisnevichCovering f := by
    refine ⟨fun i => inferInstanceAs (Etale (U i).ι), ?_⟩
    intro x
    obtain ⟨i, hi⟩ := hc x
    obtain ⟨z, hz⟩ : x ∈ Set.range (U i).ι := by rw [(U i).range_ι]; exact hi
    exact ⟨i, z, hz, inferInstanceAs (IsIso ((U i).ι.residueFieldMap z))⟩
  have hF := ((isSheaf_iff_isSheaf_of_type _ _).1 L.property).isSheafFor
    (Presieve.ofArrows _ f) (Precoverage.generate_mem_toGrothendieck
      (ofArrows_mem_nisnevichPrecoverage_iff.mpr hcov))
  rw [Presieve.isSheafFor_arrows_iff] at hF
  refine hF s ?_
  intro i j T gi gj h
  let a := pullback.fst (U i).ι (U j).ι
  let b := pullback.snd (U i).ι (U j).ι
  let e := a ≫ (U i).ι
  let W := asSmooth X e
  let p : W ⟶ asSmooth X (U i).ι := Over.homMk a (Category.assoc _ _ _).symm
  let q : W ⟶ asSmooth X (U j).ι := Over.homMk b (by
    change b ≫ (U j).ι ≫ X.scheme.hom = (a ≫ (U i).ι) ≫ X.scheme.hom
    rw [← Category.assoc, ← pullback.condition])
  have h₁ : p ≫ incl X (U i).ι = q ≫ incl X (U j).ι := Over.OverMorphism.ext pullback.condition
  have h₂ : L.obj.map a.op (s i) = L.obj.map b.op (s j) := hs i j W p q h₁
  let r := pullback.lift gi gj h
  have e₁ : r ≫ a = gi := pullback.lift_fst _ _ _
  have e₂ : r ≫ b = gj := pullback.lift_snd _ _ _
  rw [← e₁, ← e₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
    types_comp_apply, types_comp_apply, h₂]

theorem openFamily_mem (U : ι → X.scheme.left.Opens) (hc : ∀ x, ∃ i, x ∈ U i) :
    openFamily (X := X) U ∈ NisnevichTransferModels.nisnevichTopology X := by
  apply Sheaf.mem_finestTopology_of_forall_isSheafFor
  rintro _ ⟨L, rfl⟩ Y f
  rw [openFamily_pull]
  exact openFamily_sheaf (X := Y) _ (fun y => hc (f.left y)) L

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
