/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.NisLocal
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.LevelwiseCover
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.SiteTest

/-!
# The exact square of a covering square of pointed spaces

Two pointed subspaces that cover a pointed space Nisnevich locally give an exact square of reduced
complexes in the derived category.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels EffectiveMotivicComplexModels
open MathlibExt.AlgebraicGeometry.MotivicRealizationComparisons (reducedSimplicialFunctor)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cylinder.nis_preservesSheafification

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (F : ReducedFreeNisSystem k) {X₀ X₁ X₂ X₃ : PointedSpaces (k := k)} {a₁ : X₀ ⟶ X₁}
  {a₂ : X₀ ⟶ X₂} {b₁ : X₁ ⟶ X₃} {b₂ : X₂ ⟶ X₃}

/- The sheaf sequence is short exact in each simplicial degree. -/
theorem level_shortExact (h : IntersectionSquare a₁ a₂ b₁ b₂) (hc : LocallyCovered b₁ b₂)
    (n : SimplexCategoryᵒᵖ) :
    (sequence (((reducedSimplicialFunctor F).map a₁).app n)
        (((reducedSimplicialFunctor F).map a₂).app n)
      (((reducedSimplicialFunctor F).map b₁).app n) (((reducedSimplicialFunctor F).map b₂).app n)
      (congrArg (fun f => NatTrans.app f n)
        (image_comm a₁ a₂ b₁ b₂ (reducedSimplicialFunctor F) h.comm))).ShortExact := by
  have w : (F.functor.map a₁).app n ≫ (F.functor.map b₁).app n =
      (F.functor.map a₂).app n ≫ (F.functor.map b₂).app n :=
    congrArg (fun f => NatTrans.app f n) (image_comm a₁ a₂ b₁ b₂ F.functor h.comm)
  let H := presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  let S := sequence ((F.functor.map a₁).app n) ((F.functor.map a₂).app n)
    ((F.functor.map b₁).app n) ((F.functor.map b₂).app n) w
  refine (sequence_map_shortExact_iff _ _ _ _ H w _).mp ?_
  have hm : Mono S.f := presheaf_mono F n h w
  have he : S.Exact := presheaf_exact F n h w
  have hs := desc_locallySurjective F n hc
  have : Mono (S.map H).f := inferInstanceAs (Mono (H.map S.f))
  have : Epi (S.map H).g := by
    have : Sheaf.IsLocallySurjective (H.map S.g) :=
      (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).mpr hs
    exact Sheaf.epi_of_isLocallySurjective (H.map S.g)
  exact ShortComplex.ShortExact.mk (he.map H)

/- Two subspaces covering a pointed space give an exact square of reduced complexes. -/
def coveringSquare (h : IntersectionSquare a₁ a₂ b₁ b₂) (hc : LocallyCovered b₁ b₂) :
    Square (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₀))
      (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₁))
      (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₂))
      (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₃)) :=
  squareOfLevels F a₁ a₂ b₁ b₂ h.comm (level_shortExact F h hc)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
