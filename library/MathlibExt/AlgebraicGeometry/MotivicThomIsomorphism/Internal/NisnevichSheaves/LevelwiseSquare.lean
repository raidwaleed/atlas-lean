/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicRealizationComparisons
public import MathlibExt.Algebra.Homology.Embedding.ExtendExact
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.SquareOfShortExact
public import MathlibExt.AlgebraicGeometry.ReducedMotivicCohomologyModels

/-!
# Exact squares of reduced complexes, checked in each simplicial degree

A commutative square of pointed spaces gives an exact square of reduced complexes in the derived
category as soon as the sheaves of reduced free modules form a short exact sequence in each
simplicial degree.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels EffectiveMotivicComplexModels
open MathlibExt.AlgebraicGeometry.MotivicRealizationComparisons (reducedSimplicialFunctor)

section Transport
variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]
  {K₀ K₁ K₂ K₃ : D} (f₁ : K₀ ⟶ K₁) (f₂ : K₀ ⟶ K₂) (g₁ : K₁ ⟶ K₃) (g₂ : K₂ ⟶ K₃)

lemma sequence_zero (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    biprod.lift f₁ (-f₂) ≫ biprod.desc g₁ g₂ = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, w, add_neg_cancel]

/- The sequence `K₀ → K₁ ⊞ K₂ → K₃` of a commutative square. -/
abbrev sequence (w : f₁ ≫ g₁ = f₂ ≫ g₂) : ShortComplex D :=
  ShortComplex.mk _ _ (sequence_zero f₁ f₂ g₁ g₂ w)

/- The image of the sequence is the sequence of the image. -/
def sequenceMapIso (H : D ⥤ E) [H.Additive] (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (w' : H.map f₁ ≫ H.map g₁ = H.map f₂ ≫ H.map g₂) :
    (sequence f₁ f₂ g₁ g₂ w).map H ≅ sequence (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂) w' := by
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  refine ShortComplex.isoMk (Iso.refl _) (H.mapBiprod K₁ K₂) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ biprod.lift (H.map f₁) (-H.map f₂) =
      H.map (biprod.lift f₁ (-f₂)) ≫ (H.mapBiprod K₁ K₂).hom
    rw [Category.id_comp, ← Functor.map_neg, ← Iso.comp_inv_eq, biprod.lift_mapBiprod]
  · change (H.mapBiprod K₁ K₂).hom ≫ biprod.desc (H.map g₁) (H.map g₂) =
      H.map (biprod.desc g₁ g₂) ≫ 𝟙 _
    rw [Category.comp_id, biprod.mapBiprod_hom_desc]

/- Exactness of the image of the sequence is exactness of the sequence of the image. -/
theorem sequence_map_shortExact_iff (H : D ⥤ E) [H.Additive] (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (w' : H.map f₁ ≫ H.map g₁ = H.map f₂ ≫ H.map g₂) :
    ((sequence f₁ f₂ g₁ g₂ w).map H).ShortExact ↔
      (sequence (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂) w').ShortExact :=
  ShortComplex.shortExact_iff_of_iso (sequenceMapIso f₁ f₂ g₁ g₂ H w w')

end Transport

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (F : ReducedFreeNisSystem k)

attribute [local instance] HasDerivedCategory.standard

variable {X₀ X₁ X₂ X₃ : PointedSpaces (k := k)} (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂)
  (b₁ : X₁ ⟶ X₃) (b₂ : X₂ ⟶ X₃) (w : a₁ ≫ b₁ = a₂ ≫ b₂)

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
lemma image_comm {D : Type*} [Category* D] (H : PointedSpaces (k := k) ⥤ D)
    (w : a₁ ≫ b₁ = a₂ ≫ b₂) :
    H.map a₁ ≫ H.map b₁ = H.map a₂ ≫ H.map b₂ := by
  rw [← H.map_comp, w, H.map_comp]

/- Exactness in each simplicial degree gives a short exact sequence of reduced complexes. -/
theorem complexes_shortExact
    (h : ∀ n : SimplexCategoryᵒᵖ, (sequence (((reducedSimplicialFunctor F).map a₁).app n)
      (((reducedSimplicialFunctor F).map a₂).app n) (((reducedSimplicialFunctor F).map b₁).app n)
      (((reducedSimplicialFunctor F).map b₂).app n)
      (congrArg (fun f =>
          NatTrans.app f n) (image_comm a₁ a₂ b₁ b₂ (reducedSimplicialFunctor F) w))).ShortExact) :
    (sequence ((reducedComplexFunctor F).map a₁) ((reducedComplexFunctor F).map a₂)
      ((reducedComplexFunctor F).map b₁) ((reducedComplexFunctor F).map b₂)
      (image_comm a₁ a₂ b₁ b₂ (reducedComplexFunctor F) w)).ShortExact := by
  let S := sequence ((reducedSimplicialFunctor F).map a₁) ((reducedSimplicialFunctor F).map a₂)
    ((reducedSimplicialFunctor F).map b₁) ((reducedSimplicialFunctor F).map b₂)
    (image_comm a₁ a₂ b₁ b₂ (reducedSimplicialFunctor F) w)
  have h₀ : ∀ n : SimplexCategoryᵒᵖ, (S.map ((evaluation _ _).obj n)).ShortExact := fun n =>
    (sequence_map_shortExact_iff _ _ _ _ ((evaluation _ (NisModules (k := k))).obj n) _ _).mpr (h n)
  have h₁ := (sequence_map_shortExact_iff _ _ _ _
    (AlgebraicTopology.normalizedMooreComplex (NisModules (k := k))) _
      (image_comm a₁ a₂ b₁ b₂
        (reducedSimplicialFunctor F ⋙ AlgebraicTopology.normalizedMooreComplex _) w)).mp
        (moore_shortExact S h₀)
  exact (sequence_map_shortExact_iff _ _ _ _ (negativeEmbedding.extendFunctor (NisModules (k := k)))
    _ (image_comm a₁ a₂ b₁ b₂ (reducedComplexFunctor F) w)).mp
      (ShortComplex.ShortExact.map_extendFunctor _ _ h₁)

/- The exact square of reduced complexes. -/
def squareOfLevels
    (h : ∀ n : SimplexCategoryᵒᵖ, (sequence (((reducedSimplicialFunctor F).map a₁).app n)
      (((reducedSimplicialFunctor F).map a₂).app n) (((reducedSimplicialFunctor F).map b₁).app n)
      (((reducedSimplicialFunctor F).map b₂).app n)
      (congrArg (fun f =>
          NatTrans.app f n) (image_comm a₁ a₂ b₁ b₂ (reducedSimplicialFunctor F) w))).ShortExact) :
    Square (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₀))
      (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₁))
      (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₂))
      (DerivedCategory.Q.obj ((reducedComplexFunctor F).obj X₃)) :=
  squareOfShortExact _ _ _ _ _ (complexes_shortExact F a₁ a₂ b₁ b₂ w h)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
