/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Products.CupNaturality
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashSection

/-!
# External products are natural in the two spaces

Pulling back an external product along a smash product of two maps gives the external product of the
pullbacks (`externalCup_natural`). It follows from the naturality of the map from the reduced
complex of a smash product to the tensor product of the reduced complexes
(`reducedSmash_natural`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes PointedMotivicModels PointedMotivicQuotients
open ReducedMotivicCohomologyModels EffectiveMotivicComplexModels MotivicRealizationComparisons
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open GeneralMotivicBundleThom
open HomologicalComplex

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (F : ReducedFreeNisSystem k) (Q : PointedSimplicialModuleFunctor k)
  (J : ReducedFreeAdjunction F Q) (M₁ : ReducedSmashComultiplication N F)
  (Z : EilenbergZilberModel N) (V₀ : NegativeTensorComparison N)
  {X Y X' Y' : PointedSpaces (k := k)}

attribute [local instance] HasDerivedCategory.standard

omit [N.functor.Additive] [∀ H, (N.functor.obj H).Additive] in
include J in
private theorem comultiplication_natural (a : X ⟶ X') (b : Y ⟶ Y') :
    (reducedSimplicialFunctor F).map (smashMap a b) ≫ M₁.map X' Y' =
      M₁.map X Y ≫ simTensorMap N ((reducedSimplicialFunctor F).map a)
        ((reducedSimplicialFunctor F).map b) := by
  apply smash_generator_ext F Q J
  intro n U t x y
  let f := ((reducedSimplicialFunctor F).map a).app n
  let g := ((reducedSimplicialFunctor F).map b).app n
  change ((M₁.map X' Y').app n).hom.app U
    ((((reducedSimplicialFunctor F).map (smashMap a b)).app n).hom.app U _) =
      (((N.functor.map f).app _ ≫ (N.functor.obj _).map g).hom.app U)
        (((M₁.map X Y).app n).hom.app U _)
  rw [reducedGenerator_map, smashSection_map]
  unfold smashSection
  rw [M₁.generator, M₁.generator, tensorElement_map]
  dsimp only [f, g]
  rw [reducedGenerator_map, reducedGenerator_map]

local notation "Moore" => AlgebraicTopology.normalizedMooreComplex (NisModules (k := k))
local notation "ExtN" => negativeEmbedding.extendFunctor (NisModules (k := k))

include J in
theorem reducedSmash_natural (a : X ⟶ X') (b : Y ⟶ Y') :
    (reducedComplexFunctor F).map (smashMap a b) ≫ reducedSmashMap N F M₁ Z V₀ X' Y' =
      reducedSmashMap N F M₁ Z V₀ X Y ≫ mapBifunctorMap ((reducedComplexFunctor F).map a)
        ((reducedComplexFunctor F).map b) N.functor (.up ℤ) := by
  let s := reducedSimplicialFunctor F
  let m := Moore
  let e := ExtN
  let f := m.map (s.map a)
  let g := m.map (s.map b)
  have hv : e.map (mapBifunctorMap f g N.functor (.down ℕ)) ≫
      (V₀.iso (m.obj (s.obj X')) (m.obj (s.obj Y'))).inv =
      (V₀.iso (m.obj (s.obj X)) (m.obj (s.obj Y))).inv ≫
        mapBifunctorMap (e.map f) (e.map g) N.functor (.up ℤ) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (negative_natural N V₀ f g).symm
  have h : m.map (s.map (smashMap a b)) ≫ m.map (M₁.map X' Y') ≫
      normalizedAlexanderWhitney N Z (s.obj X') (s.obj Y') =
      (m.map (M₁.map X Y) ≫ normalizedAlexanderWhitney N Z (s.obj X) (s.obj Y)) ≫
        mapBifunctorMap f g N.functor (.down ℕ) := by
    dsimp only [f, g, m, s]
    rw [← Category.assoc, ← Functor.map_comp, comultiplication_natural N F Q J M₁,
      Functor.map_comp, Category.assoc, normalizedAW_natural, Category.assoc]
  change e.map (m.map (s.map (smashMap a b))) ≫ e.map (m.map (M₁.map X' Y') ≫
    normalizedAlexanderWhitney N Z (s.obj X') (s.obj Y')) ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, hv]
  exact (Category.assoc _ _ _).symm

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R)}
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  {J₀ : TorusConcatenation A} {M₀ : SingularCycleProduct (S := S) N T J₀}
  (K : CoefficientMultiplicationSystem N T B M₀ Z V₀)
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)
  (H : DerivedTensorShifts N F₀ D) (hF : IsFreeTensorComparison N F₀ D F)

include J in
/- The external cup is contravariantly natural for both pointed space arguments. -/
theorem externalCup_natural (a : X ⟶ X') (b : Y ⟶ Y') (p q r s : ℤ)
    (A₁ A₂ A₃ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₂ →ₗ[ℤ] A₃)
    (u : ReducedCohomology B F X' p q A₁) (v : ReducedCohomology B F Y' r s A₂) :
    ReducedMotivicCohomologyModels.pullback B F (smashMap a b) (p+r) (q+s) A₃
      (externalCup N B K F₀ D H F M₁ hF X' Y' p q r s A₁ A₂ A₃ μ u v) =
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ
      (ReducedMotivicCohomologyModels.pullback B F a p q A₁ u)
      (ReducedMotivicCohomologyModels.pullback B F b r s A₂ v) := by
  let _ := hF X Y
  let _ := hF X' Y'
  unfold externalCup ReducedMotivicCohomologyModels.pullback
  rw [← Category.assoc, ← Functor.map_comp, reducedSmash_natural N F Q J M₁,
    Functor.map_comp, Category.assoc, comparison_inv_natural_assoc, dtensor_comp_assoc]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
