/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom

/-!
# Naturality of the maps behind external products

The comparison of derived tensor products with total complexes (`comparison_natural`), the
Alexander–Whitney map and its normalized form (`aw_natural`, `normalizedAW_natural`), and the
comparison of tensor products of complexes in negative degrees (`negative_natural`) are natural in
both variables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes PointedMotivicModels PointedMotivicQuotients
open ReducedMotivicCohomologyModels EffectiveMotivicComplexModels MotivicRealizationComparisons
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open GeneralMotivicBundleThom MathlibExt.SpectraSource
open scoped Simplicial ZeroObject
open HomologicalComplex

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]

local notation "Sh" => NisModules (k := k)
local notation "Ch" => CochainComplex Sh ℤ
local notation "ChN" => ChainComplex Sh ℕ

attribute [local instance] HasDerivedCategory.standard

section
variable (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)

@[reassoc]
theorem comparison_natural {X Y X' Y' : Ch}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    derivedTensorMap N F₀ D (DerivedCategory.Q.map f) (DerivedCategory.Q.map g) ≫
      tensorComparison N F₀ D X' Y' = tensorComparison N F₀ D X Y ≫
      DerivedCategory.Q.map (mapBifunctorMap f g N.functor (.up ℤ)) := by
  unfold tensorComparison derivedTensorMap
  simp only [Category.assoc]
  rw [reassoc_of% (D.naturality X Y X' Y' f g), ← Functor.map_comp, ← Functor.map_comp,
    ← mapBifunctorMap_comp, ← mapBifunctorMap_comp, F₀.augmentation.naturality,
    F₀.augmentation.naturality]
  rfl

@[reassoc]
theorem comparison_inv_natural {X Y X' Y' : Ch}
    (f : X ⟶ X') (g : Y ⟶ Y')
    [IsIso (tensorComparison N F₀ D X Y)] [IsIso (tensorComparison N F₀ D X' Y')] :
    DerivedCategory.Q.map (mapBifunctorMap f g N.functor (.up ℤ)) ≫
      (asIso (tensorComparison N F₀ D X' Y')).inv =
    (asIso (tensorComparison N F₀ D X Y)).inv ≫
      derivedTensorMap N F₀ D (DerivedCategory.Q.map f) (DerivedCategory.Q.map g) := by
  apply (cancel_mono (tensorComparison N F₀ D X' Y')).mp
  simp only [Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id,
    comparison_natural, IsIso.inv_hom_id_assoc]

@[reassoc]
theorem dtensor_comp {X Y X' Y' X'' Y'' : DerivedCategory Sh}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    derivedTensorMap N F₀ D f g ≫ derivedTensorMap N F₀ D f' g' =
      derivedTensorMap N F₀ D (f ≫ f') (g ≫ g') := by
  simp only [derivedTensorMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [NatTrans.naturality_assoc]
end

section
variable {X Y X' Y' : SimplicialObject (NisModules (k := k))}

def simTensorMap (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialTensor N X Y ⟶ simplicialTensor N X' Y' where
  app n := (N.functor.map (f.app n)).app (Y.obj n) ≫
    (N.functor.obj (X'.obj n)).map (g.app n)
  naturality n m a := by
    dsimp only [simplicialTensor]
    simp only [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp, g.naturality]
    rw [← Category.assoc, ← Category.assoc ((N.functor.map (f.app n)).app _),
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      f.naturality]

local notation "Alt" => AlgebraicTopology.alternatingFaceMapComplex Sh
local notation "Moore" => AlgebraicTopology.normalizedMooreComplex Sh

@[reassoc]
theorem aw_natural (Z : EilenbergZilberModel N) (f : X ⟶ X') (g : Y ⟶ Y') :
    (Alt).map (simTensorMap N f g) ≫ Z.alexanderWhitney X' Y' =
      Z.alexanderWhitney X Y ≫ mapBifunctorMap ((Alt).map f) ((Alt).map g) N.functor (.down ℕ) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [comp_f, Z.alexanderWhitney_component, alexanderWhitneyComponent,
    Preadditive.comp_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Category.assoc, ι_mapBifunctorMap]
  dsimp [AlgebraicTopology.alternatingFaceMapComplex, simTensorMap]
  simp only [Category.assoc, NatTrans.naturality_assoc]
  simp only [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, f.naturality]
  rw [g.naturality]
  rfl

@[reassoc]
theorem moore_inclusion_natural (f : X ⟶ X') :
    (Moore).map f ≫ mooreInclusion X' = mooreInclusion X ≫ (Alt).map f := by
  exact (Abelian.DoldKan.comparisonN.hom ≫ Idempotents.DoldKan.inclusionN).naturality f

@[reassoc]
theorem moore_projection_natural (f : X ⟶ X') :
    mooreProjection X ≫ (Moore).map f = (Alt).map f ≫ mooreProjection X' := by
  exact ((Idempotents.DoldKan.PInftyToN ≫ Abelian.DoldKan.comparisonN.inv).naturality f).symm

@[reassoc]
theorem normalizedAW_natural (Z : EilenbergZilberModel N) (f : X ⟶ X') (g : Y ⟶ Y') :
    (Moore).map (simTensorMap N f g) ≫ normalizedAlexanderWhitney N Z X' Y' =
    normalizedAlexanderWhitney N Z X Y ≫
      mapBifunctorMap ((Moore).map f) ((Moore).map g) N.functor (.down ℕ) := by
  unfold normalizedAlexanderWhitney
  rw [moore_inclusion_natural_assoc, aw_natural_assoc, ← mapBifunctorMap_comp, Category.assoc,
    Category.assoc, ← mapBifunctorMap_comp, moore_projection_natural, moore_projection_natural]
end

section
variable {X Y X' Y' : ChainComplex (NisModules (k := k)) ℕ}

/- Naturality of the negative-extension comparison follows from the summand equations. -/
theorem negative_natural (V : NegativeTensorComparison N) (f : X ⟶ X') (g : Y ⟶ Y') :
    mapBifunctorMap (extendMap f negativeEmbedding) (extendMap g negativeEmbedding)
      N.functor (.up ℤ) ≫ (V.iso X' Y').hom =
    (V.iso X Y).hom ≫ extendMap (mapBifunctorMap f g N.functor (.down ℕ)) negativeEmbedding := by
  apply HomologicalComplex.hom_ext
  intro n
  apply mapBifunctor.hom_ext
  intro i j hij
  by_cases hi : ∃ a : ℕ, -(a : ℤ) = i
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ b : ℕ, -(b : ℤ) = j
    · obtain ⟨b, rfl⟩ := hj
      have hn : -((a + b : ℕ) : ℤ) = n := by change -↑a + -↑b = n at hij; omega
      subst hn
      apply (cancel_mono ((chainTensor N X' Y').extendXIso negativeEmbedding
        (i := a + b) (zero_sub _)).hom).mp
      simp only [comp_f, extendMap_f _ negativeEmbedding (i := a) (zero_sub _),
        extendMap_f _ negativeEmbedding (i := b) (zero_sub _),
        extendMap_f _ negativeEmbedding (i := a + b) (zero_sub _), Category.assoc,
        Iso.inv_hom_id, Category.comp_id, ι_mapBifunctorMap_assoc]
      rw [V.summand, reassoc_of% (V.summand X Y a b)]
      simp only [Category.assoc, ι_mapBifunctorMap, Functor.map_comp, NatTrans.comp_app,
        NatTrans.naturality_assoc]
      simp only [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · have hy := Y.isZero_extend_X negativeEmbedding j (by
        intro b; change 0 - (b : ℤ) ≠ j; rw [zero_sub]; exact fun e => hj ⟨b, e⟩)
      exact ((N.functor.obj _).map_isZero hy).eq_of_src _ _
  · have hx := X.isZero_extend_X negativeEmbedding i (by
      intro a; change 0 - (a : ℤ) ≠ i; rw [zero_sub]; exact fun e => hi ⟨a, e⟩)
    exact ((Functor.isZero_iff _).mp (N.functor.map_isZero hx) _).eq_of_src _ _
end

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
