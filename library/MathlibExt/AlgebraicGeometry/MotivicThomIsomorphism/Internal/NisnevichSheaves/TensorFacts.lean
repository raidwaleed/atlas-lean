/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Products.DerivedTensorBoundary
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.ShiftNatural

/-!
# Cones and shifts for the tensor product of Nisnevich sheaves

The general facts on total complexes at mapping cones, stated for the cochain tensor product of
complexes of Nisnevich sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open HomologicalComplex CochainComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {N : NisTensorSystem k} [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)

local notation "Ch" => CochainComplex (NisModules (k := k)) ℤ

theorem comparison_flat {X : Ch} (hX : IsKFlat N X) (Y : Ch) :
    IsIso (tensorComparison N F₀ D X Y) :=
  comparison_isIso F₀ D (good_of_flat F₀ hX)

theorem comparison_shift {X Y : Ch} (h : IsIso (tensorComparison N F₀ D X Y)) :
    IsIso (tensorComparison N F₀ D (X⟦(1 : ℤ)⟧) Y) :=
  comparison_isIso F₀ D (good_shift N.functor (F₀.augmentation.app Y) X
    (good_of_comparison F₀ D h))

theorem comparison_cone {A B Y : Ch} (f : A ⟶ B) (hA : IsIso (tensorComparison N F₀ D A Y))
    (hB : IsIso (tensorComparison N F₀ D B Y)) :
    IsIso (tensorComparison N F₀ D (mappingCone f) Y) :=
  comparison_isIso F₀ D (good_cone N.functor (F₀.augmentation.app Y) f
    (good_of_comparison F₀ D hA) (good_of_comparison F₀ D hB))

/- Maps to the tensor products of the ends of `f` extend to the cones. -/
theorem cone_exists {A B Y A' B' : Ch} {f : A ⟶ B} {f' : A' ⟶ B'} (φ : A' ⟶ cochainTensor N A Y)
    (ψ : B' ⟶ cochainTensor N B Y)
    (w : f' ≫ ψ = φ ≫ mapBifunctorMap f (𝟙 Y) N.functor (ComplexShape.up ℤ)) :
    ∃ κ : mappingCone f' ⟶ cochainTensor N (mappingCone f) Y,
      κ ≫ mapBifunctorMap (mappingCone.triangle f).mor₃ (𝟙 Y) N.functor (ComplexShape.up ℤ) ≫
          (mapBifunctorShift₁Iso A Y N.functor 1).hom =
        (mappingCone.triangle f').mor₃ ≫ φ⟦(1 : ℤ)⟧' ∧
      ∀ {Z Z' : Ch} (g : B ⟶ Z) (g' : B' ⟶ Z') (hg : f ≫ g = 0) (hg' : f' ≫ g' = 0)
        (χ : Z' ⟶ cochainTensor N Z Y),
        g' ≫ χ = ψ ≫ mapBifunctorMap g (𝟙 Y) N.functor (ComplexShape.up ℤ) →
        κ ≫ mapBifunctorMap (mappingCone.desc f 0 g (by simp [hg])) (𝟙 Y) N.functor
            (ComplexShape.up ℤ) = mappingCone.desc f' 0 g' (by simp [hg']) ≫ χ :=
  ⟨coneMap (F := N.functor) φ ψ w, coneMap_bd (F := N.functor) φ ψ w,
    fun g g' hg hg' χ w' => coneMap_desc (F := N.functor) φ ψ w g g' hg hg' χ w'⟩

/- The shift isomorphism is natural in both variables. -/
theorem shift_natural {X P Y L : Ch} (g : X ⟶ P) (h : Y ⟶ L) :
    mapBifunctorMap (g⟦(1 : ℤ)⟧') h N.functor (ComplexShape.up ℤ) ≫
        (mapBifunctorShift₁Iso P L N.functor 1).hom =
      (mapBifunctorShift₁Iso X Y N.functor 1).hom ≫
        (mapBifunctorMap g h N.functor (ComplexShape.up ℤ))⟦(1 : ℤ)⟧' :=
  shiftIso_natural N.functor g h

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
