/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedEtale.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Descent of an original coefficient transformation through an exact functor
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.DerivedFunctor

/-! ### Descending a transformation out of an exact functor to unbounded derived categories -/

section Descent

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasDerivedCategory.{w₁} A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂] [HasDerivedCategory.{w₂} A₂]
  {A₃ : Type u₃} [Category.{v₃} A₃] [Abelian A₃] [HasDerivedCategory.{w₃} A₃]
  (F : A₁ ⥤ A₃) [F.Additive] (G : A₁ ⥤ A₂) [G.Additive] (H : A₂ ⥤ A₃) [H.Additive]

/-- The degreewise action on homotopy categories of a natural transformation `τ : F ⟶ G ⋙ H`
between additive functors, landing in the composite of the degreewise actions of `G` and of `H`:
the degreewise action of `τ` itself, read through the comparison of the action of a composite
with the composite of the actions. -/
def mapHomotopyCategoryOfComp (τ : F ⟶ G ⋙ H) :
    F.mapHomotopyCategory (.up ℤ) ⟶
      G.mapHomotopyCategory (.up ℤ) ⋙ H.mapHomotopyCategory (.up ℤ) :=
  NatTrans.mapHomotopyCategory τ (.up ℤ) ≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H)) (.up ℤ)).inv

section

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (RH : DerivedCategory A₂ ⥤ DerivedCategory A₃)
  (η : H.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RH)
  (τ : F ⟶ G ⋙ H)

/-- The comparison on the homotopy category of the source induced by `τ : F ⟶ G ⋙ H` and the
unit `η` of a right derived functor `RH` of `H`: apply `τ` degreewise, pass to the derived
category by `η`, and identify the degreewise action of `G` with its action on the derived
category. -/
def exactDerivedDescUnit :
    F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ G.mapDerivedCategory ⋙ RH :=
  Functor.whiskerRight (mapHomotopyCategoryOfComp F G H τ) DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (G.mapHomotopyCategory (.up ℤ)) η ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight G.mapDerivedCategoryFactorsh.inv RH ≫
    (Functor.associator _ _ _).hom

/-- On a complex, the comparison induced by `τ` and `η` is the degreewise action of `τ`, followed
by `η` and by the identification of the two actions of `G`. -/
theorem exactDerivedDescUnit_app (J : HomotopyCategory A₁ (.up ℤ)) :
    (exactDerivedDescUnit F G H RH η τ).app J =
      DerivedCategory.Qh.map ((mapHomotopyCategoryOfComp F G H τ).app J) ≫
        η.app ((G.mapHomotopyCategory (.up ℤ)).obj J) ≫
          RH.map (G.mapDerivedCategoryFactorsh.inv.app J) := by
  simp [exactDerivedDescUnit]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include H η τ in
/-- The transformation on unbounded derived categories induced by `τ : F ⟶ G ⋙ H` out of an
exact functor `F`, along the unit `η` of a right derived functor `RH` of `H`: the unique
transformation `F.mapDerivedCategory ⟶ G.mapDerivedCategory ⋙ RH` whose composite with the
identification of the two actions of `F` is the comparison `exactDerivedDescUnit`. -/
def exactDerivedDesc : F.mapDerivedCategory ⟶ G.mapDerivedCategory ⋙ RH := by
  letI : F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso A₁ (.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts (HomotopyCategory.quasiIso A₁ (.up ℤ))
      F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  exact F.mapDerivedCategory.rightDerivedDesc F.mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso A₁ (.up ℤ)) (G.mapDerivedCategory ⋙ RH)
    (exactDerivedDescUnit F G H RH η τ)

/-- The transformation induced on unbounded derived categories factors the degreewise action of
`τ` through the unit of `RH` on every complex. Since the degreewise action of `F` is a right
derived functor of itself, this property determines the transformation. -/
theorem exactDerivedDesc_fac_app (J : HomotopyCategory A₁ (.up ℤ)) :
    F.mapDerivedCategoryFactorsh.inv.app J ≫
        (exactDerivedDesc F G (H := H) (RH := RH) (η := η) (τ := τ)).app
          (DerivedCategory.Qh.obj J) =
      DerivedCategory.Qh.map ((mapHomotopyCategoryOfComp F G H τ).app J) ≫
        η.app ((G.mapHomotopyCategory (.up ℤ)).obj J) ≫
          RH.map (G.mapDerivedCategoryFactorsh.inv.app J) := by
  haveI : F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso A₁ (.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts (HomotopyCategory.quasiIso A₁ (.up ℤ))
      F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  rw [← exactDerivedDescUnit_app]
  exact F.mapDerivedCategory.rightDerived_fac_app F.mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso A₁ (.up ℤ)) (G.mapDerivedCategory ⋙ RH)
    (exactDerivedDescUnit F G H RH η τ) J

end

end Descent

end CategoryTheory.DerivedFunctor

end
