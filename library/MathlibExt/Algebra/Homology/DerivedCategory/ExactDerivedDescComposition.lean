/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Algebra/Homology/DerivedCategory/ExactDerivedDescAlongPullback.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompIsoOnHomotopyCategory

/-!
# The original two-step homotopy-category coefficient map
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.DerivedFunctor

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### Degreewise actions on homotopy categories -/

section HomotopyCategory

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂]
  {A₃ : Type u₃} [Category.{v₃} A₃] [Abelian A₃]
  {A₄ : Type u₄} [Category.{v₄} A₄] [Abelian A₄]

/-- The inverse of the comparison of homotopy categories attached to an isomorphism
`e : F ⋙ G ≅ H` is the degreewise action of the transformation `e.inv : H ⟶ F ⋙ G`. -/
public theorem mapHomotopyCategoryCompIso_inv_app (F : A₁ ⥤ A₂) [F.Additive] (G : A₂ ⥤ A₄)
    [G.Additive] (H : A₁ ⥤ A₄) [H.Additive] (e : F ⋙ G ≅ H)
    (J : HomotopyCategory A₁ (ComplexShape.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).inv.app J =
      (mapHomotopyCategoryOfComp H F G e.inv).app J :=
  (mapHomotopyCategoryOfComp_app H F G e.inv J).symm

/-- **The degreewise action of a transformation assembled in two steps.** For `σ : F ⟶ G ⋙ F'`,
`τ : F' ⟶ Q ⋙ Γ` and an isomorphism `e : G ⋙ Q ≅ R`, the degreewise action on homotopy
categories of the composite `F ⟶ R ⋙ Γ` is the action of `σ`, followed by the action of `τ` after
`G`, followed by `Γ` applied to the comparison of homotopy categories attached to `e`. -/
public theorem mapHomotopyCategoryOfComp_trans (F : A₁ ⥤ A₄) [F.Additive] (G : A₁ ⥤ A₂)
    [G.Additive] (F' : A₂ ⥤ A₄) [F'.Additive] (Q : A₂ ⥤ A₃) [Q.Additive] (Γ : A₃ ⥤ A₄)
    [Γ.Additive] (R : A₁ ⥤ A₃) [R.Additive] (σ : F ⟶ G ⋙ F') (τ : F' ⟶ Q ⋙ Γ) (e : G ⋙ Q ≅ R)
    (J : HomotopyCategory A₁ (ComplexShape.up ℤ)) :
    (mapHomotopyCategoryOfComp F G F' σ).app J ≫
        (mapHomotopyCategoryOfComp F' Q Γ τ).app
            ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ≫
          (Γ.mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom.app J) =
      (mapHomotopyCategoryOfComp F R Γ (σ ≫ Functor.whiskerLeft G τ ≫
        (Functor.associator G Q Γ).inv ≫ Functor.whiskerRight e.hom Γ)).app J := by
  rw [mapHomotopyCategoryOfComp_app, mapHomotopyCategoryOfComp_app,
    mapHomotopyCategoryOfComp_app]
  have he : (Γ.mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom.app J) =
      (HomotopyCategory.quotient A₄ (ComplexShape.up ℤ)).map
        ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app J.as)) := rfl
  rw [he]
  have key : (NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app J.as ≫
        (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
            ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J).as ≫
          (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app J.as) =
      (NatTrans.mapHomologicalComplex (σ ≫ Functor.whiskerLeft G τ ≫
        (Functor.associator G Q Γ).inv ≫ Functor.whiskerRight e.hom Γ)
          (ComplexShape.up ℤ)).app J.as :=
    HomologicalComplex.hom_ext _ _ fun i => by
      change σ.app (J.as.X i) ≫ τ.app (G.obj (J.as.X i)) ≫ Γ.map (e.hom.app (J.as.X i)) =
        σ.app (J.as.X i) ≫ τ.app (G.obj (J.as.X i)) ≫
          𝟙 (Γ.obj (Q.obj (G.obj (J.as.X i)))) ≫ Γ.map (e.hom.app (J.as.X i))
      simp
  refine Eq.trans (congrArg ((HomotopyCategory.quotient A₄ (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app J.as) ≫ ·)
      ((HomotopyCategory.quotient A₄ (ComplexShape.up ℤ)).map_comp _ _).symm) ?_
  exact ((HomotopyCategory.quotient A₄ (ComplexShape.up ℤ)).map_comp _ _).symm.trans
    (congrArg _ key)

end HomotopyCategory

end CategoryTheory.DerivedFunctor
