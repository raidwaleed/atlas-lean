/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction
import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedCutoffConeHomExactness

/-!
# Degree-one cone Hom through a derived adjunction

The degree-zero singleton provides a bounded source for the degree-one
cutoff comparison. The middle Hom group uses Main's actual derived left
adjoint. The last map uses the shifted second arrow of the given triangle.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe uA vA wA uB vB wB wG

namespace MathlibExtTest

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [IsGrothendieckAbelian.{wG} B]
  [HasDerivedCategory.{wB} B]
  {G : A ⥤ B} {F : B ⥤ A} (adj : G ⊣ F) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {RF : DerivedCategory B ⥤ DerivedCategory A}
  (β : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]
  [RF.CommShift ℤ]

example (M : A) (Y : DerivedCategory B) (T : Triangle (DerivedCategory A))
    (hT : T ∈ distTriang (DerivedCategory A)) (cutoff : ℤ) (h : 1 ≤ cutoff)
    (e : T.obj₂ ≅ ((DerivedCategory.TStructure.t (C := A)).truncLE cutoff).obj (RF.obj Y)) :
    let X := (DerivedCategory.singleFunctor A 0).obj M
    ∃ Φ : (X ⟶ T.obj₂⟦(1 : ℤ)⟧) ≃+ (G.mapDerivedCategory.obj X ⟶ Y⟦(1 : ℤ)⟧),
      Function.Exact
        (fun f : X ⟶ T.obj₁⟦(1 : ℤ)⟧ => Φ (f ≫ (T.mor₁⟦(1 : ℤ)⟧')))
        (fun g : G.mapDerivedCategory.obj X ⟶ Y⟦(1 : ℤ)⟧ =>
          Φ.symm g ≫ (T.mor₂⟦(1 : ℤ)⟧')) := by
  let X := (DerivedCategory.singleFunctor A 0).obj M
  change ∃ Φ : (X ⟶ T.obj₂⟦(1 : ℤ)⟧) ≃+ (G.mapDerivedCategory.obj X ⟶ Y⟦(1 : ℤ)⟧),
    Function.Exact
      (fun f : X ⟶ T.obj₁⟦(1 : ℤ)⟧ => Φ (f ≫ (T.mor₁⟦(1 : ℤ)⟧')))
      (fun g : G.mapDerivedCategory.obj X ⟶ Y⟦(1 : ℤ)⟧ => Φ.symm g ≫ (T.mor₂⟦(1 : ℤ)⟧'))
  have : X.IsLE 0 := inferInstance
  obtain ⟨Φ, _, hexact⟩ := DerivedCategory.shiftedCutoffAdjunctionConeHom_exact
    (MathlibExt.DerivedAdjunction.adjD adj β) T hT X Y 0 cutoff 1 (by simpa only [zero_add] using h) e
  exact ⟨Φ, hexact⟩

end MathlibExtTest
