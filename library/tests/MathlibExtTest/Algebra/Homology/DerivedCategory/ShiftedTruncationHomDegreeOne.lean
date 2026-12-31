/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction
import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedTruncationHom

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uA vA wA uB vB wB wG

namespace MathlibExt.DerivedAdjunction

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [IsGrothendieckAbelian.{wG} B]
  [HasDerivedCategory.{wB} B]
  {G : A ⥤ B} {F : B ⥤ A} (adj : G ⊣ F) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {RF : DerivedCategory B ⥤ DerivedCategory A}
  (β : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]
  [RF.CommShift ℤ]

/-- A degree-zero source computes shifted adjunction Hom through any cutoff at least one. -/
example (M : A) (Y : DerivedCategory B) (cutoff : ℤ) (h : 1 ≤ cutoff) :
    ((DerivedCategory.singleFunctor A 0).obj M ⟶
      (((DerivedCategory.TStructure.t (C := A)).truncLE cutoff).obj (RF.obj Y))⟦(1 : ℤ)⟧) ≃+
    (G.mapDerivedCategory.obj ((DerivedCategory.singleFunctor A 0).obj M) ⟶ Y⟦(1 : ℤ)⟧) := by
  let X := (DerivedCategory.singleFunctor A 0).obj M
  haveI : X.IsLE 0 := inferInstance
  exact DerivedCategory.truncLEShiftedAdjunctionHomAddEquiv
    (adjD adj β) X Y 0 cutoff 1 (by simpa only [zero_add] using h)

end MathlibExt.DerivedAdjunction
