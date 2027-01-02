/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.UnboundedFiltration
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SheafCells

/-!
# Generating the derived category of module sheaves by cells

If a small family of tests detects sheaf morphisms and direct sums are exact, every
complex is in the localizing closure of the free module sheaves on those tests. We use
cell resolutions of bounded above truncations, not compactness of the cell objects.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I : Type u} (W : I → C) (hd : Detects R W)
    [∀ A : Type u, HasColimitsOfShape (Discrete A) (SheafOfModules.{u} R)]
    (sums : ∀ A : Type u, ExactSums (SheafOfModules.{u} R) A)

/- The free cell at `W i`, as an object of the derived category. -/
abbrev singleCell (i : I) := DerivedCategory.Q.obj
  ((single (SheafOfModules.{u} R) (.up ℤ) 0).obj (cell R (W i)))

include sums in
private theorem built_sum {M : SheafOfModules.{u} R} (hm : SumOfCells R W M) (a : ℤ) :
    TestBuilt (singleCell R W) (DerivedCategory.Q.obj ((single _ (.up ℤ) a).obj M)) := by
  intro P _ _ _ _ hP
  apply contains_term P
  let F := single (SheafOfModules.{u} R) (.up ℤ) 0 ⋙ DerivedCategory.Q
  rcases hm with h | ⟨A, j, ⟨e⟩⟩
  · exact P.prop_of_isZero (F.map_isZero h)
  have := preserves_Q (sums A)
  let V := fun i => cell R (W (j i))
  exact P.prop_of_iso (F.mapIso e.symm) (P.prop_of_isColimit
    (isColimitOfPreserves F (colimit.isColimit (Discrete.functor V))) (fun i => hP (j i.as)))

include hd sums in
/- If the `W i` detect maps, every derived object is built from the cells at the `W i`. -/
theorem generated (X : DerivedCategory (SheafOfModules.{u} R)) : TestBuilt (singleCell R W) X := by
  intro P _ _ _ _ hP
  apply P.prop_of_iso (DerivedCategory.Q.objObjPreimageIso X)
  apply of_bounded_above P (sums (ULift.{u} ℕ))
  intro V n hn
  obtain ⟨K, s, hs, hk, hp⟩ := resolve R W hd V n
  apply P.prop_of_iso (asIso (DerivedCategory.Q.map s))
  exact bounded_above P (sums (ULift.{u} ℕ)) K n fun i => built_sum R W sums (hp i) i P hP

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
