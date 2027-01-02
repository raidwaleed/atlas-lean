/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePoint
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SheafCellMaps
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Quasi-isomorphisms and projective cells at the points of a site

Sums of free cells have projective stalks. A conservative family of points detects isomorphisms
of sheaves of modules and, since stalks are exact, quasi-isomorphisms of complexes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (p : J.Point.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem projective_coprod {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.IsLeftAdjoint] [HasColimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} B]
    {I : Type u} (X : I → A) (hp : ∀ i, Projective (F.obj (X i))) :
    Projective (F.obj (∐ X)) := by
  refine Projective.of_iso (PreservesCoproduct.iso F X).symm ⟨?_⟩
  intro Y Z f g hg
  let V (i : I) := F.obj (X i)
  choose a ha using fun i => Projective.factors (Sigma.ι V i ≫ f) g
  refine ⟨Sigma.desc a, ?_⟩
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, Sigma.ι_comp_desc, ha]

/- The stalks of sums of free cells are projective. -/
theorem sum_projective {M : SheafOfModules.{u} R} (h : FreeSum R M) :
    Projective ((stalk R p).obj M) := by
  rcases h with h | ⟨I, W, ⟨e⟩⟩
  · exact ((stalk R p).map_isZero h).projective
  exact Projective.of_iso ((stalk R p).mapIso e).symm
    (projective_coprod (stalk R p) (fun i => cell R (W i)) fun i => cell_projective R p _)

/- The stalk functor on complexes. -/
abbrev atPoint := (stalk R p).mapHomologicalComplex (.up ℤ)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
/- A map of sheaves of modules is an isomorphism if it is one on enough stalks. -/
theorem reflect_iso {P : ObjectProperty J.Point.{u}} (hP : P.IsConservativeFamilyOfPoints)
    {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ x : P.FullSubcategory, IsIso ((stalk R x.obj).map f)) : IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (SheafOfModules.toSheaf R),
    (hP.jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff]
  intro x
  let U := underlying R x.obj
  have := h x
  have h' := U.hom.naturality f
  have hi : IsIso (((stalk R x.obj) ⋙ forget₂ _ AddCommGrpCat.{u}).map f) :=
    (forget₂ _ AddCommGrpCat.{u}).map_isIso ((stalk R x.obj).map f)
  exact IsIso.of_isIso_fac_left h'.symm

/- A map of complexes is a quasi-isomorphism if it is one on enough stalks. -/
theorem reflect_quasiIso {P : ObjectProperty J.Point.{u}} (hP : P.IsConservativeFamilyOfPoints)
    {M N : CochainComplex (SheafOfModules.{u} R) ℤ} (f : M ⟶ N)
    (h : ∀ x : P.FullSubcategory, QuasiIso ((atPoint R x.obj).map f)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).2
  apply reflect_iso R hP
  intro x
  let φ := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map f
  let T := stalk R x.obj
  have hi : IsIso (ShortComplex.homologyMap (T.mapShortComplex.map φ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 ((quasiIso_iff _).1 (h x) i)
  exact IsIso.of_isIso_fac_left (ShortComplex.mapHomologyIso_hom_naturality φ T).symm

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
