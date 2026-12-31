/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LocalSite
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorTruncation

import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Upper truncation for derived global sections on a local site

Global sections of abelian sheaves on a local site form an exact functor. Through
the cutoff, the upper truncation inclusion therefore induces an isomorphism on
derived global-sections cohomology. For the image of a cochain complex in the
derived category, this identifies the truncated cohomology with the homology of
the complex of ordinary global sections.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v wSheaf wGroup

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocalSite] [HasSheafify J AddCommGrpCat.{v}]
  [HasDerivedCategory.{wSheaf} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{wGroup} AddCommGrpCat.{v}]

local instance : (Γ J AddCommGrpCat.{v}).Additive :=
  (constantSheafΓAdj J AddCommGrpCat.{v}).right_adjoint_additive

local instance : PreservesFiniteColimits (Γ J AddCommGrpCat.{v}) := by
  have : (Γ J AddCommGrpCat.{v}).IsLeftAdjoint :=
    GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{v} J AddCommGrpCat.{v}
  infer_instance

/-- Derived global sections on a local site followed by cohomology in the given degree. -/
abbrev derivedGlobalSectionsCohomology (degree : ℤ) :
    DerivedCategory (Sheaf J AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{v} :=
  (Γ J AddCommGrpCat.{v}).mapDerivedCategory ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{v} degree

/-- The upper truncation inclusion induces an isomorphism on derived global-sections
cohomology in every degree at most the cutoff. -/
theorem isIso_derivedGlobalSectionsCohomology_map_truncLEι
    (X : DerivedCategory (Sheaf J AddCommGrpCat.{v})) (cutoff degree : ℤ)
    (hdegree : degree ≤ cutoff) :
    IsIso ((derivedGlobalSectionsCohomology J degree).map
      (((DerivedCategory.TStructure.t (C := Sheaf J AddCommGrpCat.{v})).truncLEι cutoff).app X)) := by
  simpa only [derivedGlobalSectionsCohomology, Functor.comp_map] using
    (Γ J AddCommGrpCat.{v}).isIso_homology_mapDerivedCategory_map_truncLEι X cutoff degree hdegree

/-- Through the cutoff, the derived global-sections cohomology of the truncated
quotient object is computed by the homology of the original complex of sections. -/
def derivedGlobalSectionsCohomologyTruncLEIso (K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ)
    (cutoff degree : ℤ) (hdegree : degree ≤ cutoff) :
    (derivedGlobalSectionsCohomology J degree).obj
        (((DerivedCategory.TStructure.t (C := Sheaf J AddCommGrpCat.{v})).truncLE cutoff).obj
          (DerivedCategory.Q.obj K)) ≅
      (((Γ J AddCommGrpCat.{v}).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology degree := by
  let A : Type (v + 1) := AddCommGrpCat.{v}
  let t := DerivedCategory.TStructure.t (C := Sheaf J A)
  let sections : Sheaf J A ⥤ A := Γ J A
  haveI := isIso_derivedGlobalSectionsCohomology_map_truncLEι
    J (DerivedCategory.Q.obj K) cutoff degree hdegree
  exact asIso ((derivedGlobalSectionsCohomology J degree).map
      ((t.truncLEι cutoff).app (DerivedCategory.Q.obj K))) ≪≫
    (DerivedCategory.homologyFunctor A degree).mapIso (sections.mapDerivedCategoryFactors.app K) ≪≫
    (DerivedCategory.homologyFunctorFactors A degree).app _

end CategoryTheory.Sheaf
