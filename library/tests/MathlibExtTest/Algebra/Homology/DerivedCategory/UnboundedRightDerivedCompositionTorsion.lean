/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedRightDerivedComposition
import MathlibExt.Algebra.Homology.HomotopyCategory.KInjectiveOfRightAdjoint

/-!
# Derived global sections followed by Hom from the two-torsion group

The constant-sheaf adjunction makes global sections preserve K-injective
complexes. The unbounded composition comparison then computes the derived
functor of two-torsion global sections as derived Hom from the cyclic group
of order two applied to derived global sections.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v wSheaf wAb wGrothendieck

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{0}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{0}]
  [HasDerivedCategory.{wSheaf} (Sheaf J AddCommGrpCat.{0})]
  [HasDerivedCategory.{wAb} AddCommGrpCat.{0}]
  [IsGrothendieckAbelian.{wGrothendieck} (Sheaf J AddCommGrpCat.{0})]

private abbrev torsionHom : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))

local instance : (Sheaf.Γ J AddCommGrpCat.{0}).Additive :=
  (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive

private theorem isKInjective_globalSections
    (I : CochainComplex (Sheaf J AddCommGrpCat.{0}) ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((Sheaf.Γ J AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := by
  let : I.IsKInjective := hI
  let : PreservesFiniteLimits (constantSheaf J AddCommGrpCat.{0}) := by
    unfold constantSheaf
    infer_instance
  let : (constantSheaf J AddCommGrpCat.{0}).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_rightAdjoint
    (constantSheafΓAdj J AddCommGrpCat.{0}) I

example :
    (((Sheaf.Γ J AddCommGrpCat.{0} ⋙ torsionHom).mapHomotopyCategory (ComplexShape.up ℤ)) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf J AddCommGrpCat.{0}) (ComplexShape.up ℤ)) ≅
      (((Sheaf.Γ J AddCommGrpCat.{0}).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Sheaf J AddCommGrpCat.{0}) (ComplexShape.up ℤ))) ⋙
      ((torsionHom.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso AddCommGrpCat.{0} (ComplexShape.up ℤ))) := by
  let shape := ComplexShape.up ℤ
  let qSheaf := DerivedCategory.Qh (C := Sheaf J AddCommGrpCat.{0})
  let qAb := DerivedCategory.Qh (C := AddCommGrpCat.{0})
  let wSheaf := HomotopyCategory.quasiIso (Sheaf J AddCommGrpCat.{0}) shape
  let wAb := HomotopyCategory.quasiIso AddCommGrpCat.{0} shape
  let sections := (Sheaf.Γ J AddCommGrpCat.{0}).mapHomotopyCategory shape ⋙ qAb
  let torsion := torsionHom.mapHomotopyCategory shape ⋙ qAb
  let composite := ((Sheaf.Γ J AddCommGrpCat.{0}) ⋙ torsionHom).mapHomotopyCategory shape ⋙ qAb
  exact Functor.rightDerivedFunctorCompIsoOfPreservesKInjective
    (Sheaf.Γ J AddCommGrpCat.{0}) torsionHom
    (sections.totalRightDerivedUnit qSheaf wSheaf) (torsion.totalRightDerivedUnit qAb wAb)
    (composite.totalRightDerivedUnit qSheaf wSheaf)
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
      (C := Sheaf J AddCommGrpCat.{0}))
    (isKInjective_globalSections J)

example : (𝟙 (AddCommGrpCat.of (ZMod 2))) ≠ 0 := by
  intro h
  have h₁ := congrArg
    (fun f : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) => f (1 : ZMod 2)) h
  exact one_ne_zero (show (1 : ZMod 2) = 0 from h₁)
