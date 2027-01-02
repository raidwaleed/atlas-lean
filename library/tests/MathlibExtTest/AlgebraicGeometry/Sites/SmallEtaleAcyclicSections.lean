/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedAcyclicObjects
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageAdjunction
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Acyclic terms in small étale cohomology of an open restriction

On an open subscheme, the ordinary sections of the actual inverse-image complex of a
bounded-below complex compute degree-one total cohomology when the inverse-image
terms have vanishing positive right derived sections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections

attribute [local instance] HasDerivedCategory.standard

universe u w

private abbrev EtaleSheaves (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}

private abbrev sections (X : Scheme.{u}) : EtaleSheaves.{u, w} X ⥤ AddCommGrpCat.{max u w} :=
  Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}

private abbrev restriction {X : Scheme.{u}} (U : X.Opens) :=
  (smallEtaleInverseImageAbelian.{u, w} U.ι).mapHomologicalComplex (ComplexShape.up ℤ)

example {X : Scheme.{u}} (U : X.Opens) (K : CochainComplex (EtaleSheaves.{u, w} X) ℤ) (a : ℤ)
    (hBelow : ∀ i : ℤ, i < a → Limits.IsZero (K.X i))
    (hAcyclic : ∀ (i : ℤ) (n : ℕ),
      Limits.IsZero (((sections.{u, w} U.toScheme).rightDerived (n + 1)).obj
        (((restriction.{u, w} U).obj K).X i))) :
    IsIso ((sections.{u, w} U.toScheme).totalRightDerivedCohomologyUnit
      ((restriction.{u, w} U).obj K) 1) := by
  let M : CochainComplex (EtaleSheaves.{u, w} U.toScheme) ℤ := (restriction.{u, w} U).obj K
  let : CochainComplex.IsStrictlyGE M a :=
    (CochainComplex.isStrictlyGE_iff M a).2 (fun i hi =>
      (smallEtaleInverseImageAbelian.{u, w} U.ι).map_isZero (hBelow i hi))
  exact (sections.{u, w} U.toScheme).isIso_totalRightDerivedCohomologyUnit_of_boundedBelow_acyclic_terms
    M a hAcyclic 1
