/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import Mathlib.AlgebraicGeometry.Restrict
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleHigherDirectImage

/-!
# Higher direct image and restriction for an actual open immersion

For an open subset of a scheme, compute the degree-one higher direct image
by sheafifying relative hypercohomology. Restricting from the identity chart
to the open chart uses the base change of the open immersion on the chosen
K-injective complex.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.DerivedSections
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)

universe u w wU wX wP

variable {X : Scheme.{u}} (U : X.Opens) [UnivLE.{u, w}]
  [HasDerivedCategory.{wU} (Sheaf U.toScheme.smallEtaleTopology AddCommGrpCat.{w})]
  [HasDerivedCategory.{wX} (Sheaf X.smallEtaleTopology AddCommGrpCat.{w})]
  [HasDerivedCategory.{wP} (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})]

private def openChartToIdentity : Scheme.Etale.mk U.ι ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk U.ι (Category.comp_id U.ι)

example (K : DerivedCategory (Sheaf U.toScheme.smallEtaleTopology AddCommGrpCat.{w})) :
    (DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) 1).obj
        ((smallEtaleRightDerivedDirectImage U.ι).obj K) ≅
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{w}).obj
        ((smallEtaleRelativeHypercohomology U.ι 1).obj K) :=
  (smallEtaleHigherDirectImageSheafificationIso U.ι 1).app K

example (I : CochainComplex (Sheaf U.toScheme.smallEtaleTopology AddCommGrpCat.{w}) ℤ)
    [I.IsKInjective] :
    ((smallEtaleRelativeHypercohomology U.ι 1).obj (DerivedCategory.Q.obj I)).map
        (Quiver.Hom.op (V := X.Etale) (openChartToIdentity U)) ≫
        (smallEtaleRelativeHypercohomologyAtIso U.ι I 1 (Scheme.Etale.mk U.ι)).hom =
      (smallEtaleRelativeHypercohomologyAtIso U.ι I 1 (Scheme.Etale.mk (𝟙 X))).hom ≫
        HomologicalComplex.homologyMap
          (smallEtaleRelativeSectionsRestriction U.ι I (openChartToIdentity U)) 1 :=
  smallEtaleRelativeHypercohomologyAtIso_restriction U.ι I 1 (openChartToIdentity U)

example (I : CochainComplex (Sheaf U.toScheme.smallEtaleTopology AddCommGrpCat.{w}) ℤ) :
    (smallEtaleRelativeSectionsRestriction U.ι I (openChartToIdentity U)).f 1 =
      (I.X 1).obj.map
        (Quiver.Hom.op (V := U.toScheme.Etale) ((etaleBaseChange U.ι).map (openChartToIdentity U))) :=
  smallEtaleRelativeSectionsRestriction_f U.ι I (openChartToIdentity U) 1
