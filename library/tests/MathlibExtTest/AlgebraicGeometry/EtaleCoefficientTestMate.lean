/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EtaleCoefficientTestMate

/-! # The value of the adjunction mate on an arbitrary test section -/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.EtaleCoefficientTestMate

universe u

example {O : ∀ X : Scheme.{u}, EtaleStructureSource X} (L : EtalePullbackSystem O)
    {A B : CommRingCat.{u}} {f : A ⟶ B} (J : AffineEtaleModuleSource O A)
    (J' : AffineEtaleModuleSource O B)
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (a : ((Scheme.Modules.pullback (Spec.map f)).mapHomologicalComplex (.up ℤ)).obj
      (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K) ⟶
        ((tilde.functor B).mapHomologicalComplex (.up ℤ)).obj K')
    (n : ℤ) (U : (Spec A).Etale) (s : ((associatedEtaleComplex J K).X n).val.obj (op U)) :
    ((J'.testIso ((etaleBaseChange (Spec.map f)).obj U)).hom.app (K'.X n)).hom
      ((((etaleCoefficientMate (L := L) f (etale L J J' a).map).f n).val.app (op U)).hom s) =
        tildeCoefficientMapAtTest a n U (((J.testIso U).hom.app (K.X n)).hom s) :=
  (etale L J J' a).normalized n U s
