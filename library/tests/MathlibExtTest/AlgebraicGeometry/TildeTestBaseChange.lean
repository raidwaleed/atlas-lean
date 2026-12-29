/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.TildeTestBaseChange

/-! # Restriction of an individual section through a coefficient map -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.TildeTestBaseChange

universe u

example {A B : CommRingCat.{u}} {f : A ⟶ B}
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (a : ((Scheme.Modules.pullback (Spec.map f)).mapHomologicalComplex (.up ℤ)).obj
      (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K) ⟶
        ((tilde.functor B).mapHomologicalComplex (.up ℤ)).obj K')
    (n : ℤ) {U V : (Spec A).Etale} (d : U ⟶ V)
    (s : Γ((Scheme.Modules.pullback V.hom).obj ((tilde.functor A).obj (K.X n)), ⊤)) :
    tildeCoefficientMapAtTest a n U (zarEtaleRestriction A (K.X n) d s) =
      zarEtaleRestriction B (K'.X n) ((etaleBaseChange (Spec.map f)).map d)
        (tildeCoefficientMapAtTest a n V s) :=
  ConcreteCategory.congr_hom (restriction a n d) s
