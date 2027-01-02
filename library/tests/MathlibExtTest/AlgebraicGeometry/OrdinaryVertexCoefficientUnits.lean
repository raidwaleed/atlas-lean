/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits

/-! # Extension of the vertex complex and its value on a generator -/

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits
open scoped Simplicial

universe u

example {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} (S : AffineScalarSystem N)
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) {C : OrdinaryCoefficientSource N A}
    {C' : OrdinaryCoefficientSource N B} (V : OrdinaryModuleSource C) (V' : OrdinaryModuleSource C')
    {R : DGFrame k (oppositeCategory (scalarCategory k))}
    (r : ScalarFramePoint R) (P : StrictPerfectSystem N S)
    (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) (n : ℤ)
    (x : (vertexOrdinaryComplex r P A V E).X n) :
    let M := vertexModule r P B (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)
    ((V'.underlyingIso.hom.app M).f n).hom
      (((ordinary S f V V' r P E).map.f n).hom
        ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom.toRingHom).hom x)) =
      ((restrictedCoefficientValueIso S f M).hom.f n).hom
        (cochainEval k (((V.underlyingIso.hom.app (vertexModule r P A E)).f n).hom x) 0 n
          (add_zero n) (DGFunctor.dgApp k (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
            0 (op PUnit.unit) (P.unit _ _ (ordinaryAlgebras.map f) (E.obj r.point)))) :=
  (ordinary S f V V' r P E).unit_eq n x
