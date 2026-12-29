/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalCoefficientMapSystem

/-! # The coefficient system uses the tilde map of its own ordinary map -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open scoped Simplicial

universe u

noncomputable example (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (P : StrictPerfectSystem N S) (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
    (L : EtalePullbackSystem O) (Z : OrdinaryComplexSourceSystem r P O L)
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
    let D := classical_coefficient_map_system k N S R r P O L Z
    EtaleCoefficientMapSource L (CommRingCat.ofHom f.hom.toRingHom) (Z.etale A) (Z.etale B)
      (tildeCoefficientMap (D.tilde f) (D.ordinary f E).map) :=
  (classical_coefficient_map_system k N S R r P O L Z).etale f E
