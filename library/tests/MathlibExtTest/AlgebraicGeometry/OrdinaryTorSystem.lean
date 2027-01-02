/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OrdinaryTorSystem

/-!
# Tests for the ordinary Tor system

Over the product of two integer rings, the idempotent $(1,0)$ projects onto the first factor
of the regular module. In the integer fibre the tensor action of the unit fixes elements in
negative degree.
-/

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.AlgebraicGeometry.OrdinarySchemeModuleFamilies
open MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGQuasiFunctorModels CochainComplex.HomComplex

attribute [local instance 2000] ModuleCat.instLinear

private abbrev integers := CommAlgCat.of ℤ ℤ

private abbrev pairRing := CommAlgCat.of ℤ (ℤ × ℤ)

example (N : ShuffleAlgebraFunctor ℤ) :
    letI _baseDG := moduleDG pairRing
    let S := ordinary_tor_system N
    let J := S.modules pairRing
    let F := discreteModule pairRing (ModuleCat.of pairRing pairRing)
    let e := J.object F
    let u := (e.inv.f 0).hom ((2, 3) : ℤ × ℤ)
    (e.hom.f 0).hom
      (((J.functor.obj F).toEnrichedFunctor.dgMap 0
        (scalar pairRing N (S.ring pairRing) (1, 0)) : Cochain _ _ 0).v 0 0 rfl u) = (2, 0) := by
  let _baseDG := moduleDG pairRing
  let J := (ordinary_tor_system N).modules pairRing
  let F := discreteModule pairRing (ModuleCat.of pairRing pairRing)
  let e := J.object F
  refine (J.action F (1, 0) 0 ((e.inv.f 0).hom ((2, 3) : ℤ × ℤ))).trans ?_
  have hr : (e.hom.f 0).hom ((e.inv.f 0).hom ((2, 3) : ℤ × ℤ)) = (2, 3) := by
    change ((e.inv ≫ e.hom).f 0).hom ((2, 3) : ℤ × ℤ) = (2, 3)
    rw [e.inv_hom_id]
    rfl
  exact (congrArg (fun t : ℤ × ℤ ↦ (1, 0) * t) hr).trans rfl

example (N : ShuffleAlgebraFunctor ℤ) (P : RightModule ℤ (ringCategory integers N))
    (v : (ringValue integers N P).X (-1)) :
    let T := (ordinary_tor_system N).action integers P
    (ιTensorObj (coefficientAlgebra (ringCategory integers N) PUnit.unit).X
      (ringValue integers N P) 0 (-1) (-1) (zero_add _) ≫ T.map.f (-1)).hom
        (TensorProduct.tmul ℤ (dgId (C := ringCategory integers N) ℤ PUnit.unit) v) = v := by
  let T := (ordinary_tor_system N).action integers P
  refine (T.normalized 0 (-1) (-1) (zero_add _) _ v).trans ?_
  have hi := P.toEnrichedFunctor.dgMap_dgId (op (PUnit.unit : ringCategory integers N))
  erw [dgId_op ℤ (C := ringCategory integers N) PUnit.unit] at hi
  erw [hi, dgId_linearHomComplex, Cochain.ofHom_v]
  rfl
