/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality.Normalized
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Composition of normalized Hochschild maps over a torsion module

The polynomial algebra acts on the lift of ZMod 4 by evaluation at zero.
Multiplication by two and three induce the original maps of normalized
Hochschild complexes, with the stated composite on coefficients.
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct MonoidalCategory
namespace CoefficientMapFunctorialityTest
private abbrev A := Polynomial ℤ
private abbrev M := ULift.{1} (ZMod 4)
local instance : Module A M :=
  Module.compHom M (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 0)
local instance : MonoidalCategoryStruct (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 1} (R := ℤ)
local instance : MonoidalCategory (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 1} (R := ℤ)
local instance : MonoidalPreadditive (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 1} (R := ℤ)

private def doubleA : M →ₗ[A] M := (2 : A) • LinearMap.id
private def tripleA : M →ₗ[A] M := (3 : A) • LinearMap.id
private def double : M →ₗ[ℤ] M := doubleA.restrictScalars ℤ
private def triple : M →ₗ[ℤ] M := tripleA.restrictScalars ℤ
private theorem double_compatible (a : A) (m : M) :
    double (a • m) = (AlgHom.id ℤ A) a • double m := doubleA.map_smul a m
private theorem triple_compatible (a : A) (m : M) :
    triple (a • m) = (AlgHom.id ℤ A) a • triple m := tripleA.map_smul a m

private theorem actual_normalized_composition :
    ModuleCat.Algebra.Hochschild.Symmetric.normalizedCoefficientMap (AlgHom.id ℤ A)
        double double_compatible ≫
      ModuleCat.Algebra.Hochschild.Symmetric.normalizedCoefficientMap (AlgHom.id ℤ A)
        triple triple_compatible =
    ModuleCat.Algebra.Hochschild.Symmetric.normalizedCoefficientMap
      ((AlgHom.id ℤ A).comp (AlgHom.id ℤ A)) (triple.comp double)
      (fun a m => (congrArg triple (double_compatible a m)).trans
        (triple_compatible ((AlgHom.id ℤ A) a) (double m))) :=
  ModuleCat.Algebra.Hochschild.Symmetric.normalizedCoefficientMap_comp
    (AlgHom.id ℤ A) (AlgHom.id ℤ A) double triple double_compatible triple_compatible

end CoefficientMapFunctorialityTest
