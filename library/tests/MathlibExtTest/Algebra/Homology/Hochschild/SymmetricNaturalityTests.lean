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

import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum

/-!
# Actual torsion coefficient maps in symmetric Hochschild chains

The algebra is Polynomial ℤ and the coefficient is ULift (ZMod 4), acted
on by evaluation at zero. The coefficient map is multiplication by the
polynomial scalar three. It sends the nonzero coefficient three to one.
The original coefficient-first tensor and native normalization maps are used.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct MonoidalCategory

namespace MathlibExtTest.HochschildSymmetricNaturality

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

private def tripleA : M →ₗ[A] M := (3 : A) • LinearMap.id
private def triple : M →ₗ[ℤ] M := tripleA.restrictScalars ℤ

private theorem triple_compatible (a : A) (m : M) :
    triple (a • m) = (AlgHom.id ℤ A) a • triple m :=
  tripleA.map_smul a m
private def regularMap : ULift.{1} A →ₗ[ℤ] ULift.{1} A :=
  ModuleCat.Algebra.Hochschild.Symmetric.regularCoefficientMap
    (AlgHom.id ℤ A).toNonUnitalAlgHom

private theorem regularMap_compatible (a : A) (m : ULift.{1} A) :
    regularMap (a • m) = (AlgHom.id ℤ A) a • regularMap m :=
  ModuleCat.Algebra.Hochschild.Symmetric.regularCoefficientMap_smul
    (AlgHom.id ℤ A).toNonUnitalAlgHom a m

-- The actual shuffle is compatible with this nonzero coefficient transformation.
example :
    HomologicalComplex.tensorHom
        (ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
          (AlgHom.id ℤ A) regularMap regularMap_compatible)
        (ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
          (AlgHom.id ℤ A) triple triple_compatible) ≫
      ModuleCat.Algebra.Hochschild.Symmetric.pairing ℤ A M =
    ModuleCat.Algebra.Hochschild.Symmetric.pairing ℤ A M ≫
      ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
        (AlgHom.id ℤ A) triple triple_compatible :=
  ModuleCat.Algebra.Hochschild.Symmetric.pairing_naturality
    (AlgHom.id ℤ A) triple triple_compatible

-- The actual raw coefficient map and actual normalized quotient map form their original square.
example :
    ModuleCat.Algebra.Hochschild.Symmetric.normalizationProjection ℤ A M ≫
        ModuleCat.Algebra.Hochschild.Symmetric.normalizedCoefficientMap
          (AlgHom.id ℤ A) triple triple_compatible =
      ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
        (AlgHom.id ℤ A) triple triple_compatible ≫
          ModuleCat.Algebra.Hochschild.Symmetric.normalizationProjection ℤ A M :=
  ModuleCat.Algebra.Hochschild.Symmetric.normalizationProjection_coefficientMap
    (AlgHom.id ℤ A) triple triple_compatible

end MathlibExtTest.HochschildSymmetricNaturality
