/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeScalarUnitEvaluation

/-!
# Evaluation of cochains out of the tensor unit

Check that the comparison sends the cochain built from a map `R ⟶ K.X n` to the value of that
map at `1`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.DerivedOrientationModels

universe u

variable (R : Type u) [CommRing R] (K : Cochains R)

/-- The cochain of degree `n` given by a map `g : R ⟶ K.X n` is sent to `g 1`. -/
example (n : ℤ) (g : 𝟙_ (ModuleCat.{u} R) ⟶ K.X n) :
    ((nativeScalarUnitEvaluation R K).comparison.hom.f n).hom
      (Cochain.fromSingleMk g (zero_add n)) = g.hom (1 : R) := by
  rw [(nativeScalarUnitEvaluation R K).normalized, Cochain.fromSingleMk_v]
  simp
