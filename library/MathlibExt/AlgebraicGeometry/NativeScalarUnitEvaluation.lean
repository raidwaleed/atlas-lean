/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedScalarUnitModels
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Evaluating Hom complexes out of the cochain tensor unit

For a cochain complex `K` of `R`-modules, a cochain of degree `n` from the tensor unit (the
single complex `R` in degree `0`) to `K` is a map `R ⟶ K.X n`, hence an element of `K.X n` by
evaluation at `1`. These identifications commute with the differentials, so the Hom complex
from the tensor unit to `K` is isomorphic to `K`.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedOrientationModels

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.DerivedScalarUnitModels
open CochainComplex CochainComplex.HomComplex

universe u

/-- Cochains of degree `n` from the cochain tensor unit to `K`, identified with `K.X n` by
evaluation at `1`. -/
def unitCochainEquiv {R : Type u} [CommRing R] (K : Cochains R) (n : ℤ) :
    Cochain (𝟙_ (Cochains R)) K n ≃ₗ[R] K.X n :=
  (Cochain.fromSingleLinearEquiv (R := R) (X := 𝟙_ (ModuleCat.{u} R)) (K := K)
      (p := 0) (q := n) (zero_add n)).trans
    ((ModuleCat.homLinearEquiv (S := R)).trans (LinearMap.ringLmapEquivSelf R R (K.X n)))

/-- The identification sends a cochain to the value at `1` of its map out of the unit. -/
lemma unitCochainEquiv_apply {R : Type u} [CommRing R] (K : Cochains R) (n : ℤ)
    (f : Cochain (𝟙_ (Cochains R)) K n) :
    unitCochainEquiv K n f = (Cochain.fromSingleEquiv (zero_add n) f).hom (1 : R) :=
  rfl

/-- The Hom complex from the cochain tensor unit to `K` is isomorphic to `K`, by evaluating
each homogeneous cochain on the unit element `1` in degree `0`. -/
def nativeScalarUnitEvaluation (R : Type u) [CommRing R]
    (C : Cochains R) : UnitEvaluationModel C where
  comparison := HomologicalComplex.Hom.isoOfComponents
    (fun n => (unitCochainEquiv C n).toModuleIso)
    (fun i j _ => by
      ext f
      obtain ⟨g, rfl⟩ := Cochain.fromSingleMk_surjective f i (zero_add i)
      change (C.d i j).hom (unitCochainEquiv C i (Cochain.fromSingleMk g (zero_add i))) =
        unitCochainEquiv C j (δ i j (Cochain.fromSingleMk g (zero_add i)))
      rw [Cochain.δ_fromSingleMk g (zero_add i) j j (zero_add j), unitCochainEquiv_apply,
        unitCochainEquiv_apply, Cochain.fromSingleEquiv_fromSingleMk,
        Cochain.fromSingleEquiv_fromSingleMk]
      rfl)
  normalized _ _ := rfl

end MathlibExt.AlgebraicGeometry.DerivedOrientationModels
