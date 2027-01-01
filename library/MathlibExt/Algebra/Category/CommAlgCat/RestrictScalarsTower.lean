/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.RestrictScalars
public import Mathlib.Algebra.Algebra.Tower

/-!
# Scalar-tower coordinates for native restriction

Restricting a structural scalar action retains the independently supplied
compatible ground action. The identity carrier map gives the canonical
algebra isomorphism, with no equality of algebra structures required as input.
All ring and algebra carrier universes remain independent.
-/

@[expose] public section
noncomputable section
open CategoryTheory

universe u v w

namespace CommAlgCat

variable (R : Type u) (S : Type v) (A : Type w)
  [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

/-- The actual structural restriction and the original compatible ground algebra have the same carrier. -/
def restrictScalarsTowerIso :
    (restrictScalars.{u, v, w} (algebraMap R S)).obj (CommAlgCat.of S A) ≅ CommAlgCat.of R A := by
  let e : ((restrictScalars.{u, v, w} (algebraMap R S)).obj (CommAlgCat.of S A)) ≃ₐ[R] A :=
    AlgEquiv.ofRingEquiv (RingEquiv.refl A) (by
      intro r
      change algebraMap S A (algebraMap R S r) = algebraMap R A r
      exact (IsScalarTower.algebraMap_apply R S A r).symm)
  exact CommAlgCat.isoMk e

/-- The canonical scalar-tower comparison retains every original algebra element. -/
theorem restrictScalarsTowerIso_hom_apply (a : A) :
    (restrictScalarsTowerIso R S A).hom.hom a = a := rfl.symm

/-- The inverse comparison also retains the original algebra element. -/
theorem restrictScalarsTowerIso_inv_apply (a : A) :
    (restrictScalarsTowerIso R S A).inv.hom a = a := rfl.symm

end CommAlgCat
