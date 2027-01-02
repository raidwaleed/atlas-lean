/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedDeterminantTransport
import Mathlib.Data.ZMod.Basic

open CategoryTheory DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
open MathlibExt.AlgebraicGeometry.BoundedDeterminantTransportModels
open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

attribute [local instance] HasDerivedCategory.standard

example : Nonempty (TransportSystem (ZMod 1)) := ⟨boundedTransport (ZMod 1)⟩

variable {R : Type} [CommRing R] (A B C : Presentation R)

example (f : A.complex.cochain ≅ B.complex.cochain) (g : B ⟶ C) :
    (boundedTransport R).map A C ((Q.mapIso f : A ⟶ B) ≫ g) =
      determinantIso R A.complex B.complex f ≪≫ (boundedTransport R).map B C g := by
  rw [TransportSystem.composition, TransportSystem.cochain_normalization]

example (f : derivedObject R A ≅ derivedObject R B) :
    (boundedTransport R).map A B f ≪≫ (boundedTransport R).map B A f.symm = Iso.refl _ := by
  rw [← TransportSystem.composition]
  change (boundedTransport R).map A A (f ≪≫ f.symm) = _
  rw [Iso.self_symm_id]
  exact (boundedTransport R).identity A
