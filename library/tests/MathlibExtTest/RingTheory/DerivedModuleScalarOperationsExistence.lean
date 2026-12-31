/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CellularFlat
import MathlibExt.RingTheory.DerivedModuleScalarOperationsExistence

/-!
# Tests for the existence of derived scalar extension and derived tensor products

The instances are found in every universe. The derived tensor product of two complexes is their
total tensor product once the first one is replaced by a cellular resolution. In particular the
derived tensor product with an acyclic complex vanishes.
-/

noncomputable section

namespace MathlibExtTest.RingTheory.DerivedModuleScalarOperationsExistence

open CategoryTheory CategoryTheory.Limits
open MathlibExt MathlibExt.CellularResolution MathlibExt.BifunctorColimits
open MathlibExt.RingTheory.DerivedModuleScalarOperations
open MathlibExt.RingTheory.DerivedModuleScalarOperations.Internal

universe u

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

example : HasTensor A := inferInstance

example : HasTensor ℤ := inferInstance

example {B : Type u} [CommRing B] (f : A →+* B) : HasExtension f := inferInstance

example : HasExtension (Int.castRingHom (ZMod 2)) := inferInstance

-- The derived tensor product of two complexes, computed with a resolution of the first one.
def tensorIso (K L : Cochains A) :
    (tensor A).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (T (tensorBifunctor A) ((res (gen A)).obj K) L) :=
  have : QuasiIso ((ρ (gen A)).app K) := quasiIso_ρ (gen A) epi_of_lift K
  have h := isIso_tensorCounit_of_cell (cell_res (gen A) K) L
  (tensor A).mapIso ((asIso (DerivedCategory.Q.map ((ρ (gen A)).app K))).symm.prod (Iso.refl _)) ≪≫
    @asIso _ _ _ _ _ h

-- The derived tensor product with an acyclic complex is zero.
example (K L : Cochains A) (hL : L.Acyclic) :
    IsZero ((tensor A).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) :=
  ((RightDerivedKInjective.isZero_Q_obj_iff _).2 (CellularFlat.acyclic_of_cell (tensorBifunctor A)
    (cell_res (gen A) K) hL)).of_iso (tensorIso A K L)

end MathlibExtTest.RingTheory.DerivedModuleScalarOperationsExistence
