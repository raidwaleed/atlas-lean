/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.StrictDeterminantIsomorphisms

open CategoryTheory MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

variable {R : Type} [CommRing R]
  (C D : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)

example (e : C.cochain ≅ D.cochain) :
    determinantIso R C D e ≪≫ determinantIso R D C e.symm = Iso.refl _ := by
  rw [← determinantIso_trans, Iso.self_symm_id, determinantIso_refl]
