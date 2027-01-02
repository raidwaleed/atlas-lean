/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedDeterminantLoops

open CategoryTheory DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] [ProjectiveSources R]
  (A B : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)

example (u : A.obj ≅ A.obj) :
    derivedCharacter A u * derivedCharacter A u.symm = 1 := by
  rw [← derivedCharacter_trans, Iso.self_symm_id, derivedCharacter_refl]

example (e : A.obj ≅ B.obj) (a : A.cochain ≅ A.cochain) :
    derivedCharacter B (e.symm ≪≫ Q.mapIso a ≪≫ e) = character A a := by
  rw [derivedCharacter_conj, derivedCharacter_strict]
