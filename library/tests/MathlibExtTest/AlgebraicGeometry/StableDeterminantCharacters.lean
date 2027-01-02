/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.StableDeterminantCharacters

open CategoryTheory DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] [ProjectiveSources R]
  (A : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R) (F : Family R)

example (e : A.cochain ≅ A.cochain) :
    character (A.prod F.disk) (Complex.prodIso e (Iso.refl _)) = character A e := by
  rw [character_prod, character_refl, mul_one]

example :
    Nonempty (determinantObject R A ≅ determinantObject R (A.prod F.disk)) :=
  nonempty_determinantIso _ _ (A.stabilize _ F.disk_zero)
