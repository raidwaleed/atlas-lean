/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HomotopyDeterminant

open CategoryTheory MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

variable {R : Type} [CommRing R] [ProjectiveSources R]
  (C : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)

example (e : C.cochain ≅ C.cochain) (h : Homotopy (𝟙 C.cochain) 0) :
    character C e = 1 := by
  apply character_of_homotopy
  have he : Homotopy e.hom 0 := by simpa using h.compLeft e.hom
  exact he.trans h.symm
