/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedProjectiveSums

open CategoryTheory CategoryTheory.Limits DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
  (A B : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)

noncomputable example (h : IsZero B.obj) : Homotopy (A.proj B ≫ A.incl B) (𝟙 _) := by
  apply (A.prod B).homotopyOfMapEq (A.prod B)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (A.stabilize B h).inv_hom_id
