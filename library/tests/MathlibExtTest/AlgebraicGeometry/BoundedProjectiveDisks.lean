/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedProjectiveDisks

open CategoryTheory CategoryTheory.Limits DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (Z : Family R)

noncomputable example : Homotopy (𝟙 Z.disk.cochain) 0 := by
  apply Z.disk.homotopyOfMapEq Z.disk
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact Z.disk_zero.eq_of_src _ _
