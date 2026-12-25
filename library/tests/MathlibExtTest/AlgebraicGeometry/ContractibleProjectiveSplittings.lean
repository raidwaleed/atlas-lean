/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ContractibleProjectiveSplittings

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

variable {R : Type} [CommRing R] (Z : Family R)

noncomputable example (i : ℤ) :
    Z.disk.cochain.X i ≃ₗ[R] (Z.disk.cycleFamily Z.disk_zero).X i ×
      (Z.disk.cycleFamily Z.disk_zero).X (i + 1) :=
  ((HomologicalComplex.eval _ _ i).mapIso (Z.disk.diskIso Z.disk_zero)).toLinearEquiv
