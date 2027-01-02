/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FreeDeterminantVolumes

open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

variable (R : Type) [CommRing R]

example : ((volumeEquiv (Pi.basisFun R (Fin 0))).symm 1).val = 1 := by
  simp [ExteriorAlgebra.ιMulti_apply]

example (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) (x : determinantModule R (Fin 2 → R)) :
    determinantEquiv e x = LinearMap.det e.toLinearMap • x :=
  determinantEquiv_apply_of_basis (Pi.basisFun R (Fin 2)) e x
