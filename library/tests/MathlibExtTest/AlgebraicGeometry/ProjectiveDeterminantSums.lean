/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProjectiveDeterminantSums

open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
open scoped TensorProduct

variable (R : Type) [CommRing R]

example (x y : determinantModule R R) :
    (wedgeEquiv R R R (x ⊗ₜ[R] y)).val =
      ExteriorAlgebra.map (LinearMap.inl R R R) x.val *
        ExteriorAlgebra.map (LinearMap.inr R R R) y.val := by
  rw [wedgeEquiv_apply]
  rfl

example (M : Type) [AddCommGroup M] [Module R M] [Module.Projective R M] [Module.Finite R M]
    (e : M ≃ₗ[R] M) (x y : determinantModule R M) :
    determinantEquiv (e.prodCongr e) (wedgeEquiv R M M (x ⊗ₜ[R] y)) =
      wedgeEquiv R M M (determinantEquiv e x ⊗ₜ[R] determinantEquiv e y) := by
  rw [wedgeEquiv_apply, determinantEquiv_prod, wedgeEquiv_apply]
