/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DeterminantLineScalars

open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

variable {R : Type} [CommRing R]

example (u : Rˣ) : lineScalar (LinearEquiv.smulOfUnit u : R ≃ₗ[R] R) = u :=
  lineScalar_eq _ _ fun _ => rfl

example (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (K : Completion R M) : Module.Invertible R (determinantModule R M) :=
  Module.Invertible.left K.trivialization
