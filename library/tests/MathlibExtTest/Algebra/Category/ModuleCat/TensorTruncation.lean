/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.TensorTruncation

/-! # Degenerate end terms of tensor-exact sequences -/

variable {A X Y : Type} [CommRing A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y]

example [Module.Flat A X] [Module.Flat A Y] : Module.Flat A (X × Y) :=
  Module.Flat.of_prod_factors

example [Module.Flat A X] (π : X →ₗ[A] Y) (hπ : Function.Bijective π) : Module.Flat A Y := by
  apply Module.Flat.of_exact_rTensor (LinearMap.id (R := A) (M := X)) 0 π hπ.2
  · intro x
    rw [← map_zero π, hπ.1.eq_iff]
    simp [eq_comm]
  · intro V _ _ x
    simp
