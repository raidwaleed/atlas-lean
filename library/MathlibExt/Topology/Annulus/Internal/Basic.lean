/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.AnnulusShared
/-!
# Euclidean spaces and unit vectors

The Euclidean spaces of `MathlibExt.Topology.AnnulusShared` under the name `Amb`, and two facts on
unit vectors.
-/

@[expose] public section

namespace MathlibExt.Topology.Annulus.Internal

export MathlibExt.Topology.AnnulusShared (Amb)

-- A nonzero vector divided by its norm is a unit vector: Mathlib's `norm_smul_inv_norm` for
-- real spaces, without the coercion.
theorem norm_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  simpa using norm_smul_inv_norm (𝕜 := ℝ) hx

-- Unit vectors are nonzero.
theorem ne_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {x : E} (hx : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)

end MathlibExt.Topology.Annulus.Internal
