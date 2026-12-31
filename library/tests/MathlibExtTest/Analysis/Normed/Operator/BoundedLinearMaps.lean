/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Checks for bounded linear operators and their operator norm
-/

open MathlibExt.Analysis

namespace MathlibExtTest.Analysis.Normed.Operator

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

-- The bound may be zero, even though Mathlib asks for a positive bound.
example : (fun _ : X ↦ (0 : Y)) ∈ boundedLinearOperators 𝕜 X Y :=
  ⟨(0 : X →ₗ[𝕜] Y).isLinear, 0, le_rfl, by simp⟩

-- The supremum recovers the norm of every bundled continuous linear map.
example (S : X →L[𝕜] Y) :
    operatorNorm (𝕜 := 𝕜) ⟨S, mem_boundedLinearOperators_iff.mpr S.isBoundedLinearMap⟩ = ‖S‖ := by
  rw [operatorNorm_eq_norm]
  rfl

-- The closed ball still contains zero when the unit sphere is empty.
example [Subsingleton X] (T : boundedLinearOperators 𝕜 X Y) : operatorNorm T = 0 := by
  have h : (mem_boundedLinearOperators_iff.mp T.property).toContinuousLinearMap =
      (0 : X →L[𝕜] Y) := by
    ext x
    rw [Subsingleton.elim x 0]
    simp
  rw [operatorNorm_eq_norm, h, norm_zero]

end MathlibExtTest.Analysis.Normed.Operator
