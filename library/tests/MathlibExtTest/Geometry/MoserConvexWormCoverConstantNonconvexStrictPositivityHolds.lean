/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantNonconvexStrictPositivityHolds

/-!
# Tests for positivity of the nonconvex worm cover constant

Every universal cover satisfies a common positive area bound, and the convex worm cover
constant is positive as well.
-/

open MeasureTheory MoserConvexWormCoverConstant

namespace MathlibExtTest.Geometry.MoserConvexWormCoverConstantNonconvexStrictPositivityHolds

example : ∃ ε : ℝ, 0 < ε ∧ ∀ Ω : Set ℂ, IsUniversalCover Ω → ENNReal.ofReal ε ≤ volume Ω := by
  refine ⟨nonconvexWormCoverConstant, nonconvexStrictPositivity_holds, fun Ω hΩ => ?_⟩
  rw [nonconvexWormCoverConstant, ENNReal.ofReal_toReal coverAreaInfimum_ne_top]
  exact sInf_le (s := coverAreas) ⟨Ω, hΩ, rfl⟩

example : 0 < convexWormCoverConstant :=
  lt_of_lt_of_le nonconvexStrictPositivity_holds nonconvex_le_convex

end MathlibExtTest.Geometry.MoserConvexWormCoverConstantNonconvexStrictPositivityHolds
