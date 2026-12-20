/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundNorwoodPooleLaidacker1992Holds

/-!
# A test of the Norwood–Poole–Laidacker bound

The bound gives a convex universal cover of area strictly less than `7 / 25`.
-/

namespace MathlibExtTest.Geometry
namespace MoserConvexWormCoverConstantUpperBoundNorwoodPooleLaidacker1992Holds

open MeasureTheory MoserConvexWormCoverConstant

example : ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧ volume Ω < ENNReal.ofReal (7 / 25) := by
  have h : convexWormCoverConstant < 7 / 25 :=
    lt_of_le_of_lt upperBoundNorwoodPooleLaidacker1992_holds (by norm_num)
  have hinf : convexCoverAreaInfimum < ENNReal.ofReal (7 / 25) := by
    rw [← ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, harea⟩ := sInf_lt_iff.mp hinf
  exact ⟨Ω, hΩ, harea⟩

end MoserConvexWormCoverConstantUpperBoundNorwoodPooleLaidacker1992Holds

end MathlibExtTest.Geometry
