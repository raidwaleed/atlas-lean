/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LebesgueUniversalCoveringConstantBbg2015ApproximateUpperBoundHolds

/-! # Tests for the Baez–Bagdasaryan–Gibbs upper bound -/

namespace MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantBbg2015ApproximateUpperBoundHolds

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

private theorem strict_bound :
    lebesgueUniversalCoveringConstant < ENNReal.ofReal 0.844115297128419060 := by
  obtain ⟨b, _, hhi, hb⟩ := bbg2015ApproximateUpperBound_holds
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hhi)

example : lebesgueUniversalCoveringConstant < ENNReal.ofReal 0.844116 :=
  strict_bound.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧
    ENNReal.ofReal (Real.pi / 4) ≤ planarArea Ω ∧
      planarArea Ω < ENNReal.ofReal 0.844115297128419060 := by
  obtain ⟨Ω, hΩ, harea⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, hΩ, harea ▸ trivialUnitDiskLowerBound_holds, harea ▸ strict_bound⟩

end MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantBbg2015ApproximateUpperBoundHolds
