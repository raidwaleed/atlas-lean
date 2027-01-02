/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.Mixing

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

example (f : E → ℝ) (T δ : ℝ) : weight 1 512 1 T δ f T 0 = 0 := by
  rw [weight_terminal zero_lt_one (by norm_num)]
  rfl

-- At the join the upper age takes its plateau value.
example (v δ T : ℝ) :
    endAge v δ T (T - FluxLimitedChemotaxis.halfAge v) =
      δ + FluxLimitedChemotaxis.halfAge v := by
  simp [endAge]

-- Monotonicity along nonnegative radii applies from the center.
example (r : ℝ) (hr : 0 ≤ r) : travelTime 1 512 0 ≤ travelTime 1 512 r :=
  travelTime_mono zero_lt_one (by norm_num) le_rfl hr

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
