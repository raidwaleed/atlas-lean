/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.TransportBarrier

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- The joining time belongs to the region where both contributions vanish.
example (θ T : ℝ) :
    transport 1 512 θ T (T - FluxLimitedChemotaxis.halfAge 1) = 0 ∧
    transportRate 1 512 θ T (T - FluxLimitedChemotaxis.halfAge 1) = 0 :=
  transport_late zero_lt_one (by norm_num) θ (by simp)

-- On the initial disk the lower bound holds even at the time threshold.
example (L : ℝ) (x : E) (hx : ‖x‖ ≤ L) :
    let t := 2 * (travelTime 1 512 L + 4 * FluxLimitedChemotaxis.halfAge 1)
    transportGain * (t / 2) ≤ transport 1 512 1 t 0 x := by
  intro t
  simpa using transport_lower zero_lt_one (by norm_num : (0 : ℝ) < 512) zero_le_one
    (le_refl t) hx

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
