/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.DiskWeight
import Mathlib.Tactic.NormNum

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

example : diskWeight 2 0 = 64 := by norm_num [diskWeight]

-- The estimate covers the join where the weight vanishes.
example {x : E} (hx : ‖x‖ = 1) :
    ‖gradient (diskWeight 1) x‖ ≤ Δ (diskWeight 1) x := by
  have h := diskWeight_inequality zero_lt_one 1 x
  have hz : diskWeight 1 x = 0 := by simp [diskWeight, hx]
  simpa [hz, sub_nonneg] using h

example {x : E} (hx : ‖x‖ < 2) : 0 < diskWeight 2 x :=
  diskWeight_pos (by simpa [Metric.mem_ball] using hx)

end FluxLimitedChemotaxis
