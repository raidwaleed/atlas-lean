/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.LocalMass

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- All masses on the closed unit disk have a common upper bound even though the
-- evolution only gives time continuity at each fixed spatial point.
example {a b L : ℝ} {u q : ℝ → E → ℝ} {V : ℝ → E → E}
    (hu : Evolution (Metric.closedBall 0 2) a b L u V q) :
    ∃ B : ℝ, ∀ s ∈ Icc a b, (∫ x in Metric.closedBall (0 : E) 1, u s x) ≤ B :=
  local_mass_bound (by norm_num : (0 : ℝ) < 2) (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by norm_num)) hu

-- The bound may also be used on a singleton time interval.
example {s L d : ℝ} {u q : ℝ → E → ℝ} {V : ℝ → E → E}
    (hu : Evolution (Metric.closedBall 0 d) s s L u V q)
    {K : Set E} (hK : IsCompact K) (hd : 0 < d) (hs : K ⊆ Metric.ball 0 d) :
    ∃ B : ℝ, (∫ x in K, u s x) ≤ B := by
  obtain ⟨B, hB⟩ := local_mass_bound hd hK hs hu
  exact ⟨B, hB s (left_mem_Icc.mpr le_rfl)⟩

end FluxLimitedChemotaxis
