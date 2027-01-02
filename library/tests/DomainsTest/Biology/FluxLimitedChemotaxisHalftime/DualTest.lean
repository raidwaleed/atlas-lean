/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.DualTest

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- A unit weight recovers the mass lower bound on the original closed disk.
example {u : ℝ → E → ℝ} {M L κ : ℝ} (h : IsInitialRho1 u M L κ) (hc : Continuous (u 0))
    (hp : ∀ x, 0 ≤ u 0 x) : M ≤ ∫ x in Metric.closedBall (0 : E) L, u 0 x := by
  simpa using h.weighted hc hp zero_le_one le_rfl
    (continuous_const (y := (1 : ℝ))) (fun _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
