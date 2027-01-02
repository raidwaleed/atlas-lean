/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.Hessian

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- For curl-free compactly supported fields the energy only sees the divergence.
example {D : Set E} {g : E → E} (hD : IsCompact D) (hg : ContDiff ℝ 2 g)
    (hs : ∀ x ∉ D, g x = 0) (hc : ∀ x, planeCurl g x = 0) :
    (∫ x in D, planeEnergy g x) = ∫ x in D, divergence ℝ g x ^ 2 := by
  simpa [hc] using integral_plane_energy hD hg hs

-- The identity velocity map gives a bound for the absolute trace itself.
example (R : ℝ) :
    ∃ B : ℝ, ∀ c : E → ℝ, ContDiff ℝ 2 c → ContDiff ℝ 2 (gradient c) →
      (∀ x, ‖gradient c x‖ ≤ R) → (∀ x, |Δ c x| ≤ R) →
      (∫ x in Metric.closedBall (0 : E) 1, |divergence ℝ (gradient c) x|) ≤ B := by
  simpa using velocity_trace_bound (A := id) zero_lt_one R contDiff_id

end FluxLimitedChemotaxis
