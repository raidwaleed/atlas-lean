/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.AgeIntegral

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- A degenerate age interval gives the zero test.
example (v a : ℝ) (f : E → ℝ) (x : E) : ageIntegral v f a a x = 0 := by
  simp [ageIntegral]

-- Dropping the drift recovers the Laplacian inequality.
example {v : ℝ} (hv : 0 < v) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hp : ∀ y, 0 ≤ f y)
    (x : E) :
    mixed v f (2 * halfAge v) x - mixed v f (halfAge v) x ≤
      Δ (ageIntegral v f (halfAge v) (2 * halfAge v)) x := by
  simpa using ageIntegral_drift hv hf hp (halfAge_pos hv)
    (le_mul_of_one_le_left (halfAge_pos hv).le one_le_two) le_rfl x 0 (by simpa using hv.le)

end FluxLimitedChemotaxis
