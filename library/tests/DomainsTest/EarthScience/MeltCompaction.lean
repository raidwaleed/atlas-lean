/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.EarthScience.MeltCompaction
import Mathlib.Tactic.NormNum

/-!
# Tests for the bulk-only compaction length

The compaction length takes the second displayed form `√(k₀ * ζ / μ)`, evaluates on small numbers,
and is positive for positive permeability, bulk viscosity and melt viscosity.
-/

namespace Domains.EarthScience.MeltCompactionTest

open Domains.EarthScience.MeltCompaction

/-- The two displayed forms agree: `√(K₀ * ζ) = √(k₀ * ζ / μ)`. -/
example (k₀ ζ μ : ℝ) : bulkOnlyCompactionLength k₀ ζ μ = √(k₀ * ζ / μ) := by
  unfold bulkOnlyCompactionLength mobility
  rw [div_mul_eq_mul_div]

/-- Permeability `6` and melt viscosity `3` give the mobility `2`. -/
example : mobility 6 3 = 2 := by
  norm_num [mobility]

/-- Permeability `2`, bulk viscosity `8` and melt viscosity `1` give the length `4`. -/
example : bulkOnlyCompactionLength 2 8 1 = 4 := by
  unfold bulkOnlyCompactionLength mobility
  rw [show (2 : ℝ) / 1 * 8 = 4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The compaction length is positive for positive permeability, bulk viscosity and melt
viscosity. -/
example {k₀ ζ μ : ℝ} (hk : 0 < k₀) (hζ : 0 < ζ) (hμ : 0 < μ) :
    0 < bulkOnlyCompactionLength k₀ ζ μ :=
  Real.sqrt_pos.mpr (mul_pos (div_pos hk hμ) hζ)

end Domains.EarthScience.MeltCompactionTest
