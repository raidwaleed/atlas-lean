/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.ModifiedGaussian

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- The differential inequality includes the largest admissible age and drift.
example {v : ℝ} (hv : 0 < v) (x V : E) (hV : ‖V‖ = v) :
    deriv (fun s ↦ mixingKernel v s x) (2 * halfAge v) ≤
      Δ (mixingKernel v (2 * halfAge v)) x +
        inner ℝ (gradient (mixingKernel v (2 * halfAge v)) x) V :=
  mixingKernel_drift hv (mul_pos zero_lt_two (halfAge_pos hv)) le_rfl x V hV.le

-- The center value remains positive at the later interval's left endpoint.
example {v : ℝ} (hv : 0 < v) : 0 < mixingKernel v (halfAge v) 0 := by
  have h := mixingKernel_floor hv (le_refl _) (le_mul_of_one_le_left (halfAge_pos hv).le
    one_le_two) (z := 0) (by simp; positivity)
  exact lt_of_lt_of_le (by have := kernelFloor_pos; positivity) h

end FluxLimitedChemotaxis
