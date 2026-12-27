/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.DeficitTest
import Mathlib.Tactic.NormNum

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- The value and slope vanish at the join. Above it the slope need not be one.
example : HasDerivAt (deficit 1) 0 1 := by
  simpa [deficitSlope] using deficit_deriv (by norm_num : (0 : ℝ) < 1) 1

example : HasDerivAt (deficit 1) (1 / 2) 2 := by
  convert deficit_deriv (by norm_num : (0 : ℝ) < 1) 2 using 1
  norm_num [deficitSlope]

-- A profile may be constant while the current density and drift are unrestricted
-- apart from slice regularity, nonnegativity and the stated coefficient bounds.
example {D : Set E} (hD : IsCompact D) {L : ℝ} (hL : 0 ≤ L) {ζ q u : E → ℝ}
    {V : E → E} (hz : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0)
    (hc : Coefficients D L V q) (hu : ContDiff ℝ 2 u) (h₀ : ∀ x, 0 ≤ u x) :
    0 ≤ ∫ x in D, allowance 1 L + ζ x * (deficitSlope (1/2) (1 - u x) * densityRate u V q x) := by
  apply integral_deficit_rate (U := fun _ ↦ 1) hD (by norm_num) zero_le_one hL hu h₀ _ hz hs hc
  exact ⟨contDiff_const, fun _ ↦ zero_le_one, fun _ _ ↦ by simp⟩

end FluxLimitedChemotaxis
