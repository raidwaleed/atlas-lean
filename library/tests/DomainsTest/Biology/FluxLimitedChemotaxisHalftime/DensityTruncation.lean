/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.DensityTruncation
import Mathlib.Tactic.NormNum

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- Reciprocal scale zero recovers the identity, including its derivative.
example {z : ℝ} (hz : 0 ≤ z) : HasDerivAt (capDensity 0) 1 z := by
  simpa [capSlope] using capDensity_deriv le_rfl hz

-- At density equal to the truncation scale the value halves and slope is one fourth.
example : capDensity 1 1 = 1 / 2 ∧ HasDerivAt (capDensity 1) (1 / 4) 1 := by
  constructor
  · norm_num [capDensity]
  · convert capDensity_deriv zero_le_one zero_le_one using 1
    norm_num [capSlope]

-- The uncorrected case of the time comparison only needs the spatial lower bound.
example {D : Set E} {a b M L r : ℝ} {ζ : E → ℝ} {u q W m : ℝ → E → ℝ}
    {V : ℝ → E → E} (hD : IsCompact D) (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : 0 < r)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (hw : TestWeight D a b M ζ W m)
    (h : ∀ s ∈ Ioo a b, ∀ x ∈ D,
      0 ≤ capDensity r (u s x) * (m s x + Δ (W s) x) +
        u s x * capSlope r (u s x) * (inner ℝ (gradient (W s) x) (V s x) - q s x * W s x) -
        (capDensity r (u s x) - u s x * capSlope r (u s x)) * L ^ 2 * W s x) :
    MonotoneOn (fun t ↦ ∫ x in D, capDensity r (u t x) * W t x) (Icc a b) := by
  simpa using cap_comparison (p := fun _ ↦ 0) (p' := fun _ ↦ 0) (e := fun _ _ ↦ 0)
    hD hL hM hr hζ hs hu hw continuousOn_const (fun t _ ↦ hasDerivAt_const t 0)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ continuous_const) (by simp) (by simpa using h)

end FluxLimitedChemotaxis
