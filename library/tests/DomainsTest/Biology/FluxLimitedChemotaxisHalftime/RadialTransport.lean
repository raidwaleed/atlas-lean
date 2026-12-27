/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.RadialTransport

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- An inward unit velocity at the transition radius falls under the exterior estimate.
example {x : E} (hx : ‖x‖ = 128) :
    let D := fun y : E ↦ travelTime 1 512 ‖y‖
    1 + Δ D x + inner ℝ (gradient D x) (((128 : ℝ)⁻¹) • (-x)) ≤ 0 := by
  apply (travelTime_drift zero_lt_one le_rfl le_rfl x ((128 : ℝ)⁻¹ • (-x)) _ _).2
  · norm_num [hx]
  · norm_num [norm_smul, hx]
  · intro _
    norm_num [real_inner_smul_right, real_inner_self_eq_norm_sq, hx]

-- The radial expression is smooth even where distance itself has no derivative.
example : DifferentiableAt ℝ (fun x : E ↦ travelTime 1 512 ‖x‖) 0 :=
  (travelTime_smooth 1 512).differentiable (by norm_num) _

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
