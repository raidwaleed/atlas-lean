/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.GaussianConvolution

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- The zero source has zero convolution, including away from small ages.
example (v a : ℝ) (x : E) : mixed v (fun _ ↦ 0) a x = 0 := by simp [mixed]

-- A continuous source on the unit disk is recovered at its center.
example {f : E → ℝ} (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0 : ℝ) 2)
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) :
    Tendsto (fun a ↦ mixed 1 f a 0) (𝓝[>] 0) (𝓝 (f 0)) :=
  mixed_limit (θ := 1) zero_lt_one hf (by simpa using hb) hs _

-- At the support radius the value is already zero.
example {x : E} (hx : ‖x‖ = mixingRadius 1) (f : E → ℝ) :
    mixed 1 f 1 x = 0 :=
  mixed_zero zero_lt_one zero_lt_one f hx.ge

end FluxLimitedChemotaxis
