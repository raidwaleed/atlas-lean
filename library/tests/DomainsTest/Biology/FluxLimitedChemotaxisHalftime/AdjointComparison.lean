/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.AdjointComparison

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- Positive reciprocal scales recover the mass when the spatial weight is one.
example {D : Set E} (hD : IsCompact D) {f : E → ℝ} (hc : Continuous f)
    (hp : ∀ x, 0 ≤ f x) :
    Tendsto (fun r ↦ ∫ x in D, capDensity r (f x)) (𝓝[>] 0) (𝓝 (∫ x in D, f x)) := by
  simpa using cap_integral_limit hD hc hp (continuous_const (y := (1 : ℝ)))

-- A vanishing final weight leaves precisely the two costs in the estimate.
example {D : Set E} {a b L M B : ℝ} {ζ F : E → ℝ}
    {u q W m : ℝ → E → ℝ} {V : ℝ → E → E} (hD : IsCompact D)
    (hvol : 0 < volume.real D) (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (hw : AdjointTest D a b L M ζ F V q W m) (hm : ∀ t ∈ Ioc a b, (∫ x in D, u t x) ≤ B)
    (hz : ∀ x, W b x = 0) :
    (∫ x in D, u a x * W a x) ≤ ∫ t in Ioc a b, ∫ x in D, u t x * (F x + q t x * W t x) := by
  simpa [hz] using (adjoint_comparison hD hvol hab hL hM hζ hs hu hw hm).2

end FluxLimitedChemotaxis
