/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.NewtonianField

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- Both sides of the kernel identity vanish for zero density.
example (x : E) : outwardField (fun _ ↦ 0) x = 0 := by
  simpa using (inward_eq_neg (fun _ ↦ 0) x).symm

-- Applying the potential estimate at unit multiplier gives spatial regularity
-- of the gradient even when only two potential derivatives were assumed.
example {f c : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : ContDiff ℝ 2 c)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hs : ∀ x ∉ Metric.closedBall (0 : E) 1, f x = 0)
    (he : ∀ x, gradient c x = ∫ y, (f y / ‖x - y‖ ^ 2) • (y - x)) :
    ContDiff ℝ 2 (gradient c) := by
  obtain ⟨_, h⟩ := newtonian_bounds zero_le_one 1
  exact (h f c hf hc hb hs (by simpa using he)).1

end FluxLimitedChemotaxis
