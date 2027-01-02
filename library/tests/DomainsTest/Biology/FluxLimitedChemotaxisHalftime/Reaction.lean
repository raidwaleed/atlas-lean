/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.Reaction

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- With zero reaction coefficient the stationary density does not change.
example {σ T : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}
    (h : IsChemotaxisSolution 0 σ Ψ u f c) (ht : 0 ≤ T) (x : E) : f 0 x = f T x := by
  have he := (h.reaction_point ht x).2
  apply sub_eq_zero.mp
  simpa using he.symm

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
