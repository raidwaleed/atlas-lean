/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.Model

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- The velocity convention at zero agrees with the linear branch of the limiter.
example (Ψ : ℝ → ℝ) : chemotaxisVelocity Ψ 0 = 0 := by
  simp [chemotaxisVelocity, ShearFlowSearch.chemotaxisVelocity]

-- The solution imposes a time derivative at the left endpoint as well.
example {ε σ : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}
    (h : IsChemotaxisSolution ε σ Ψ u f c) (x : E) :
    DifferentiableWithinAt ℝ (fun s ↦ f s x) (Ici 0) 0 := by
  obtain ⟨_, _, _, _, _, _, hf, _⟩ := h
  exact hf 0 le_rfl x

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
