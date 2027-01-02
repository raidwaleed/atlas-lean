/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.FieldBounds

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {χ v β ε σ θ δ : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}

-- The limiter bound holds also at zero gradient and at the saturation point.
example (h : IsFluxLimiter Ψ χ v β) (hβ : 0 < β) :
    ‖chemotaxisVelocity Ψ 0‖ ≤ v ∧ Ψ β ≤ v :=
  ⟨h.speed hβ _, (h.bounds hβ hβ.le).2⟩

-- Use the equation and the initial upper bound with no assumptions on mobile mass.
example (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β)
    (hf : IsInitialRho2 f θ δ) (T : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc 0 T, (∫ x in Metric.closedBall (0 : E) 1, u s x) ≤ B :=
  h.local_mass he hθ hβ hΨ hf zero_lt_one le_rfl T

-- The lower bound expressed using the nonnegative integral passes to earlier times.
example (h : IsChemotaxisSolution ε σ Ψ u f c) (he : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hf : IsInitialRho2 f θ δ) {T : ℝ} (ht : 0 ≤ T)
    (hm : ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (f T x)) :
    Real.pi * θ ≤ ∫ x, f 0 x :=
  h.remaining_mass he hθ hf ht hm 0 (left_mem_Icc.mpr ht)

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
