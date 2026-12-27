/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

-- The same four constants must work simultaneously for all three closed regimes.
example :
    ∃ (γ0 K κ C : ℝ), 0 < C ∧ 0 < κ ∧
    ∀ (v0 χ σ θ ε β M0 L γ R0 δ0 : ℝ) (Ψ : ℝ → ℝ)
      (ρ1 ρ2 c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < v0 → v0 ≤ 1 → 0 < χ → 0 < σ → 0 < θ → 0 < ε → 0 < β → 0 < M0 → 0 < L →
      γ = θ * χ / σ → R0 = γ / (2 * v0) - 1 →
      γ0 ≤ γ → K * θ ≤ M0 * v0 ^ 2 →
      IsFluxLimiter Ψ χ v0 β → IsChemotaxisSolution ε σ Ψ ρ1 ρ2 c →
      IsInitialRho2 ρ2 θ δ0 → IsInitialRho1 ρ1 M0 L κ →
      (L ≤ v0⁻¹ → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (1 / v0 ^ 2 + 1 / (ε * v0 ^ 2 * M0))) ∧
      ((v0⁻¹ ≤ L ∧ L ≤ R0) → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (L / v0 + 1 / (ε * v0 ^ 2 * M0))) ∧
      (R0 ≤ L → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (L ^ 2 / γ + γ / v0 ^ 2 + 1 / (ε * v0 ^ 2 * M0))) :=
  halfTime_le

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
