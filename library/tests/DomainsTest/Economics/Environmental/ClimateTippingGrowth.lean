/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Environmental.ClimateTippingGrowth
import Mathlib.Tactic

/-!
# Tests for the growth model with a climate tipping hazard

* Labour efficiency is `1` at date `0`.
* Before the tipping date the productivity factor is `1`.
* The tipping date survives date `0` with probability `1`, and the density at `0` is the hazard
  of the initial carbon stock.
* A plan with an expected welfare is a plan.
-/

namespace DomainsTest.Economics.Environmental.ClimateTippingGrowth

open MeasureTheory Set WantedExt.Economics.ClimateTippingGrowthWanted

variable (gBar Δ φ χ dF dX δ γ ρBar η K₀ P₀ : ℝ)
    (hazard : ℝ → ℝ) (production : ℝ → ℝ → ℝ → ℝ → ℝ) (utility : ℝ → ℝ)
    (_hg : 0 < gBar) (_hΔ : 0 < Δ ∧ Δ < 1) (_hφ : 0 < φ) (_hχ : 0 < χ)
    (_hdF : 0 < dF) (_hdX : 0 < dX) (_hδ : 0 < δ) (_hγ : 0 < γ)
    (_hρ : 0 < ρBar) (_hη : 0 < 1 / η) (_hK₀ : 0 ≤ K₀) (_hP₀ : 0 ≤ P₀)
    (_hH : StrictMonoOn hazard (Ici 0) ∧ (∀ P : ℝ, 0 ≤ P → 0 ≤ hazard P) ∧
      ContinuousOn hazard (Ici 0))
    (_hGconc : ConcaveOn ℝ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}
      (fun x => production (x 0) (x 1) (x 2) (x 3)))
    (_hGcrs : ∀ t K F X E : ℝ, 0 ≤ t → 0 ≤ K → 0 ≤ F → 0 ≤ X → 0 ≤ E →
      production (t * K) (t * F) (t * X) (t * E) = t * production K F X E)
    (_hUconc : ConcaveOn ℝ (Ioi 0) utility)
    (_hUsmooth : ContDiffOn ℝ 2 utility (Ioi 0) ∧
      ∀ c ∈ Ioi (0 : ℝ), 0 < deriv utility c ∧
        deriv (deriv utility) c < 0 ∧
        -(deriv utility c) / (c * deriv (deriv utility) c) = 1 / η)

local notation "M" => climateTippingGrowthModel gBar Δ φ χ dF dX δ γ ρBar η K₀ P₀ hazard production
  utility _hg _hΔ _hφ _hχ _hdF _hdX _hδ _hγ _hρ _hη _hK₀ _hP₀ _hH _hGconc _hGcrs _hUconc _hUsmooth

theorem efficiency_zero : (M).1.efficiency 0 = 1 := by
  rw [(M).2.1]
  simp

theorem damageFactor_before {T t : ℝ} (hT : 0 < T) (ht : t < T) : (M).1.damageFactor T t = 1 := by
  rw [(M).2.2.1 T t hT]
  simp [ht]

theorem survival_zero (P : ℝ → ℝ) : (M).1.survival P 0 = 1 := by
  rw [(M).2.2.2.2.1 P 0 le_rfl IntervalIntegrable.refl]
  simp

theorem density_zero (P : ℝ → ℝ) : (M).1.density P 0 = hazard (P 0) := by
  rw [(M).2.2.2.2.2.1, survival_zero, mul_one]

theorem isPlan_of_hasExpectedWelfare {plan : ContingentPlan} {EW : ℝ}
    (h : (M).1.HasExpectedWelfare plan EW) : (M).1.IsPlan plan :=
  (((M).2.2.2.2.2.2.2.2.2.2.1 plan EW).1 h).1

end DomainsTest.Economics.Environmental.ClimateTippingGrowth
