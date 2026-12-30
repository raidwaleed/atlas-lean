/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SAISRegularNetwork
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for `Domains.Biology.Epidemiology.SAISRegularNetwork`: the vector field at the fully
susceptible and fully infectious states and on the disease-free edge, and membership in the
triangle and its disease-free edge. -/

namespace DomainsTest.Biology.Epidemiology.SAISRegularNetwork

open Domains.Biology.Epidemiology.SAISRegularNetwork

variable {β βa κ δ δa : ℝ} (hβ : 0 < β) (hβa : 0 < βa) (hκ : 0 < κ) (hδ : 0 < δ) (hδa : 0 < δa)
  (hβaβ : βa < β)

/-- The fully susceptible state is an equilibrium. -/
example : field β βa κ δ δa hβ hβa hκ hδ hδa hβaβ (1, 0) = 0 := by
  simp [field]

/-- With everyone infectious, susceptibles appear at the recovery rate and awareness does not
change yet. -/
example : field β βa κ δ δa hβ hβa hκ hδ hδa hβaβ (0, 0) = (δ, 0) := by
  simp [field]

/-- On the disease-free edge, awareness decays into susceptibility at rate $\delta_a$. -/
example (a : ℝ) : field β βa κ δ δa hβ hβa hκ hδ hδa hβaβ (1 - a, a) = (δa * a, -(δa * a)) := by
  ext <;> simp [field]

/-- At the rates $\beta = 2$, $\beta_a = \kappa = \delta = \delta_a = 1$, the field at
$(1/2, 1/4)$, where a quarter of the population is infectious. -/
example : field 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (1 / 2, 1 / 4) = (1 / 8, -(3 / 16)) := by
  ext <;> norm_num [field]

/-- A state with infectious individuals lies in the triangle but not on its disease-free edge. -/
example : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ triangle ∧ ((1 : ℝ) / 4, (1 : ℝ) / 4) ∉ diseaseFreeEdge := by
  refine ⟨by norm_num [triangle], fun h ↦ ?_⟩
  norm_num [diseaseFreeEdge] at h

/-- The fully susceptible state lies on the disease-free edge; the fully infectious state does
not. -/
example : ((1 : ℝ), (0 : ℝ)) ∈ diseaseFreeEdge ∧ ((0 : ℝ), (0 : ℝ)) ∉ diseaseFreeEdge := by
  refine ⟨by norm_num [diseaseFreeEdge, triangle], fun h ↦ ?_⟩
  norm_num [diseaseFreeEdge] at h

/-- States with a negative fraction are not in the triangle. -/
example : ((-1 : ℝ), (1 : ℝ)) ∉ triangle := by
  norm_num [triangle]

end DomainsTest.Biology.Epidemiology.SAISRegularNetwork
