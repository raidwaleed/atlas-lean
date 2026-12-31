/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ViralLoadWeightedSEIThresholds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Epidemiology.ViralLoadWeightedSEIThresholds`

Throughout, `α = 2`, the infectious window is `[0, 1]`, the transmission coefficient `β` varies,
the infected-cell trajectory has a constant value `u`, and all remaining rates and coefficients are
`1`. So `N_h = u`, and for `u = 1` the basic reproduction number is `β / 9`.

* For `u = 1` and `β = 18`, so `R₀ = 2`, the infection-free equilibrium `(1, 0, 0)` is unstable, and
  `(1 / 2, 1 / 6, 1 / 18)` is the only equilibrium with positive coordinates. So the condition
  `R₀ < 1` for the stability of `(1, 0, 0)` cannot be dropped.
* For `u = 1` and `β = 9 / 2`, so `R₀ = 1 / 2`, every solution that starts at nonnegative values of
  sum at most `1` tends to `(1, 0, 0)`.
* For `u = 0` the trajectory is not positive, and the first conclusion `N_h > 0` is false. So the
  positivity of the trajectory cannot be dropped.
-/

open WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted Filter Topology

namespace DomainsTest.Biology.Epidemiology.ViralLoadWeightedSEIThresholds

/-- The parameters with transmission coefficient `β` and the constant trajectory `u`. -/
private noncomputable def params (β u : ℝ) : Params where
  Lambda := 1
  beta := β
  alpha := 2
  clearance := 1
  muV := 1
  d1 := 0
  d2 := 1
  Ustar := fun _ => u
  mu := 1
  pi := 1
  gamma1 := 1
  gamma2 := 1
  d := 1

private theorem params_Nh (β u : ℝ) : (params β u).Nh = u := by
  simp only [Params.Nh, params, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

private theorem params_R0 (β : ℝ) : (params β 1).R0 = β / 9 := by
  rw [Params.R0, params_Nh]
  simp only [Params.r0OfNh, params]
  norm_num

private theorem params_positive {β : ℝ} (hβ : 0 < β) : (params β 1).Positive := by
  refine ⟨?_, hβ, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [params]

/-- For `R₀ = 2` the infection-free equilibrium is unstable and there is exactly one equilibrium
with positive coordinates. -/
example : (params 18 1).IsUnstableOn (params 18 1).feasibleRegion ![1, 0, 0] ∧
    (params 18 1).IsUniquePositiveEquilibrium ![1 / 2, 1 / 6, 1 / 18] := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ :=
    viralLoadWeightedSEI_threshold_dynamics (params 18 1) (params_positive (by norm_num))
  have hR : (params 18 1).R0 = 2 := by
    rw [params_R0]
    norm_num
  have h0 : (params 18 1).infectionFree = ![1, 0, 0] := by
    simp [Params.infectionFree, params]
  have h1 : (params 18 1).endemic = ![1 / 2, 1 / 6, 1 / 18] := by
    simp only [Params.endemic, hR, params_Nh]
    simp only [params]
    norm_num
  rw [← h0, ← h1]
  exact h (by rw [hR]; norm_num)

/-- For `R₀ = 1 / 2` every solution from the feasible region tends to the infection-free
equilibrium. -/
example (x : ℝ → State) (hx : (params (9 / 2) 1).IsSolution x) (h0 : ∀ i, 0 ≤ x 0 i)
    (h1 : x 0 0 + x 0 1 + x 0 2 ≤ 1) : Tendsto x atTop (𝓝 ![1, 0, 0]) := by
  obtain ⟨-, -, -, -, -, h, -⟩ :=
    viralLoadWeightedSEI_threshold_dynamics (params (9 / 2) 1) (params_positive (by norm_num))
  have h2 : (params (9 / 2) 1).infectionFree = ![1, 0, 0] := by
    simp [Params.infectionFree, params]
  rw [← h2]
  refine (h (by rw [params_R0]; norm_num)).2 x hx ⟨h0, h1.trans (le_of_eq ?_)⟩
  simp [params]

/-- For the trajectory `0` the conclusion `N_h > 0` is false. -/
example : ¬ 0 < (params 18 0).Nh := by
  rw [params_Nh]
  exact lt_irrefl 0

end DomainsTest.Biology.Epidemiology.ViralLoadWeightedSEIThresholds
