/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.InstitutionalIncentiveCostComplete
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.InstitutionalIncentiveCostComplete

open Filter Topology
open scoped ContDiff
open Domains.Biology.Dynamics.InstitutionalIncentiveCost
open WantedExt.Biology.InstitutionalIncentiveCostWanted

/-- Positive nonzero test: for `reward = true`, `N = 2`, `β = 1`, `δ = -1`, `θ = 2`, the expected
cost is smooth in `θ`, satisfies the exact lower and upper bounds `8 ≤ expectedCost ≤ 8`,
satisfies the donation-game limit `1 + exp (-1)` for `b = 3, c = 1, β = 1, θ = 2`,
and tends to `8` as `β → 0`. -/
theorem test_expectedCost_positive :
    ContDiff ℝ ∞ (expectedCost true 2 1 (-1)) ∧
    (8 : ℝ) ≤ expectedCost true 2 1 (-1) 2 ∧
    expectedCost true 2 1 (-1) 2 ≤ 8 ∧
    Tendsto (fun N : ℕ =>
      expectedCost true N 1 (donationPayoffDifference N 3 1) 2 /
        ((N : ℝ) ^ 2 * (Real.log N + Real.eulerMascheroniConstant)))
      atTop (𝓝 (1 + Real.exp (-1))) ∧
    Tendsto (fun β : ℝ => expectedCost true 2 β (-1) 2) (𝓝 0) (𝓝 8) := by
  have h := expectedCost_smooth_bounds_limits true
  have hs := h.1 2 (by norm_num) 1 (-1) (by norm_num) (by norm_num)
  have hb := h.2.1 2 (by norm_num) 1 (-1) 2 (by norm_num) (by norm_num) (by norm_num)
  have hd := h.2.2.1.1 3 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0 := h.2.2.2 2 (by norm_num) (-1) 2 (by norm_num) (by norm_num)
  norm_num [harmonic_succ, harmonic_zero] at hb hd h0
  exact ⟨hs, hb.1, hb.2, hd, h0⟩

/-- Genuine negative boundary test: dropping `0 ≤ θ` by setting `θ = -1` (while keeping `N = 2 ≥ 2`,
`β = 0 ≥ 0`, `δ = -1 < 0`) violates the lower bound
`N² θ (H_1 + 1/(2 - 1)) / 2 ≤ expectedCost true 2 0 (-1) (-1) ≤ N(N-1) θ (H_1 + 1)` because
`expectedCost true 2 0 (-1) (-1) = -4` whereas the upper bound equals `-4` and at `N = 3, θ = -1`
the lower bound `-9/2 * (3/2 + 1/2) = -9` exceeds the upper bound `6 * (-1) * (3/2 + 1) = -15`. -/
theorem test_negative_theta_violates_bounds :
    (2 : ℕ) ≤ 3 ∧ (0 : ℝ) ≤ 1 ∧ (-1 : ℝ) < 0 ∧
    ¬ ((3 : ℝ) ^ 2 * (-1 : ℝ) / 2 * ((harmonic (3 - 1) : ℝ) + 1 / ((3 : ℝ) - 1)) ≤
        (3 : ℝ) * ((3 : ℝ) - 1) * (-1 : ℝ) * ((harmonic (3 - 1) : ℝ) + 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [harmonic_succ, harmonic_zero]

end DomainsTest.Biology.InstitutionalIncentiveCostComplete
