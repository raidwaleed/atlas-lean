/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.MonopolyPlatform
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the monopoly two-sided platform

* `test_profit_formula`: for every platform `P` and real utilities `u₁, u₂`, the profit equals
  `P.φ₁ u₁ * (P.α₁ * P.φ₂ u₂ - u₁ - P.f₁) + P.φ₂ u₂ * (P.α₂ * P.φ₁ u₁ - u₂ - P.f₂)`.
* `test_identity_profit`: for the platform with `α₁ = α₂ = 1`, `f₁ = f₂ = 0` and both
  participation functions the identity, the utilities `(1, 2)` give the implied prices `1` and
  `-1` and the profit `-1`.
* `test_no_participation_maximizing`: for the platform with `α₁ = α₂ = 1`, `f₁ = f₂ = 0` and both
  participation functions constantly `0`, every pair of utilities is profit-maximizing.
-/

namespace DomainsTest.Economics.MonopolyPlatform

open MathlibExt.Economics.MonopolyPlatform

/-- For every platform and utilities, the profit is given by the explicit formula. -/
theorem test_profit_formula (P : Platform) (u₁ u₂ : ℝ) :
    P.profit u₁ u₂ =
      P.φ₁ u₁ * (P.α₁ * P.φ₂ u₂ - u₁ - P.f₁) + P.φ₂ u₂ * (P.α₂ * P.φ₁ u₁ - u₂ - P.f₂) :=
  (P.profit_eq u₁ u₂).2

/-- `α₁ = α₂ = 1`, `f₁ = f₂ = 0`, both participation functions the identity. -/
def identityPlatform : Platform where
  α₁ := 1
  α₂ := 1
  f₁ := 0
  f₂ := 0
  φ₁ := id
  φ₂ := id
  monotone_φ₁ := monotone_id
  monotone_φ₂ := monotone_id

/-- In `identityPlatform`, the utilities `(1, 2)` give the implied prices `1` and `-1` and the
profit `-1`. -/
theorem test_identity_profit :
    identityPlatform.impliedPrice₁ 1 2 = 1 ∧ identityPlatform.impliedPrice₂ 1 2 = -1 ∧
      identityPlatform.profit 1 2 = -1 := by
  simp only [Platform.profit, Platform.impliedPrice₁, Platform.impliedPrice₂, identityPlatform,
    id]
  norm_num

/-- `α₁ = α₂ = 1`, `f₁ = f₂ = 0`, both participation functions constantly `0`. -/
def emptyPlatform : Platform where
  α₁ := 1
  α₂ := 1
  f₁ := 0
  f₂ := 0
  φ₁ := fun _ => 0
  φ₂ := fun _ => 0
  monotone_φ₁ := monotone_const
  monotone_φ₂ := monotone_const

/-- In `emptyPlatform`, every pair of utilities is profit-maximizing. -/
theorem test_no_participation_maximizing (u : ℝ × ℝ) : emptyPlatform.IsProfitMaximizing u := by
  intro v
  simp [Platform.profit, emptyPlatform]

end DomainsTest.Economics.MonopolyPlatform
