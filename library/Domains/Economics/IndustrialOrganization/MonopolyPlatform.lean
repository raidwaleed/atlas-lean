/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Monopoly two-sided platform

A platform serves two groups of agents, `1` and `2`. It offers the utilities `u₁, u₂ : ℝ`; the
participation is then `n₁ = φ₁ u₁` in group `1` and `n₂ = φ₂ u₂` in group `2`, for monotone
participation functions `φ₁, φ₂ : ℝ → ℝ`. These are numbers of agents where they are nonnegative; no
sign is required. An agent of group `1` obtains `α₁ n₂ - p₁` and an agent of group `2` obtains
`α₂ n₁ - p₂`, so the utilities determine the implied prices `p₁ = α₁ φ₂ u₂ - u₁` and
`p₂ = α₂ φ₁ u₁ - u₂`. With per-agent costs `f₁, f₂` the platform's profit is
`n₁ (p₁ - f₁) + n₂ (p₂ - f₂)`. All parameters are arbitrary real numbers, and the participation
functions may take any real values.

## Main definitions

* `MathlibExt.Economics.MonopolyPlatform.Platform`
* `MathlibExt.Economics.MonopolyPlatform.Platform.impliedPrice₁`
* `MathlibExt.Economics.MonopolyPlatform.Platform.impliedPrice₂`
* `MathlibExt.Economics.MonopolyPlatform.Platform.profit`
* `MathlibExt.Economics.MonopolyPlatform.Platform.IsProfitMaximizing`

## Main results

* `MathlibExt.Economics.MonopolyPlatform.Platform.profit_eq`

## References

* M. Armstrong, *Competition in two-sided markets*, RAND Journal of Economics 37(3):668–691,
  2006, Section 3, equations (1) and (2) (not read; unverified).
-/

namespace MathlibExt.Economics.MonopolyPlatform

/-- **Monopoly two-sided platform.** The data of a platform serving two groups of agents: real
cross-group benefits `α₁, α₂`, real per-agent costs `f₁, f₂`, and participation functions
`φ₁, φ₂ : ℝ → ℝ` that are monotone (`Monotone`, that is nondecreasing).

The benefit `α₁` is what an agent of group `1` obtains from each agent of group `2` on the platform,
and `α₂` the reverse. When the platform offers the utilities `u₁, u₂`, the participation is `φ₁ u₁`
in group `1` and `φ₂ u₂` in group `2`: numbers of agents where they are nonnegative; no sign is
required.

`Monotone` is the weak reading of "increasing"; it includes every strictly increasing function.

Source: M. Armstrong, *Competition in two-sided markets*, RAND Journal of Economics
37(3):668–691, 2006, Section 3 (not read; unverified). -/
structure Platform where
  /-- The benefit to an agent of group `1` from each agent of group `2` on the platform. -/
  α₁ : ℝ
  /-- The benefit to an agent of group `2` from each agent of group `1` on the platform. -/
  α₂ : ℝ
  /-- The platform's cost per agent of group `1`. -/
  f₁ : ℝ
  /-- The platform's cost per agent of group `2`. -/
  f₂ : ℝ
  /-- The participation function of group `1`: the participation is `φ₁ u₁` at the utility
    `u₁`. -/
  φ₁ : ℝ → ℝ
  /-- The participation function of group `2`: the participation is `φ₂ u₂` at the utility
    `u₂`. -/
  φ₂ : ℝ → ℝ
  /-- The participation function of group `1` is monotone. -/
  monotone_φ₁ : Monotone φ₁
  /-- The participation function of group `2` is monotone. -/
  monotone_φ₂ : Monotone φ₂

namespace Platform

variable (P : Platform)

/-- **Implied price for group 1.** For the utilities `u₁, u₂` offered by the platform `P`, the
price `P.α₁ * P.φ₂ u₂ - u₁` that gives an agent of group `1` the utility `u₁`. -/
def impliedPrice₁ (u₁ u₂ : ℝ) : ℝ :=
  P.α₁ * P.φ₂ u₂ - u₁

/-- **Implied price for group 2.** For the utilities `u₁, u₂` offered by the platform `P`, the
price `P.α₂ * P.φ₁ u₁ - u₂` that gives an agent of group `2` the utility `u₂`. -/
def impliedPrice₂ (u₁ u₂ : ℝ) : ℝ :=
  P.α₂ * P.φ₁ u₁ - u₂

/-- **Platform's profit.** For the utilities `u₁, u₂` offered by the platform `P`, the profit
`n₁ (p₁ - f₁) + n₂ (p₂ - f₂)` with `n₁ = P.φ₁ u₁`, `n₂ = P.φ₂ u₂` and the implied prices
`p₁ = P.impliedPrice₁ u₁ u₂` and `p₂ = P.impliedPrice₂ u₁ u₂`. -/
def profit (u₁ u₂ : ℝ) : ℝ :=
  P.φ₁ u₁ * (P.impliedPrice₁ u₁ u₂ - P.f₁) + P.φ₂ u₂ * (P.impliedPrice₂ u₁ u₂ - P.f₂)

/-- **Profit-maximizing outcome.** A pair of utilities `u : ℝ × ℝ` such that
`P.profit v.1 v.2 ≤ P.profit u.1 u.2` for every `v : ℝ × ℝ`. -/
def IsProfitMaximizing (u : ℝ × ℝ) : Prop :=
  ∀ v : ℝ × ℝ, P.profit v.1 v.2 ≤ P.profit u.1 u.2

/-- **Implied prices and profit of a monopoly two-sided platform.** Let `P` be a platform and
`u₁, u₂` real utilities. Real prices `p₁, p₂` satisfy `u₁ = P.α₁ * P.φ₂ u₂ - p₁` and
`u₂ = P.α₂ * P.φ₁ u₁ - p₂` if and only if `p₁ = P.impliedPrice₁ u₁ u₂` and
`p₂ = P.impliedPrice₂ u₁ u₂`. The profit is
`P.profit u₁ u₂ = P.φ₁ u₁ * (P.α₁ * P.φ₂ u₂ - u₁ - P.f₁) + P.φ₂ u₂ * (P.α₂ * P.φ₁ u₁ - u₂ - P.f₂)`.

Both statements follow by rearranging the defining equations; the monotonicity of `P.φ₁` and
`P.φ₂` is not used. -/
theorem profit_eq (u₁ u₂ : ℝ) :
    (∀ p₁ p₂ : ℝ, (u₁ = P.α₁ * P.φ₂ u₂ - p₁ ∧ u₂ = P.α₂ * P.φ₁ u₁ - p₂) ↔
      (p₁ = P.impliedPrice₁ u₁ u₂ ∧ p₂ = P.impliedPrice₂ u₁ u₂)) ∧
    P.profit u₁ u₂ =
      P.φ₁ u₁ * (P.α₁ * P.φ₂ u₂ - u₁ - P.f₁) + P.φ₂ u₂ * (P.α₂ * P.φ₁ u₁ - u₂ - P.f₂) := by
  refine ⟨fun p₁ p₂ => ?_, by simp only [profit, impliedPrice₁, impliedPrice₂]⟩
  simp only [impliedPrice₁, impliedPrice₂]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

end Platform

end MathlibExt.Economics.MonopolyPlatform
