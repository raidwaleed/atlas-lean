/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Monopoly.Lerner
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic

@[expose] public section

/-!
# The demand manifold of an inverse demand function

For an inverse demand function `p₀ : ℝ → ℝ`, giving the price at each output, the elasticity of
demand at output `x` is `ε(x) = -p₀(x) / (x p₀'(x))` and its convexity is
`ρ(x) = -x p₀''(x) / p₀'(x)`. The demand manifold of `p₀` is the set of pairs `(ε(x), ρ(x))` over
the outputs `x ≥ 0` with price `p₀(x) ≥ 0` at which these expressions are defined.

Derivatives are two-sided (`deriv`). The definitions take any function `p₀ : ℝ → ℝ`; the set
`demandManifold p₀` keeps only the outputs at which `p₀` and `p₀'` are differentiable and
`x p₀'(x) ≠ 0`, so it never uses Lean's value `0` of a derivative that does not exist or of a
division by zero.

## Main definitions

* `demandElasticity`: the elasticity `ε(x) = -p₀(x) / (x p₀'(x))`.
* `demandConvexity`: the convexity `ρ(x) = -x p₀''(x) / p₀'(x)`.
* `demandManifold`: the demand manifold.

## Main results

* `demandElasticity_eq_neg_priceElasticity`: `ε(x)` is the negative of
  `MathlibExt.Economics.Monopoly.priceElasticity p₀ (p₀'(x)) x`.
* `demandManifold_eq_image`: if `p₀'` is differentiable and `p₀' < 0` at every output `x > 0`
  with `p₀(x) ≥ 0`, the demand manifold is the set of pairs `(ε(x), ρ(x))` over those outputs.

## References

* M. Mrázová and J. P. Neary, *Not so demanding: demand structure and firm behavior*, American
  Economic Review 107(12) (2017), 3835--3874, Section II.A, Definition 1 and equation (8)
  (not read; unverified).
-/

namespace MathlibExt.Economics.MonopolisticCompetition

open MathlibExt.Economics.Monopoly

/-- **Elasticity of demand.** The elasticity of demand `ε(x) = -p₀(x) / (x p₀'(x))` of an inverse
demand function `p₀ : ℝ → ℝ` at output `x`, with the two-sided derivative `p₀' = deriv p₀`.

It is read as `0` when `x p₀'(x) = 0` (in particular at `x = 0`, and where `p₀` is not
differentiable, since `deriv` is `0` there). -/
noncomputable def demandElasticity (p₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -p₀ x / (x * deriv p₀ x)

/-- **Convexity of demand.** The convexity of demand `ρ(x) = -x p₀''(x) / p₀'(x)` of an inverse
demand function `p₀ : ℝ → ℝ` at output `x`, with the two-sided derivatives `p₀' = deriv p₀` and
`p₀'' = deriv (deriv p₀)`.

It is read as `0` when `p₀'(x) = 0` (in particular where `p₀` is not differentiable, since
`deriv` is `0` there), and `p₀''(x)` is read as `0` where `p₀'` is not differentiable. -/
noncomputable def demandConvexity (p₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x * deriv (deriv p₀) x) / deriv p₀ x

/-- **Demand manifold.** The demand manifold of an inverse demand function `p₀ : ℝ → ℝ`: the set of
pairs `(demandElasticity p₀ x, demandConvexity p₀ x)`, that is `(-p₀(x) / (x p₀'(x)), -x p₀''(x) /
p₀'(x))`, over the outputs `x` with `x ≥ 0`, `p₀(x) ≥ 0`, `p₀` and `p₀'` differentiable at `x`, and
`x p₀'(x) ≠ 0`.

The last three conditions say that both expressions are defined at `x`; `x p₀'(x) ≠ 0` gives
`p₀'(x) ≠ 0`, and with `x ≥ 0` it gives `x > 0`. Derivatives are two-sided (`deriv`). The
definition takes any function `p₀`. If `p₀'` is differentiable and `p₀' < 0` at every output
`x > 0` with `p₀(x) ≥ 0` (for instance, if `p₀` is twice differentiable on `ℝ` with `p₀' < 0`
everywhere), it is the set of these pairs over all outputs `x > 0` with `p₀(x) ≥ 0`
(`demandManifold_eq_image`). -/
def demandManifold (p₀ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {e | ∃ x, 0 ≤ x ∧ 0 ≤ p₀ x ∧ DifferentiableAt ℝ p₀ x ∧ DifferentiableAt ℝ (deriv p₀) x ∧
    x * deriv p₀ x ≠ 0 ∧ e = (demandElasticity p₀ x, demandConvexity p₀ x)}

/-- **Demand elasticity as the negative of the price elasticity.** For every function `p₀ : ℝ → ℝ`
and every real `x`, the elasticity `demandElasticity p₀ x` is the negative of the price elasticity
`priceElasticity p₀ (deriv p₀ x) x = p₀(x) / (x p₀'(x))` from the inverse-demand slope `p₀'(x)`. -/
theorem demandElasticity_eq_neg_priceElasticity (p₀ : ℝ → ℝ) (x : ℝ) :
    demandElasticity p₀ x = -priceElasticity p₀ (deriv p₀ x) x := by
  unfold demandElasticity priceElasticity
  rw [neg_div]

/-- **Demand manifold as an image.** Let `p₀ : ℝ → ℝ` be such that, at every output `x > 0` with
`p₀(x) ≥ 0`, the derivative `p₀'` is differentiable at `x` and `p₀'(x) < 0`. Then the demand
manifold of `p₀` is the set of pairs `(demandElasticity p₀ x, demandConvexity p₀ x)` over the
outputs `x > 0` with `p₀(x) ≥ 0`.

The hypotheses hold, for instance, for every `p₀` twice differentiable on `ℝ` with `p₀' < 0`
everywhere. -/
theorem demandManifold_eq_image {p₀ : ℝ → ℝ}
    (hdiff : ∀ x, 0 < x → 0 ≤ p₀ x → DifferentiableAt ℝ (deriv p₀) x)
    (hneg : ∀ x, 0 < x → 0 ≤ p₀ x → deriv p₀ x < 0) :
    demandManifold p₀ =
      (fun x => (demandElasticity p₀ x, demandConvexity p₀ x)) '' {x | 0 < x ∧ 0 ≤ p₀ x} := by
  ext e
  constructor
  · rintro ⟨x, hx, hp, -, -, hxd, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hxd
    exact ⟨x, ⟨lt_of_le_of_ne hx (Ne.symm hx0), hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    have hd : deriv p₀ x < 0 := hneg x hx hp
    have hdiff₀ : DifferentiableAt ℝ p₀ x := by
      by_contra h
      rw [deriv_zero_of_not_differentiableAt h] at hd
      exact lt_irrefl 0 hd
    exact ⟨x, hx.le, hp, hdiff₀, hdiff x hx hp, (mul_neg_of_pos_of_neg hx hd).ne, rfl⟩

end MathlibExt.Economics.MonopolisticCompetition
