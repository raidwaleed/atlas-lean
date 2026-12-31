/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.TwoDelayGlucoseInsulin

/-!
# One-compartment delay model of glucose–insulin interaction

The model of Bennett and Gourley has one insulin compartment and one explicit delay `τ` in the
effect of insulin on hepatic glucose production:

`I' = f₁(G) - I / τ₀`, `G' = G_in - f₂(G) - q G f₄(I) + f₅(I(t - τ))` for `t > 0`,

with an insulin history on `[-τ, 0]` and an initial glucose value. Here `f₁` is pancreatic insulin
production, `f₂` insulin-independent glucose uptake, `q G f₄(I)` insulin-dependent utilization and
`f₅` hepatic glucose production.

## Main definitions

* `Parameters`: the insulin lifetime `τ₀`, the glucose input `G_in`, the constant `q` and the delay
  `τ`, all positive.
* `ResponseFunctions`: the functions `f₁, f₂, f₄, f₅` with their regularity, sign, monotonicity
  and limit conditions.
* `History`: an insulin history on `[-τ, 0]` and an initial glucose value.
* `IsSolution`: the solution predicate of the model.

## References

* D. L. Bennett and S. A. Gourley, *Global stability in a model of the glucose–insulin interaction
  with time delay*, European Journal of Applied Mathematics 15(2) (2004), 203–221, Section 2,
  model (2.1), and Appendix B.
-/

@[expose] public section

namespace Domains.Biology.Physiology.OneCompartmentGlucoseInsulin

open Filter Topology Set
open WantedExt.Biology.TwoDelayGlucoseInsulinWanted (IsResponseRegular)

/-- **Parameters of the one-compartment delay model**: the insulin lifetime `τ₀ > 0`, the glucose
input `G_in > 0`, the constant `q > 0` of insulin-dependent utilization and the delay `τ > 0` in
the effect of insulin on hepatic glucose production. -/
structure Parameters where
  /-- The insulin lifetime. -/
  τ₀ : ℝ
  /-- The glucose input. -/
  Gin : ℝ
  /-- The constant of insulin-dependent glucose utilization. -/
  q : ℝ
  /-- The delay in the effect of insulin on hepatic glucose production. -/
  τ : ℝ
  τ₀_pos : 0 < τ₀
  Gin_pos : 0 < Gin
  q_pos : 0 < q
  τ_pos : 0 < τ

/-- **Response functions of the one-compartment delay model.** The functions `f₁` (pancreatic
insulin production), `f₂` (insulin-independent glucose uptake) and `f₅` (hepatic glucose
production) are continuous on `[0, ∞)` and continuously differentiable on `(0, ∞)`, and `f₄` (the
insulin dependence of glucose utilization) is continuously differentiable on `(0, ∞)`, with:

* `f₁ > 0` and `f₁' > 0` on `(0, ∞)`, `f₁ 0 > 0`, and `f₁ → a` at infinity for a constant `a > 0`;
* `f₂ > 0` and `f₂' > 0` on `(0, ∞)`, `f₂ 0 = 0`, and `f₂ → b` at infinity for a constant `b > 0`;
* `f₄ > 0` and `f₄' > 0` on `(0, ∞)`, `f₄ → d` as `I → 0⁺` and `f₄ → e` at infinity, for constants
  `d, e > 0`;
* `f₅ > 0` and `f₅' < 0` on `(0, ∞)`, `f₅ 0 > 0`, and `f₅ → 0` at infinity. -/
structure ResponseFunctions where
  /-- Pancreatic insulin production. -/
  f₁ : ℝ → ℝ
  /-- Insulin-independent glucose uptake. -/
  f₂ : ℝ → ℝ
  /-- The insulin dependence of glucose utilization. -/
  f₄ : ℝ → ℝ
  /-- Hepatic glucose production. -/
  f₅ : ℝ → ℝ
  /-- The limit of `f₁` at infinity. -/
  a : ℝ
  /-- The limit of `f₂` at infinity. -/
  b : ℝ
  /-- The limit of `f₄` at zero. -/
  d : ℝ
  /-- The limit of `f₄` at infinity. -/
  e : ℝ
  regular₁ : IsResponseRegular f₁
  regular₂ : IsResponseRegular f₂
  regular₅ : IsResponseRegular f₅
  contDiff₄ : ContDiffOn ℝ 1 f₄ (Ioi 0)
  f₁_pos : ∀ G, 0 < G → 0 < f₁ G
  f₁_deriv_pos : ∀ G, 0 < G → 0 < deriv f₁ G
  f₁_zero_pos : 0 < f₁ 0
  a_pos : 0 < a
  f₁_tendsto : Tendsto f₁ atTop (𝓝 a)
  f₂_pos : ∀ G, 0 < G → 0 < f₂ G
  f₂_deriv_pos : ∀ G, 0 < G → 0 < deriv f₂ G
  f₂_zero : f₂ 0 = 0
  b_pos : 0 < b
  f₂_tendsto : Tendsto f₂ atTop (𝓝 b)
  f₄_pos : ∀ I, 0 < I → 0 < f₄ I
  f₄_deriv_pos : ∀ I, 0 < I → 0 < deriv f₄ I
  d_pos : 0 < d
  f₄_tendsto_zero : Tendsto f₄ (𝓝[>] 0) (𝓝 d)
  e_pos : 0 < e
  f₄_tendsto : Tendsto f₄ atTop (𝓝 e)
  f₅_pos : ∀ I, 0 < I → 0 < f₅ I
  f₅_deriv_neg : ∀ I, 0 < I → deriv f₅ I < 0
  f₅_zero_pos : 0 < f₅ 0
  f₅_tendsto : Tendsto f₅ atTop (𝓝 0)

/-- **Initial data of the one-compartment delay model** for a delay `τ`: an insulin history `I₀`,
continuous and nonnegative on `[-τ, 0]` with `I₀ 0 > 0`, and an initial glucose value `G₀ > 0`. -/
structure History (τ : ℝ) where
  /-- The insulin history on `[-τ, 0]`. -/
  I₀ : ℝ → ℝ
  /-- The initial glucose value. -/
  G₀ : ℝ
  continuousOn : ContinuousOn I₀ (Icc (-τ) 0)
  nonneg : ∀ s ∈ Icc (-τ) 0, 0 ≤ I₀ s
  zero_pos : 0 < I₀ 0
  G₀_pos : 0 < G₀

/-- **Solutions of the one-compartment delay model.** Functions `I` (insulin) and `G` (glucose)
solve the model with parameters `P`, response functions `F` and initial data `h` when `I` agrees
with the history on `[-τ, 0]`, `G 0 = G₀`, `I` is continuous on `[-τ, ∞)` and `G` on `[0, ∞)`, and
for every `t > 0`

`I'(t) = f₁(G(t)) - I(t) / τ₀` and `G'(t) = G_in - f₂(G(t)) - q G(t) f₄(I(t)) + f₅(I(t - τ))`. -/
def IsSolution (P : Parameters) (F : ResponseFunctions) (h : History P.τ) (I G : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc (-P.τ) 0, I s = h.I₀ s) ∧ G 0 = h.G₀ ∧
    ContinuousOn I (Ici (-P.τ)) ∧ ContinuousOn G (Ici 0) ∧
    ∀ t, 0 < t →
      HasDerivAt I (F.f₁ (G t) - I t / P.τ₀) t ∧
      HasDerivAt G (P.Gin - F.f₂ (G t) - P.q * G t * F.f₄ (I t) + F.f₅ (I (t - P.τ))) t

end Domains.Biology.Physiology.OneCompartmentGlucoseInsulin
