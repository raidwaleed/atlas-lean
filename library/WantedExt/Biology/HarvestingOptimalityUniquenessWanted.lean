/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.HarvestingOptimalityUniquenessWanted

open Filter MeasureTheory Set
open scoped BigOperators

/-- **Uniqueness of the harvesting optimality system.** Let $\Omega\subset\mathbb R^N$ be a
bounded domain with $C^2$ boundary, where $N\in\{2,3\}$. Fix $0<H<1$, $q>0$, $B_1>0$ and
$0<c<2(1-H)$. For sufficiently large $K$, then sufficiently large $\lambda$, then sufficiently
large $B_2$, any two solutions $(h,p,u)$ of the logistic grazing state equation, its adjoint
equation and the clipped effort formula coincide. Here $h\in L^2(\Omega)$ satisfies
$0\le h\le H$ almost everywhere, $p,u\in H^1(\Omega)$, and the state representative is
strictly positive in $\Omega$. Equality is equality in these function spaces.

Both equations use the weak Robin boundary condition with coefficient $q$. For a $C^2$
defining function $\rho$ that is negative in $\Omega$ and has outward unit gradient on its
boundary, the boundary pairing of $w,v\in H^1(\Omega)$ is written as
$\int_\Omega \operatorname{div}(wv\nabla\rho)\,dx$, equivalently
$\int_{\partial\Omega}\operatorname{Tr}(w)\operatorname{Tr}(v)\,dS$.

Mohan Mallick, Ardra A and Sarath Sasi, “Optimal harvesting for a logistic model with grazing,”
Evolution Equations and Control Theory 14 (2025), 511–529, Theorem 1.4,
doi:10.3934/eect.2024066. -/
theorem_wanted harvestingOptimalitySystem_unique
    (N : ℕ) (_hN : N = 2 ∨ N = 3)
    (Ω : Set (Fin N → ℝ)) (_hconn : IsConnected Ω) (_hbdd : Bornology.IsBounded Ω)
    (ρ : (Fin N → ℝ) → ℝ) (_hρ : ContDiff ℝ 2 ρ) (_hΩ : Ω = {x | ρ x < 0})
    (_hunit : ∀ x ∈ frontier Ω,
      (∑ i : Fin N, (fderiv ℝ ρ x (Pi.single i (1 : ℝ))) ^ 2) = 1)
    (H c q B₁ : ℝ) (_hH₀ : 0 < H) (_hH₁ : H < 1)
    (_hc₀ : 0 < c) (_hcH : c < 2 * (1 - H)) (_hq : 0 < q) (_hB₁ : 0 < B₁) :
    let Scalar := (Fin N → ℝ) → ℝ
    let μ := (volume : Measure (Fin N → ℝ)).restrict Ω
    let D := fun (f : Scalar) (i : Fin N) (x : Fin N → ℝ) =>
      fderiv ℝ f x (Pi.single i (1 : ℝ))
    -- The components of g are the distributional first derivatives of w in Ω.
    let hasH1Gradient := fun (w : Scalar) (g : Fin N → Scalar) =>
      MemLp w 2 μ ∧ (∀ i, MemLp (g i) 2 μ) ∧
        ∀ (i : Fin N) (φ : Scalar), ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω →
            (∫ x, g i x * φ x ∂μ) = -(∫ x, w x * D φ i x ∂μ)
    -- The flux of w v ∇ρ is the product of the two traces, since ∇ρ = η on the boundary.
    let boundaryPair := fun (w : Scalar) (g : Fin N → Scalar)
        (v : Scalar) (k : Fin N → Scalar) =>
      ∫ x, (∑ i : Fin N,
        ((g i x * v x + w x * k i x) * D ρ i x +
          w x * v x * D (D ρ i) i x)) ∂μ
    let weakRobin := fun (w F : Scalar) =>
      ∃ g : Fin N → Scalar, hasH1Gradient w g ∧
        ∀ (v : Scalar) (k : Fin N → Scalar), hasH1Gradient v k →
          (∫ x, (∑ i : Fin N, g i x * k i x) ∂μ) + q * boundaryPair w g v k =
            ∫ x, F x * v x ∂μ
    let solves := fun (K lam B₂ : ℝ) (h p u : Scalar) =>
      MemLp h 2 μ ∧ (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) ∧
      (∀ x ∈ Ω, 0 < u x) ∧
      weakRobin u (fun x =>
        lam * (u x - (u x) ^ 2 / K - c * (u x) ^ 2 / (1 + (u x) ^ 2) -
          h x * u x)) ∧
      weakRobin p (fun x =>
        h x + lam * (p x - 2 * u x * p x / K -
          (2 * c * u x / (1 + (u x) ^ 2) ^ 2) * p x - h x * p x)) ∧
      (∀ᵐ x ∂μ, h x = min H (max 0 ((u x - lam * p x * u x - B₁) / (2 * B₂))))
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ < K →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ < lam →
        ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B₂ : ℝ, B₀ < B₂ →
          ∀ h₁ p₁ u₁ h₂ p₂ u₂ : Scalar,
            solves K lam B₂ h₁ p₁ u₁ → solves K lam B₂ h₂ p₂ u₂ →
            (h₁ =ᵐ[μ] h₂) ∧ (p₁ =ᵐ[μ] p₂) ∧ (u₁ =ᵐ[μ] u₂)

end WantedExt.Biology.HarvestingOptimalityUniquenessWanted
