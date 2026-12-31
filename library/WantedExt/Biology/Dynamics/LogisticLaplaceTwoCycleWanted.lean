/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LaplaceTwoCycle
public import Domains.Biology.Dynamics.LogisticLaplaceTwoCycle
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Spatially inhomogeneous two-cycle of the logistic integrodifference equation

The target states the existence of a two-cycle whose two spatial halves oscillate in antiphase
for logistic growth with Laplace dispersal, the disc that contains the eigenvalues of the
linearization at any bounded continuous two-cycle, the second-order equations of its
eigenfunctions, and the hyperbolicity of the limiting systems at the two ends of the line.
-/

public section

namespace WantedExt.Biology.Dynamics.LogisticLaplaceTwoCycleWanted

open Domains.Biology.Dynamics.LaplaceTwoCycle Domains.Biology.Dynamics.LogisticLaplaceTwoCycle
open Set

/-- **Spatially inhomogeneous two-cycle of the logistic integrodifference equation.** Write
$F(u)=(1+ρ)u-ρu^2$ for logistic growth with real rate $ρ$, $K(u)=(σ/2)e^{-σ|u|}$ for the Laplace
kernel with real $σ>0$, $Q[N]=K*(F\circ N)$ for growth followed by dispersal, and
$n_\pm=(ρ+2\pm\sqrt{ρ^2-4})/(2ρ)$.

* **Existence** (Theorem 1.1). For $ρ=11/5$ and every real $σ>0$ there are real functions
  $N_0,N_1$ on the line with $N_1=Q[N_0]$ and $N_0=Q[N_1]$ (each integrand Lebesgue integrable),
  $N_0\to n_-$ at $-\infty$, $N_0\to n_+$ at $+\infty$, $N_1\to n_+$ at $-\infty$ and
  $N_1\to n_-$ at $+\infty$. The published proof is computer-assisted (validated numerics at
  $σ=10$, then the rescaling $x\mapsto σx$); its validated error bounds are not stated here.
* **Eigenvalues** (Theorem 1.2), for $σ=1$, every real $ρ$ and every pair of bounded continuous
  real functions $N_0,N_1$ with $N_1=Q[N_0]$ and $N_0=Q[N_1]$. The linearization
  $\mathcal M=D(Q\circ Q)[N_0]$ is written out as
  $\mathcal Mh=K*\big(F'(N_1)\,K*(F'(N_0)h)\big)$ (the chain rule, with $Q[N_0]=N_1$) and acts on
  complex-valued functions, the complexification of the bounded continuous real functions.
  Let $λ\in\mathbb C$ and let $h$ be a nonzero bounded continuous complex function with
  $\mathcal Mh=λh$. Then $|λ|\le\sup|F'\circ N_0|\cdot\sup|F'\circ N_1|$. Moreover
  $v=K*(F'(N_0)h)$ is twice continuously differentiable, so is $h$ when $λ\ne0$, and
  $λh''=λh-F'(N_1)v$, $v''=v-F'(N_0)h$ on the whole line.
* **Limiting systems** (Theorem 1.2). For $ρ>2$, complex $λ$ with $|λ|\ge1$, and
  $0<F'(n_+)F'(n_-)<1$, the first-order forms in $(h,h',v,v')$ of $λh''=λh-av$, $v''=v-bh$
  with $(a,b)=(F'(n_+),F'(n_-))$ (the limit at $-\infty$ of a cycle as in Theorem 1.1) and
  $(a,b)=(F'(n_-),F'(n_+))$ (the limit at $+\infty$) both have exactly the eigenvalues
  $ξ_{j,k}=(-1)^j\sqrt{1+(-1)^k\sqrt{F'(n_+)F'(n_-)/λ}}$, $j,k\in\{0,1\}$, with principal
  complex square roots, and none of them has real part $0$.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (Theorems 1.1 and 1.2) (not read; unverified)][church2026spatial]. -/
theorem_wanted spatiallyInhomogeneousTwoCycle :
    (∀ σ : ℝ, 0 < σ → ∃ N M : ℝ → ℝ,
      IsSpatialCycle (logistic (11 / 5)) σ (cycleLow (11 / 5)) (cycleHigh (11 / 5)) N M) ∧
    (∀ (ρ : ℝ) (N₀ N₁ : ℝ → ℝ), Continuous N₀ → Continuous N₁ →
      Bornology.IsBounded (range N₀) → Bornology.IsBounded (range N₁) →
      IsUpdate (logistic ρ) 1 N₀ N₁ → IsUpdate (logistic ρ) 1 N₁ N₀ →
      ∀ (lam : ℂ) (h : ℝ → ℂ), Continuous h → Bornology.IsBounded (range h) → h ≠ 0 →
        (∀ x, twoCycleLinearization (deriv (logistic ρ)) N₀ N₁ h x = lam * h x) →
        ‖lam‖ ≤ (⨆ x, |deriv (logistic ρ) (N₀ x)|) * (⨆ x, |deriv (logistic ρ) (N₁ x)|) ∧
        let v := laplaceConv 1 fun z => ((deriv (logistic ρ) (N₀ z) : ℝ) : ℂ) * h z
        ContDiff ℝ 2 v ∧ (lam ≠ 0 → ContDiff ℝ 2 h) ∧ ∀ x,
          lam * iteratedDeriv 2 h x = lam * h x - ((deriv (logistic ρ) (N₁ x) : ℝ) : ℂ) * v x ∧
          iteratedDeriv 2 v x = v x - ((deriv (logistic ρ) (N₀ x) : ℝ) : ℂ) * h x) ∧
    ∀ ρ : ℝ, 2 < ρ → ∀ lam : ℂ, 1 ≤ ‖lam‖ →
      let p := deriv (logistic ρ) (cycleHigh ρ)
      let m := deriv (logistic ρ) (cycleLow ρ)
      0 < p * m → p * m < 1 →
        spectrum ℂ (limitMatrix lam p m) =
            range (fun jk : Fin 2 × Fin 2 => limitExponent lam (p * m) jk.1 jk.2) ∧
          spectrum ℂ (limitMatrix lam m p) =
            range (fun jk : Fin 2 × Fin 2 => limitExponent lam (p * m) jk.1 jk.2) ∧
          ∀ j k, (limitExponent lam (p * m) j k).re ≠ 0

end WantedExt.Biology.Dynamics.LogisticLaplaceTwoCycleWanted
