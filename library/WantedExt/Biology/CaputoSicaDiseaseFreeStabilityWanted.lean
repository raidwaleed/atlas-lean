/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped Interval

namespace WantedExt.Biology.CaputoSicaDiseaseFreeStabilityWanted

/-- **Uniform asymptotic stability of the disease-free equilibrium of the Caputo SICA model.**
The rates and relative infectiousness factors are nonnegative, with $\mu>0$ so that the
population bound $\Lambda/\mu$ is defined. The order $0<\alpha<1$ gives the Caputo kernel
$(t-s)^{-\alpha}/\Gamma(1-\alpha)$ acting on the first derivative of each compartment.
Solutions start in the nonnegative region $\Omega$ with total population at most $\Lambda/\mu$.
Each component $f$ is continuous on $[t_0,\infty)$ and $C^1$ on $(t_0,\infty)$.
For every $t>t_0$, the function $s\mapsto f'(s)/(t-s)^\alpha$ is integrable on $[t_0,t]$,
and the four Caputo equations hold with base point $t_0$. No derivative at $t_0$ is required.

In the compartment order $(S,I,C,A)$, the point $\Sigma_0=(\Lambda/\mu,0,0,0)$ belongs
to $\Omega$ and its vector field vanishes. If $R_0<1$, then for every $\varepsilon>0$
there is a $\delta>0$ such that solutions starting within $\delta$ of $\Sigma_0$ stay
within $\varepsilon$ of it. There is also a time $T\geq 0$ after which every solution
starting in $\Omega$ is within $\varepsilon$ of $\Sigma_0$. Distances use the maximum
norm; $\delta$ and $T$ are independent of the initial time and the solution.

C. J. Silva and D. F. M. Torres, “Stability of a fractional HIV/AIDS model”,
arXiv:1903.02534v1, Definitions 2.1 and 2.2, equations (1) and (3)–(6), and Theorem 3.1. -/
theorem_wanted diseaseFreeEquilibrium_uniformlyAsymptoticallyStable
    (Λ β μ d ηC ηA ρ φ ω γ α : ℝ)
    (_hrates : 0 ≤ Λ ∧ 0 ≤ β ∧ 0 ≤ d ∧ 0 ≤ ηC ∧ 0 ≤ ηA ∧
      0 ≤ ρ ∧ 0 ≤ φ ∧ 0 ≤ ω ∧ 0 ≤ γ)
    (_hμ : 0 < μ) (_hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ξ₁ := γ + μ + d
    let ξ₂ := ω + μ
    let N := β * (ξ₂ * (ξ₁ + ρ * ηA) + ηC * φ * ξ₁)
    let D := μ * (ξ₂ * (ρ + ξ₁) + φ * ξ₁ + ρ * d) + ρ * ω * d
    let R₀ := (Λ / μ) * (N / D)
    let Ω : Set (Fin 4 → ℝ) :=
      {v | (∀ j, 0 ≤ v j) ∧ v 0 + v 1 + v 2 + v 3 ≤ Λ / μ}
    let σ₀ : Fin 4 → ℝ := ![Λ / μ, 0, 0, 0]
    let F (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
      let incidence := β * (v 1 + ηC * v 2 + ηA * v 3) * v 0
      ![Λ - incidence - μ * v 0,
        incidence - (ρ + φ + μ) * v 1 + ω * v 2 + γ * v 3,
        φ * v 1 - ξ₂ * v 2,
        ρ * v 1 - ξ₁ * v 3]
    let caputo (t₀ t : ℝ) (f : ℝ → ℝ) : ℝ :=
      (1 / Real.Gamma (1 - α)) *
        (∫ s in t₀..t, deriv f s / (t - s) ^ α)
    let solution (t₀ : ℝ) (x : ℝ → Fin 4 → ℝ) : Prop :=
      x t₀ ∈ Ω ∧
      (∀ j : Fin 4, ContinuousOn (fun s => x s j) (Set.Ici t₀) ∧
        ContDiffOn ℝ 1 (fun s => x s j) (Set.Ioi t₀)) ∧
      ∀ t : ℝ, t₀ < t → ∀ j : Fin 4,
        IntervalIntegrable (fun s : ℝ => deriv (fun u => x u j) s / (t - s) ^ α)
          volume t₀ t ∧
        caputo t₀ t (fun s => x s j) = F (x t) j
    σ₀ ∈ Ω ∧ F σ₀ = 0 ∧
      (R₀ < 1 →
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (t₀ : ℝ) (x : ℝ → Fin 4 → ℝ), solution t₀ x →
            dist (x t₀) σ₀ < δ → ∀ t : ℝ, t₀ ≤ t → dist (x t) σ₀ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
          ∀ (t₀ : ℝ) (x : ℝ → Fin 4 → ℝ), solution t₀ x →
            ∀ t : ℝ, t₀ + T ≤ t → dist (x t) σ₀ < ε))

end WantedExt.Biology.CaputoSicaDiseaseFreeStabilityWanted
