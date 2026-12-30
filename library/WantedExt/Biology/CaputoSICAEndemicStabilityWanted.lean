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

open MeasureTheory
open scoped Interval

namespace WantedExt.Biology.CaputoSICAEndemicStabilityWanted

/-- **Uniform asymptotic stability of the endemic Caputo SICA equilibrium.**
For each fractional order $0<\alpha<1$, if the basic reproduction number satisfies
$R_0>1$, the feasible region $\Omega$ contains exactly one equilibrium with $I>0$.
This equilibrium $\Sigma_*$ lies in the interior of $\Omega$ and is uniformly
asymptotically stable there. For each $\varepsilon>0$, a single $\delta>0$ keeps
every interior trajectory starting within $\delta$ of $\Sigma_*$ within
$\varepsilon$ of it at all later times. There is also a fixed radius $r>0$ such
that, for each $\varepsilon>0$, one elapsed time $T\geq 0$ suffices for every
such trajectory starting within $r$ to remain within $\varepsilon$ thereafter.

Recruitment, effective contact, relative infectiousness and return rates are
nonnegative. Natural mortality is positive, so the population bound
$\Lambda/\mu$ is defined. Positive progression rates $\rho,\phi$ and positive
AIDS mortality $d$ allow the endemic state to have all four coordinates positive
and total population strictly below that bound. Trajectories are continuous
from their initial time and continuously differentiable thereafter; the Caputo
integrals exist and the four equations hold at every $t>t_0$.

Cristiana J. Silva and Delfim F. M. Torres, “Stability of a fractional HIV/AIDS
model,” *Mathematics and Computers in Simulation* 164 (2019), 180–190,
doi:10.1016/j.matcom.2019.03.016; arXiv:1903.02534v1, Definition 2.1,
Section 3 and Theorem 3.2. -/
theorem_wanted endemicEquilibrium_uniformlyAsymptoticallyStable
    (Λ β μ d ηC ηA ρ φ ω γ α : ℝ)
    (_hΛ : 0 ≤ Λ) (_hβ : 0 ≤ β) (_hμ : 0 < μ) (_hd : 0 < d)
    (_hηC : 0 ≤ ηC) (_hηA : 0 ≤ ηA) (_hρ : 0 < ρ) (_hφ : 0 < φ)
    (_hω : 0 ≤ ω) (_hγ : 0 ≤ γ) (_hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ξ₁ := γ + μ + d
    let ξ₂ := ω + μ
    let N := β * (ξ₂ * (ξ₁ + ρ * ηA) + ηC * φ * ξ₁)
    let D := μ * (ξ₂ * (ρ + ξ₁) + φ * ξ₁ + ρ * d) + ρ * ω * d
    let R₀ := (Λ / μ) * (N / D)
    let Ω : Set (Fin 4 → ℝ) :=
      {x | (∀ j, 0 ≤ x j) ∧ x 0 + x 1 + x 2 + x 3 ≤ Λ / μ}
    let F : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x =>
      let incidence := β * (x 1 + ηC * x 2 + ηA * x 3) * x 0
      ![Λ - incidence - μ * x 0,
        incidence - (ρ + φ + μ) * x 1 + ω * x 2 + γ * x 3,
        φ * x 1 - ξ₂ * x 2,
        ρ * x 1 - ξ₁ * x 3]
    let q := (Λ * N - μ * D) / (D * N)
    let p : Fin 4 → ℝ := ![D / N, ξ₁ * ξ₂ * q, φ * ξ₁ * q, ρ * ξ₂ * q]
    let interiorSolution : ℝ → (ℝ → Fin 4 → ℝ) → Prop := fun t₀ u =>
      u t₀ ∈ interior Ω ∧
      ContinuousOn u (Set.Ici t₀) ∧
      (∀ j : Fin 4, ContDiffOn ℝ 1 (fun s : ℝ => u s j) (Set.Ioi t₀)) ∧
      ∀ t : ℝ, t₀ < t → ∀ j : Fin 4,
        let g : ℝ → ℝ := fun s => deriv (fun z : ℝ => u z j) s / (t - s) ^ α
        IntervalIntegrable g volume t₀ t ∧
          (∫ s in t₀..t, g s) / Real.Gamma (1 - α) = F (u t) j
    1 < R₀ →
      p ∈ interior Ω ∧
      {y : Fin 4 → ℝ | y ∈ Ω ∧ 0 < y 1 ∧ F y = 0} = {p} ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (t₀ : ℝ) (u : ℝ → Fin 4 → ℝ), interiorSolution t₀ u →
          dist (u t₀) p < δ →
          ∀ t : ℝ, t₀ ≤ t → dist (u t) p < ε) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
        ∀ (t₀ : ℝ) (u : ℝ → Fin 4 → ℝ), interiorSolution t₀ u →
          dist (u t₀) p < r →
          ∀ t : ℝ, t₀ + T ≤ t → dist (u t) p < ε)

end WantedExt.Biology.CaputoSICAEndemicStabilityWanted
