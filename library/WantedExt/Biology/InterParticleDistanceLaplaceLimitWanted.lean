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

namespace WantedExt.Biology.InterParticleDistanceLaplaceLimitWanted

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-- **Laplace limit of one inter-particle distance.** Let $N=m+2$ particles evolve
from independent, identically distributed initial positions
(locations in arXiv:2409.19175v1, §1). At each step, independently of the history, choose a uniform
ordered pair $(i,j)$ of distinct particles and replace $X_i$ by $X_j+\Delta$,
leaving the other positions unchanged. The offset is independent of the pair and
has a fixed symmetric law with mean zero and finite second moment $\sigma^2$,
where $\sigma>0$ is its standard deviation.

For each $N$, let $\mu_N$ be the long-time weak limit of the law of the signed
distance $D^n_{12}=(X^n_1-X^n_2)/\sqrt{N}$. Then $\mu_N$ converges weakly to
a centered Laplace law of variance $\sigma^2$. Its characteristic function,
the pointwise limit of the characteristic functions of $\mu_N$, is
$2/(2+\sigma^2s^2)$. Its density is
$\exp(-\sqrt{2}\lvert y\rvert/\sigma)/(\sqrt{2}\,\sigma)$.

Source: Cecilia González-Tokman and Dietmar B. Oelz, “Asymptotic limits of
transient patterns in a continuous-space interacting particle system”,
arXiv:2409.19175v1, §§1–2, Theorem 3.1 (for $\mu_N$), and Corollary 3.3. -/
theorem_wanted interParticleDistance_laplaceLimit
    (σ : ℝ) (_hσ : 0 < σ) (ρ : ProbabilityMeasure ℝ)
    (_hsymm : Measure.map (fun d : ℝ => -d) (ρ : Measure ℝ) = (ρ : Measure ℝ))
    (_hcenter : (∫ d : ℝ, d ∂(ρ : Measure ℝ)) = 0)
    (_hfinite : Integrable (fun d : ℝ => d ^ 2) (ρ : Measure ℝ))
    (_hsecond : (∫ d : ℝ, d ^ 2 ∂(ρ : Measure ℝ)) = σ ^ 2)
    (P : (m : ℕ) → ProbabilityMeasure (ℕ → Fin (m + 2) → ℝ))
    (_hiid : ∀ m : ℕ,
      let q := (P m : Measure (ℕ → Fin (m + 2) → ℝ))
      let X₀ := fun (i : Fin (m + 2)) (x : ℕ → Fin (m + 2) → ℝ) => x 0 i
      iIndepFun X₀ q ∧
        ∀ i j : Fin (m + 2), Measure.map (X₀ i) q = Measure.map (X₀ j) q)
    (_hstep : ∀ m n : ℕ,
      let q := (P m : Measure (ℕ → Fin (m + 2) → ℝ))
      let past := fun (x : ℕ → Fin (m + 2) → ℝ) (k : Fin (n + 1)) => x k.val
      let movePair := fun (i j : Fin (m + 2))
          (z : (ℕ → Fin (m + 2) → ℝ) × ℝ) =>
        (past z.1, fun k : Fin (m + 2) =>
          if k = i then z.1 n j + z.2 else z.1 n k)
      Measure.map (fun x => (past x, x (n + 1))) q =
        (((m : ℝ≥0∞) + 2) * ((m : ℝ≥0∞) + 1))⁻¹ •
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            if i = j then 0 else Measure.map (movePair i j) (q.prod (ρ : Measure ℝ))))
    (μ : ℕ → ProbabilityMeasure ℝ)
    (_hlong : ∀ (m : ℕ) (f : BoundedContinuousFunction ℝ ℝ),
      let N : ℝ := (m : ℝ) + 2
      let gap := fun (n : ℕ) (x : ℕ → Fin (m + 2) → ℝ) =>
        let meanPos := (∑ k : Fin (m + 2), x n k) / N
        let barX := fun k : Fin (m + 2) => (x n k - meanPos) / Real.sqrt N
        barX 0 - barX 1
      Tendsto
        (fun n : ℕ => ∫ x, f (gap n x) ∂(P m : Measure (ℕ → Fin (m + 2) → ℝ)))
        atTop (𝓝 (∫ y : ℝ, f y ∂(μ m : Measure ℝ)))) :
    ∃ L : ProbabilityMeasure ℝ,
      Tendsto μ atTop (𝓝 L) ∧
      (∀ s : ℝ, Tendsto (fun m : ℕ => charFun (μ m : Measure ℝ) s)
        atTop (𝓝 (charFun (L : Measure ℝ) s))) ∧
      (∀ s : ℝ, charFun (L : Measure ℝ) s =
        ((2 / (2 + σ ^ 2 * s ^ 2) : ℝ) : ℂ)) ∧
      (L : Measure ℝ) = (volume : Measure ℝ).withDensity (fun y : ℝ =>
        ENNReal.ofReal (Real.exp (-(Real.sqrt 2 * |y|) / σ) / (Real.sqrt 2 * σ))) ∧
      (∫ y : ℝ, y ∂(L : Measure ℝ)) = 0 ∧
      (∫ y : ℝ, y ^ 2 ∂(L : Measure ℝ)) = σ ^ 2

end WantedExt.Biology.InterParticleDistanceLaplaceLimitWanted
