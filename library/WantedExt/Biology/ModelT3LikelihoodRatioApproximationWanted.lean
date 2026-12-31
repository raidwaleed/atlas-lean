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

namespace WantedExt.Biology.ModelT3LikelihoodRatioApproximationWanted

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

/-- **Model T3 likelihood ratio approximation.** Let $\phi=e^{-t}$. The assumption
$t\geq 0$ puts the true probability vector $(1-2\phi/3,\phi/3,\phi/3)$ on the
$C\mid AB$ branch of the null model. For $n$ independent gene trees, let
$\Lambda_n$ be twice the difference of the log-likelihood suprema over the open
simplex and over the three-branch null model.

Put $\mu_n=\sqrt{2n}(1-\phi)/\sqrt{\phi(3-2\phi)}$ and
$\alpha=\arctan(1/\sqrt{3(3-2\phi)})$. For independent
$Z\sim\mathcal N(0,1)$ and $\bar Z\sim\mathcal N(\mu_n,1)$, put
$$
L_n=\min\left\{
Z^2+\tfrac12(1-\operatorname{sgn}(\bar Z))\bar Z^2,\;
\sin^2(\alpha)\bigl(Z+\cot(\alpha)\operatorname{sgn}(Z)\bar Z\bigr)^2
\right\}.
$$
At each $n\geq 1$, the squared distance from a standard bivariate normal point
to the three extended null rays in Fisher coordinates centered at the true
point has exactly the law of $L_n$. For every real $x$ and fixed $t$,
$\Pr(\Lambda_n\leq x)-\Pr(L_n\leq x)\to 0$ as $n\to\infty$.

Jonathan D. Mitchell, Elizabeth S. Allman, and John A. Rhodes, “Hypothesis
testing near singularities and boundaries,” Electronic Journal of Statistics
13 (2019), 2150–2193; locations in arXiv:1806.08458v1, §4, Proposition 4.1. -/
theorem_wanted modelT3_likelihoodRatio_approximation (t : ℝ) (_ht : 0 ≤ t) :
    let φ := Real.exp (-t)
    let θ : Fin 3 → ℝ := fun i => if i = 0 then 1 - 2 * φ / 3 else φ / 3
    let plane : Set (Fin 3 → ℝ) := {p | (∑ i, p i) = 1}
    let simplex : Set (Fin 3 → ℝ) := {p ∈ plane | ∀ i, 0 < p i}
    let rays : Set (Fin 3 → ℝ) := {p ∈ plane |
      (p 1 = p 2 ∧ p 1 ≤ p 0) ∨
      (p 0 = p 2 ∧ p 0 ≤ p 1) ∨
      (p 0 = p 1 ∧ p 0 ≤ p 2)}
    let logL (n : ℕ) (g : Fin n → Fin 3) (p : Fin 3 → ℝ) : ℝ :=
      ∑ j, Real.log (p (g j))
    let Λ (n : ℕ) (g : Fin n → Fin 3) : ℝ :=
      2 * (sSup ((logL n g) '' simplex) -
        sSup ((logL n g) '' (simplex ∩ rays)))
    let sampleCDF (n : ℕ) (x : ℝ) : ℝ :=
      ∑ g : Fin n → Fin 3,
        if Λ n g ≤ x then (∏ j : Fin n, θ (g j)) else 0
    let h (n : ℕ) (p : Fin 3 → ℝ) : ℝ × ℝ :=
      (Real.sqrt (n : ℝ) * (p 1 - p 2) / Real.sqrt (2 * θ 1),
       Real.sqrt (n : ℝ) * (p 0 - θ 0) / Real.sqrt (θ 0 * (1 - θ 0)))
    let rayStat (n : ℕ) (u : ℝ × ℝ) : ℝ :=
      sInf ((fun p : Fin 3 → ℝ =>
        (u.1 - (h n p).1) ^ 2 + (u.2 - (h n p).2) ^ 2) '' rays)
    let μ (n : ℕ) : ℝ :=
      Real.sqrt (2 * (n : ℝ)) * (1 - φ) / Real.sqrt (φ * (3 - 2 * φ))
    let α := Real.arctan (1 / Real.sqrt (3 * (3 - 2 * φ)))
    let sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
    let L (z : ℝ × ℝ) : ℝ :=
      min (z.1 ^ 2 + (1 - sgn z.2) / 2 * z.2 ^ 2)
        ((Real.sin α) ^ 2 * (z.1 + (Real.tan α)⁻¹ * sgn z.1 * z.2) ^ 2)
    let γ : Measure ℝ := gaussianReal 0 1
    let approxCDF (n : ℕ) (x : ℝ) : ℝ :=
      ((γ.prod (gaussianReal (μ n) 1)) {z : ℝ × ℝ | L z ≤ x}).toReal
    (∀ n : ℕ, 0 < n → ∀ x : ℝ,
      ((γ.prod γ) {u : ℝ × ℝ | rayStat n u ≤ x}).toReal = approxCDF n x) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => sampleCDF n x - approxCDF n x) atTop (𝓝 0))

end WantedExt.Biology.ModelT3LikelihoodRatioApproximationWanted
