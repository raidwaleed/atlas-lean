/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace WantedExt.Biology.ModelT1LikelihoodRatioApproximationWanted

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-- **Model T1 likelihood ratio approximation.** For a nonnegative internal branch length
$t$, let $\phi_0=e^{-t}$ and let $p=(1-2\phi_0/3,\phi_0/3,\phi_0/3)$. For $n$ independent
draws from $p$, let $\Lambda_n$ be twice the difference of the log-likelihood suprema over
the open probability simplex and over its subset $p_1\ge p_2=p_3$.

For every $n\ge 1$, put $d_n=\sqrt{n}(p_1-1/3)/\sqrt{p_1(1-p_1)}$. In the Gaussian
comparison, the squared distance of $(U,V+d_n)$ to the ray $\{(0,r):r\ge 0\}$, for
independent standard normals $U,V$, has the law of
$\widetilde\Lambda_n=Z^2+\tfrac12(1-\operatorname{sgn}(\bar Z))\bar Z^2$.
Here $Z$ and $\bar Z$ are independent normals of unit variance with respective means
zero and $\mu_0=\sqrt{2n}(1-\phi_0)/\sqrt{\phi_0(3-2\phi_0)}$.
At fixed $t$, for every real $x$, the difference
$\Pr(\Lambda_n\le x)-\Pr(\widetilde\Lambda_n\le x)$ tends to zero as $n\to\infty$.

Mitchell, Allman and Rhodes, “Hypothesis testing near singularities and boundaries”;
locations in arXiv:1806.08458v1, Section 5, Proposition 5.1. -/
theorem_wanted modelT1_likelihoodRatio_approximation (t : ℝ) (_ht : 0 ≤ t) :
    let φ : ℝ := Real.exp (-t)
    let p : Fin 3 → ℝ := fun j => if j = 0 then 1 - 2 * φ / 3 else φ / 3
    let Δ : Set (Fin 3 → ℝ) := {q | (∀ j, 0 < q j) ∧ (∑ j, q j) = 1}
    let nullModel : Set (Fin 3 → ℝ) := {q | q ∈ Δ ∧ q 1 ≤ q 0 ∧ q 1 = q 2}
    let logLik (n : ℕ) (s : Fin n → Fin 3) (q : Fin 3 → ℝ) : ℝ :=
      ∑ i, Real.log (q (s i))
    let Λ (n : ℕ) (s : Fin n → Fin 3) : ℝ :=
      2 * (sSup ((logLik n s) '' Δ) - sSup ((logLik n s) '' nullModel))
    let sampleCDF (n : ℕ) (x : ℝ) : ℝ :=
      ∑ s : (Fin n → Fin 3), if Λ n s ≤ x then (∏ i, p (s i)) else 0
    let γ (m : ℝ) : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal m 1)
    let d (n : ℕ) : ℝ :=
      Real.sqrt (n : ℝ) * (p 0 - 1 / 3) / Real.sqrt (p 0 * (1 - p 0))
    let rayCDF (n : ℕ) (x : ℝ) : ℝ :=
      ((γ 0) {z : ℝ × ℝ |
        sInf ((fun r : ℝ => z.1 ^ 2 + (z.2 + d n - r) ^ 2) '' Set.Ici 0) ≤ x}).toReal
    let μ (n : ℕ) : ℝ :=
      Real.sqrt (2 * (n : ℝ)) * (1 - φ) / Real.sqrt (φ * (3 - 2 * φ))
    let sgn (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0
    let proxyCDF (n : ℕ) (x : ℝ) : ℝ :=
      ((γ (μ n)) {z : ℝ × ℝ |
        z.1 ^ 2 + ((1 - sgn z.2) / 2) * z.2 ^ 2 ≤ x}).toReal
    (∀ n : ℕ, 0 < n → ∀ x : ℝ, rayCDF n x = proxyCDF n x) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ => sampleCDF n x - proxyCDF n x) atTop (𝓝 0))

end WantedExt.Biology.ModelT1LikelihoodRatioApproximationWanted
