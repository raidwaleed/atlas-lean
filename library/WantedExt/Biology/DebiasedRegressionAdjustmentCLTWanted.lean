/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Causality.CausalIdentification

@[expose] public section

namespace WantedExt.Biology.DebiasedRegressionAdjustmentCLTWanted

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality
open scoped BigOperators Matrix Topology

open Classical in
/-- **Asymptotic normality of the debiased estimator.** Consider finite populations with
$n\to\infty$ and $p\ge 2$ covariates (arXiv:1806.07585v3, Section 3.1, display (17)).
Complete randomization selects $n_1$ treated units
and leaves $n_0=n-n_1$ controls, with both arms nonempty. Centering the full-column-rank
matrix $X$ makes the population intercept in arm $t$ the mean of $Y(t)$. Write $e(t)$ for
the population regression residuals and $H=X(X^\top X)^{-1}X^\top$ for the hat matrix.
Its maximum diagonal entry $\kappa$ satisfies $p/n\le\kappa\le 1$.

In each arm take any least-squares fit with an intercept, giving fitted intercept
$\hat\mu_t$ and residuals $\hat e_i$ for $i\in T_t$. Set
$\hat\Delta_t=n_t^{-1}\sum_{i\in T_t}\hat e_i H_{ii}$ and
$\hat\tau^{\rm de}_{\rm adj}=\hat\mu_1-\hat\mu_0-
(n_1\hat\Delta_0/n_0-n_0\hat\Delta_1/n_1)$.
The arm fractions are bounded away from zero, and $\kappa\log p=o(1)$ controls leverage.
The residual correlation exceeds $-1+\eta$ for some fixed $\eta>0$, ruling out perfect
negative correlation and requiring both residual vectors to be nonzero. No single residual
dominates: $E_\infty^2/(nE_2)=o(1)$, where $E_\infty=\max_{i,t}|e_i(t)|$ and
$E_2=n^{-1}\max_t\|e(t)\|_2^2$.

If $\kappa^2p\log p=o(1)$, then
$\sqrt n(\hat\tau^{\rm de}_{\rm adj}-\tau)/\sigma_n\Rightarrow N(0,1)$, where $\tau$ is
the finite-population average treatment effect and
$\sigma_n^2=\|e(1)\|_2^2/n_1+\|e(0)\|_2^2/n_0-\|e(1)-e(0)\|_2^2/n$.
When $\kappa=O(p/n)$ the growth condition is equivalent to
$p=o(n^{2/3}/(\log n)^{1/3})$.

Source: Lihua Lei and Peng Ding, “Regression adjustment in completely randomized experiments
with a diverging number of covariates,” *Biometrika* (2020), doi:10.1093/biomet/asaa103;
locations in arXiv:1806.07585v3, Section 2, Section 3.1, Theorem 3.4 and Eq. (10). -/
theorem_wanted tendsto_randExp_debiasedRegressionAdjustedATE
    (n p n₁ : ℕ → ℕ)
    (_hn : Tendsto n atTop atTop)
    (_hp : ∀ k, 2 ≤ p k)
    (_hArms : ∀ k, 0 < n₁ k ∧ n₁ k < n k)
    (X : (k : ℕ) → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (Y : (k : ℕ) → Bool → Fin (n k) → ℝ)
    (_hCenter : ∀ k (j : Fin (p k)), (∑ i, X k i j) = 0)
    (_hRank : ∀ k, Function.Injective (X k).mulVec)
    (a : (k : ℕ) → Bool → Finset (Fin (n k)) → ℝ)
    (b : (k : ℕ) → Bool → Finset (Fin (n k)) → Fin (p k) → ℝ) :
    let n₀ := fun k => n k - n₁ k
    let gramInv := fun k => ((X k).transpose * X k)⁻¹
    let μ := fun k t => popMean (Y k t)
    let β := fun k t => (gramInv k).mulVec ((X k).transpose.mulVec (Y k t))
    let residual := fun (k : ℕ) (t : Bool) (u : ℝ) (v : Fin (p k) → ℝ)
        (i : Fin (n k)) => Y k t i - u - (X k).mulVec v i
    let e := fun k t => residual k t (μ k t) (β k t)
    let lev := fun (k : ℕ) (i : Fin (n k)) => (X k * gramInv k * (X k).transpose) i i
    let κ := fun k => sSup (Set.range (lev k))
    let ss := fun k t => ∑ i : Fin (n k), (e k t i) ^ 2
    let eTwo := fun k => max (ss k false) (ss k true) / (n k : ℝ)
    let eInf := fun k => sSup (Set.range (fun i : Fin (n k) =>
      max (abs (e k false i)) (abs (e k true i))))
    let σsq := fun k =>
      ss k true / (n₁ k : ℝ) + ss k false / (n₀ k : ℝ) -
        (∑ i : Fin (n k), (e k true i - e k false i) ^ 2) / (n k : ℝ)
    let fittedResidual := fun (k : ℕ) (t : Bool) (A : Finset (Fin (n k))) =>
      residual k t (a k t A) (b k t A)
    let Δ := fun (k : ℕ) (t : Bool) (A : Finset (Fin (n k))) =>
      (∑ i ∈ A, fittedResidual k t A i * lev k i) / (A.card : ℝ)
    let est := fun (k : ℕ) (S : Finset (Fin (n k))) =>
      a k true S - a k false Sᶜ -
        ((n₁ k : ℝ) * Δ k false Sᶜ / (n₀ k : ℝ) -
          (n₀ k : ℝ) * Δ k true S / (n₁ k : ℝ))
    let Z := fun (k : ℕ) (S : Finset (Fin (n k))) =>
      Real.sqrt (n k : ℝ) * (est k S - ate (Y k false) (Y k true)) / Real.sqrt (σsq k)
    let growth : Prop :=
      Tendsto (fun k => (κ k) ^ 2 * (p k : ℝ) * Real.log (p k : ℝ)) atTop (𝓝 0)
    let regular : Prop :=
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, κ k ≤ C * ((p k : ℝ) / (n k : ℝ))
    let dimRate : Prop :=
      Tendsto (fun k => (p k : ℝ) /
        ((n k : ℝ) ^ (2 / 3 : ℝ) / (Real.log (n k : ℝ)) ^ (1 / 3 : ℝ))) atTop (𝓝 0)
    ∀ (_hOLS : ∀ (k : ℕ) (t : Bool) (A : Finset (Fin (n k))),
        A.card = (if t then n₁ k else n₀ k) →
        ∀ (u : ℝ) (v : Fin (p k) → ℝ),
          (∑ i ∈ A, (fittedResidual k t A i) ^ 2) ≤
            ∑ i ∈ A, (residual k t u v i) ^ 2)
      (_hA1 : ∃ C : ℝ, ∀ᶠ k in atTop,
        (n k : ℝ) / (n₁ k : ℝ) ≤ C ∧ (n k : ℝ) / (n₀ k : ℝ) ≤ C)
      (_hA2 : Tendsto (fun k => κ k * Real.log (p k : ℝ)) atTop (𝓝 0))
      (_hA3 : ∃ η : ℝ, 0 < η ∧ ∀ k,
        (-1 + η) * Real.sqrt (ss k true) * Real.sqrt (ss k false) <
          ∑ i : Fin (n k), e k true i * e k false i)
      (_hA4 : Tendsto (fun k => (eInf k) ^ 2 / ((n k : ℝ) * eTwo k)) atTop (𝓝 0)),
      (∀ k, (p k : ℝ) / (n k : ℝ) ≤ κ k ∧ κ k ≤ 1) ∧
      (regular → (growth ↔ dimRate)) ∧
      (growth → ∀ z : ℝ,
        Tendsto (fun k => randExp (n₁ k) (fun S : Finset (Fin (n k)) =>
          if Z k S ≤ z then (1 : ℝ) else 0)) atTop
          (𝓝 ((gaussianReal 0 1).real (Set.Iic z))))

end WantedExt.Biology.DebiasedRegressionAdjustmentCLTWanted
