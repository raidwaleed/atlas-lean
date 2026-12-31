/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.Probability.Causality.CausalIdentification

@[expose] public section

namespace WantedExt.Biology.RegressionAdjustedEstimatorExpansionWanted

open Filter MathlibExt.Probability.Causality
open scoped BigOperators Matrix Topology

open Classical in
/-- **Expansion of the regression-adjusted estimator.** Consider a sequence of completely
randomized experiments with fixed potential outcomes, growing population size $n$, and two
nonempty arms. Centering the covariate matrix $X$
makes the population intercept in arm $t$ its potential-outcome mean $\mu_t$; full column
rank makes its population slope $\beta_t=(X^\top X)^{-1}X^\top Y(t)$ unique. Write
$e(t)=Y(t)-\mu_t\mathbf 1-X\beta_t$ for the residual vector,
$H=X(X^\top X)^{-1}X^\top$ for the projection matrix, and $\kappa=\max_i H_{ii}$.
The target is $\tau=\mu_1-\mu_0$. The adjusted estimator is the difference of the two
arm-specific least-squares intercepts, with any fixed choice among minimizing fits.

Assume there are eventually at least two covariates
(arXiv:1806.07585v3, Section 3.1, display (17)).
Suppose both allocation fractions stay bounded away from zero and $\kappa\log p\to 0$.
Then $p/n\le\kappa\le 1$, and the treated-minus-control difference in residual means
$\hat\tau_e$ has mean zero and variance $\sigma_n^2/(n-1)=(1+o(1))\sigma_n^2/n$, where
$\sigma_n^2=\|e(1)\|_2^2/n_1+\|e(0)\|_2^2/n_0-\|e(1)-e(0)\|_2^2/n$.
With $E_2=\max_t\|e(t)\|_2^2/n$ and
$\Delta=\max_t\left|n^{-1}\sum_i e_i(t)H_{ii}\right|$, the expansion is
$\hat\tau_{\mathrm{adj}}-\tau=\hat\tau_e+
O_P\!\left(\Delta+\sqrt{E_2(\kappa^2p\log p+\kappa)/n}\right)$.
The probability is over the uniform choice of the treated set of size $n_1$.

Source: Lihua Lei and Peng Ding, “Regression adjustment in completely randomized
experiments with a diverging number of covariates”, Biometrika (2020),
doi:10.1093/biomet/asaa103; locations in arXiv:1806.07585v3, Section 2, Section 3.1,
Theorem 3.1 and Corollary 3.1. -/
theorem_wanted regressionAdjustedEstimator_expansion
    (n n₁ p : ℕ → ℕ)
    (Y : (k : ℕ) → Bool → Fin (n k) → ℝ)
    (X : (k : ℕ) → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (fit : (k : ℕ) → Bool → Finset (Fin (n k)) → ℝ × (Fin (p k) → ℝ))
    (_hGrowth : Tendsto n atTop atTop)
    (_hArms : ∀ k, 0 < n₁ k ∧ n₁ k < n k)
    (_hDim : ∀ᶠ k in atTop, 2 ≤ p k)
    (_hCenter : ∀ k (j : Fin (p k)), (∑ i, X k i j) = 0)
    (_hRank : ∀ k, LinearIndependent ℝ
      (fun j : Fin (p k) => fun i : Fin (n k) => X k i j)) :
    let n₀ (k : ℕ) := n k - n₁ k
    let μ (k : ℕ) (t : Bool) := popMean (Y k t)
    let gramInv (k : ℕ) := ((X k).transpose * X k)⁻¹
    let β (k : ℕ) (t : Bool) :=
      (gramInv k).mulVec ((X k).transpose.mulVec (Y k t))
    let e (k : ℕ) (t : Bool) (i : Fin (n k)) :=
      Y k t i - μ k t - (X k).mulVec (β k t) i
    let H (k : ℕ) := X k * gramInv k * (X k).transpose
    let κ (k : ℕ) := sSup (Set.range (fun i : Fin (n k) => H k i i))
    let ss (k : ℕ) (t : Bool) := ∑ i, (e k t i) ^ 2
    let E₂ (k : ℕ) := max (ss k false) (ss k true) / (n k : ℝ)
    let leverageMean (k : ℕ) (t : Bool) := popMean (fun i => e k t i * H k i i)
    let Δ (k : ℕ) := max (abs (leverageMean k false)) (abs (leverageMean k true))
    let rate (k : ℕ) :=
      Δ k + Real.sqrt (E₂ k * ((κ k) ^ 2 * (p k : ℝ) * Real.log (p k : ℝ) + κ k) /
        (n k : ℝ))
    let loss (k : ℕ) (t : Bool) (A : Finset (Fin (n k))) (ab : ℝ × (Fin (p k) → ℝ)) :=
      ∑ i ∈ A, (Y k t i - ab.1 - (X k).mulVec ab.2 i) ^ 2
    let τ (k : ℕ) := ate (Y k false) (Y k true)
    let τadj (k : ℕ) (S : Finset (Fin (n k))) :=
      (fit k true S).1 - (fit k false (Sᶜ)).1
    let τe (k : ℕ) := diffInMeans (e k false) (e k true)
    let v (k : ℕ) := randExp (n₁ k) (fun S => (τe k S) ^ 2)
    let σSq (k : ℕ) :=
      ss k true / (n₁ k : ℝ) + ss k false / (n₀ k : ℝ) -
        (∑ i, (e k true i - e k false i) ^ 2) / (n k : ℝ)
    ∀ (_hFit : ∀ k (t : Bool) (A : Finset (Fin (n k))),
        A.card = (if t then n₁ k else n₀ k) →
        ∀ ab : ℝ × (Fin (p k) → ℝ), loss k t A (fit k t A) ≤ loss k t A ab)
      (_hAllocation : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
        (n k : ℝ) / (n₁ k : ℝ) ≤ C ∧ (n k : ℝ) / (n₀ k : ℝ) ≤ C)
      (_hLeverage : Tendsto (fun k => κ k * Real.log (p k : ℝ)) atTop (𝓝 0)),
      (∀ k, τ k = μ k true - μ k false ∧
        (p k : ℝ) / (n k : ℝ) ≤ κ k ∧ κ k ≤ 1 ∧
        randExp (n₁ k) (τe k) = 0 ∧ v k = σSq k / ((n k : ℝ) - 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        |v k - σSq k / (n k : ℝ)| ≤ ε * |σSq k / (n k : ℝ)|) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
        randExp (n₁ k) (fun S : Finset (Fin (n k)) =>
          if M * rate k < |τadj k S - τ k - τe k S| then (1 : ℝ) else 0) ≤ ε)

end WantedExt.Biology.RegressionAdjustedEstimatorExpansionWanted
