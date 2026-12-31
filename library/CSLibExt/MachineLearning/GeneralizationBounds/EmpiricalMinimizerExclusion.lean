/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SquaredExcessRisk
public import CSLibExt.MachineLearning.PACLearning.RiskERMBridge

/-!
# Exclusion of empirical minimizers by positive excess loss

Learning bounds for least squares often show that, on a good sample, every predictor far from the
best one $f^*$ has a larger empirical risk than $f^*$. Then no empirical risk minimizer can be far
from $f^*$: if every $f$ in the class with $\|f - f^*\|_{L^2(\mu)} \ge \rho$ has
$\widehat R(f) - \widehat R(f^*) > 0$, every minimizer $\hat f$ of $\widehat R$ over the class
satisfies $\|\hat f - f^*\|_{L^2(\mu)} < \rho$.

* `CSLibExt.MachineLearning.GeneralizationBounds.eLpNorm_sub_lt_of_isERM`: the exclusion.

The squared loss and its empirical risk come from `CSLibExt.ComputerScience.SquaredExcessRisk`,
and empirical risk minimizers from `CSLibExt.MachineLearning.PACLearning.RiskERMBridge`.

## References

* S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21,
  <https://doi.org/10.1145/2699439>.
-/

@[expose] public section

open MeasureTheory Cslib.MachineLearning.PACLearning

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Exclusion of empirical minimizers by positive excess loss. Let $\mu$ be a measure on a
measurable space $\mathcal X$, let $\mathcal F$ be a set of real functions on $\mathcal X$ with
$f^* \in \mathcal F$, let $(X_1, Y_1), \dots, (X_N, Y_N)$ be a sample in
$\mathcal X \times \mathbb R$ with $N \ge 1$, let
$\widehat R(f) = \frac1N \sum_{i \le N} (f(X_i) - Y_i)^2$, and let $\rho$ be real. Suppose that
every $f \in \mathcal F$ with $\|f - f^*\|_{L^2(\mu)} \ge \rho$ satisfies
$\widehat R(f) - \widehat R(f^*) > 0$. Then every minimizer $\hat f$ of $\widehat R$ over
$\mathcal F$ satisfies $\|\hat f - f^*\|_{L^2(\mu)} < \rho$.** Here
$\|g\|_{L^2(\mu)}$ is the square root of the nonnegative integral of $|g|^2$ when $g$ is almost
everywhere strongly measurable, and $+\infty$ otherwise. The statement does not assert that a
minimizer exists.

Source: S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015),
Article 21, <https://doi.org/10.1145/2699439>; the argument after (3.1) in Section 3 of the
preprint <https://arxiv.org/abs/1401.0304>. -/
theorem eLpNorm_sub_lt_of_isERM {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) {N : ℕ}
    [NeZero N] {F : Set (𝒳 → ℝ)} {fstar : 𝒳 → ℝ} (hstar : fstar ∈ F) (S : Fin N → 𝒳 × ℝ)
    {ρ : ℝ} (hρ : ∀ f ∈ F, ENNReal.ofReal ρ ≤ eLpNorm (f - fstar) 2 μ →
      0 < empiricalRisk squaredLoss S f - empiricalRisk squaredLoss S fstar)
    {fhat : 𝒳 → ℝ} (hfhat : IsERM squaredLoss F S fhat) :
    eLpNorm (fhat - fstar) 2 μ < ENNReal.ofReal ρ := by
  by_contra h
  have h1 := hρ fhat hfhat.1 (not_lt.1 h)
  have h2 := hfhat.2 fstar hstar
  linarith

end CSLibExt.MachineLearning.GeneralizationBounds
