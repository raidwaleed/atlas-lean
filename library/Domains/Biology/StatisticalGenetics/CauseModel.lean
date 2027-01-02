/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# The CAUSE model of correlated and uncorrelated pleiotropy

For an exposure `M` and an outcome `Y` with GWAS summary statistics at a variant `j`, the CAUSE
model of Morrison, Knoblauch, Marcus, Stephens and He has two parts.

* **Measurement model.** Given the true marginal associations `(β_M, β_Y)`, the estimates
  `(β̂_M, β̂_Y)` are bivariate normal with mean `(β_M, β_Y)` and covariance `overlapCovariance`:
  variances `ŝ_M²`, `ŝ_Y²` and covariance `ρ ŝ_M ŝ_Y`, with `ρ ∈ (-1, 1)` the sample-overlap
  correlation.
* **Structural model.** With an indicator `Z` of variants acting on `M` through a heritable shared
  factor (`Z ~ Bernoulli(q)`, independently across variants),
  `β_Y = γ β_M + Z η β_M + θ` (`outcomeEffect`), where `γ` is the causal effect of `M` on `Y`,
  `η` the effect of the shared factor on `Y` (correlated pleiotropy), and `θ` an uncorrelated
  pleiotropic effect.

Integrating out `Z` gives the two-component likelihood `causeLikelihood`. With `q = 0` and
`θ = 0` the structural model reduces to `β_Y = γ β_M`, the proportionality assumed by the
inverse-variance-weighted estimator (`MendelianRandomization.ivw`). Causality is tested by
comparing the sharing model (`γ = 0`) with the causal model (`γ` free).

The bivariate normal density is `MetaMathlibExt.multivariateGaussianPDFReal` on
`EuclideanSpace ℝ (Fin 2)`, with the coordinates `(β̂_M, β̂_Y)` written `!₂[β̂_M, β̂_Y]`.

## References

* J. Morrison, N. Knoblauch, J. H. Marcus, M. Stephens and X. He, *Mendelian randomization
  accounting for correlated and uncorrelated pleiotropic effects using genome-wide summary
  statistics*, Nature Genetics 52 (2020), 740–747, doi:10.1038/s41588-020-0631-4, Results,
  Equation (2), and Methods, Equations (3)–(5) (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.CauseModel

/-- **Sample-overlap covariance of the CAUSE measurement model.** For standard errors
$\hat s_M, \hat s_Y$ of the exposure and outcome estimates at a variant and a sample-overlap
correlation $\rho$ (intended in $(-1, 1)$), the covariance matrix
$$S(\rho) = \begin{pmatrix} \hat s_M^2 & \rho\, \hat s_M \hat s_Y \\
\rho\, \hat s_M \hat s_Y & \hat s_Y^2 \end{pmatrix}$$
of the estimates $(\hat\beta_M, \hat\beta_Y)$ given the true associations. -/
noncomputable def overlapCovariance (sM sY ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sM ^ 2, ρ * sM * sY; ρ * sM * sY, sY ^ 2]

/-- **Structural model of CAUSE.** For a causal effect $\gamma$ of the exposure on the outcome, an
effect $\eta$ of the heritable shared factor on the outcome, a true exposure association $\beta_M$,
an uncorrelated pleiotropic effect $\theta$ and the indicator $Z$ (`z`) of acting through the
shared factor, the true outcome association
$\beta_Y = \gamma \beta_M + Z \eta \beta_M + \theta$. -/
noncomputable def outcomeEffect (γ η βM θ : ℝ) (z : Bool) : ℝ :=
  γ * βM + (if z then η * βM else 0) + θ

/-- **The CAUSE likelihood of one variant.** For estimates $(\hat\beta_M, \hat\beta_Y)$ with
standard errors $\hat s_M, \hat s_Y$ and sample-overlap correlation $\rho$, a true exposure
association $\beta_M$, an uncorrelated pleiotropic effect $\theta$, the causal effect $\gamma$,
the shared-factor effect $\eta$ and the proportion $q$ of variants acting through the shared
factor, the measurement density integrated over $Z \sim \mathrm{Bernoulli}(q)$:
$$q\, \mathcal N_2\!\left(\begin{pmatrix}\beta_M\\ (\gamma+\eta)\beta_M + \theta\end{pmatrix},
S(\rho)\right) + (1 - q)\, \mathcal N_2\!\left(\begin{pmatrix}\beta_M\\ \gamma\beta_M + \theta
\end{pmatrix}, S(\rho)\right),$$
each bivariate normal density (`multivariateGaussianPDFReal`) evaluated at
$(\hat\beta_M, \hat\beta_Y)$, with $S(\rho)$ the `overlapCovariance`. The two means are those of
`outcomeEffect` with $Z = 1$ and $Z = 0$. -/
noncomputable def causeLikelihood (bM bY sM sY ρ βM θ γ η q : ℝ) : ℝ :=
  q * MetaMathlibExt.multivariateGaussianPDFReal !₂[βM, (γ + η) * βM + θ]
      (overlapCovariance sM sY ρ) !₂[bM, bY] +
    (1 - q) * MetaMathlibExt.multivariateGaussianPDFReal !₂[βM, γ * βM + θ]
      (overlapCovariance sM sY ρ) !₂[bM, bY]

end Domains.Biology.StatisticalGenetics.CauseModel
