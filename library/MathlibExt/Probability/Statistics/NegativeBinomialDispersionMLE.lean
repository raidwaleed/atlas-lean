/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE
public import MathlibExt.Probability.Statistics.Survival.ProcessInference
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Maximum-likelihood estimation of the negative binomial dispersion parameter

For counts $x_1, \dots, x_n$ from the negative binomial law $\mathrm{NB}(m, k)$ with mean $m$
and shape $k$ (`ProbabilityTheory.negBinomialReal k m`), the dispersion parameter $\alpha = 1/k$
is estimated by maximum likelihood at the sample mean $m = \bar x$, with the boundary
$\hat\alpha = 0$ ($\hat k = \infty$) for underdispersed samples. A Wald interval for $\alpha$
gives one for $k$ by inverting and reversing its endpoints, the delta method gives the variance of
$\hat k$, and the method of moments gives a second estimator of $k$.

## Main definitions

* `sampleMean`, `sampleVariance`: the sample mean $\bar x$ and the sample variance $s^2$.
* `dispersionLogLik`: the log-likelihood in $\alpha$ at $m = \bar x$.
* `IsDispersionMLE`: the maximum-likelihood estimate $\hat\alpha$.
* `shapeEstimate`: $\hat k = 1/\hat\alpha$, infinite at $\hat\alpha = 0$.
* `dispersionWaldInterval`, `shapeWaldInterval`: the Wald intervals for $\alpha$ and $k$.
* `shapeDeltaVariance`: the delta-method variance $\sigma^2_{\hat\alpha}/\hat\alpha^4$ of $\hat k$.
* `momentEstimator`: the method-of-moments estimator $\bar x^2/(s^2 - \bar x)$ of $k$.

## Conventions

* A sample is a finite set `s` of observations with counts `x : ι → ℕ`.
* The likelihood is `MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE.nbLikelihood`, the
  product of the masses `negBinomialReal` of the counts.
-/

@[expose] public section

open Finset ProbabilityTheory
open MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE (nbLikelihood)
open MathlibExt.Probability.Statistics.ProcessInference (waldInterval)

namespace MathlibExt.Probability.Statistics.NegativeBinomialDispersionMLE

variable {ι : Type*}

/-- **Sample mean.** For a sample of counts $x_1, \dots, x_n$, the sample mean is
$\bar x = \frac1n\sum_{i=1}^n x_i$; it is the estimate $\hat m$ of the mean $m$.

A nonempty sample, which the quotient needs and the page leaves implicit, is kept as a hypothesis
that the formula does not use.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def sampleMean (s : Finset ι) (x : ι → ℕ) (_hs : s.Nonempty) : ℝ :=
  (∑ p ∈ s, (x p : ℝ)) / s.card

/-- **Sample variance.** For a sample of counts $x_1, \dots, x_n$ with sample mean $\bar x$
(`sampleMean`), the sample variance is $s^2 = \frac1{n-1}\sum_{i=1}^n (x_i - \bar x)^2$.

The divisor is $n - 1$, as on the page, and at least two observations, which this divisor needs,
are kept as a hypothesis.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def sampleVariance (s : Finset ι) (x : ι → ℕ) (hs : 2 ≤ s.card) : ℝ :=
  (∑ p ∈ s, ((x p : ℝ) - sampleMean s x (card_pos.mp (by omega))) ^ 2) / (s.card - 1)

/-- **Log-likelihood of the dispersion parameter.** For a sample of counts $x_1, \dots, x_n$,
not all zero, from the negative binomial law $\mathrm{NB}(m, k)$ with mean $m$ and shape $k$,
reparameterized by $\alpha = 1/k$, the log-likelihood in $\alpha$ with $m = \bar x$
(`sampleMean`) is

$$\ell(\alpha) = \log \prod_{i=1}^n \mathbb P_{\mathrm{NB}(\bar x, 1/\alpha)}(X = x_i),$$

the logarithm of the likelihood
`MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE.nbLikelihood` with shape $1/\alpha$
and mean $\bar x$.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def dispersionLogLik (s : Finset ι) (x : ι → ℕ) (hx : ∃ p ∈ s, x p ≠ 0) (α : ℝ) :
    ℝ :=
  Real.log (nbLikelihood α⁻¹
    (sampleMean s x (by obtain ⟨p, hp, -⟩ := hx; exact ⟨p, hp⟩)) s x)

/-- **Maximum-likelihood estimate of the dispersion parameter.** For a sample of counts
$x_1, \dots, x_n$, not all zero, with sample mean $\bar x$ (`sampleMean`), $\hat\alpha$ maximizes
the log-likelihood in $\alpha$ with $m = \bar x$ (`dispersionLogLik`) over $\alpha > 0$, and
underdispersed samples are assigned the boundary $\hat\alpha = 0$. A sample counts as
underdispersed when its variance with divisor $n$ is at most its mean:

$$\frac1n \sum_{i=1}^n (x_i - \bar x)^2 \le \bar x.$$

With the divisor $n - 1$ or a strict inequality in this criterion, a sample such as $(0, 2)$, whose
log-likelihood decreases on $\alpha > 0$, would have no estimate. The estimate is the exact
maximizer, where the page computes it numerically, and ties between maximizers are not broken; these
readings are introduced here.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
def IsDispersionMLE (s : Finset ι) (x : ι → ℕ) (hx : ∃ p ∈ s, x p ≠ 0) (αhat : ℝ) : Prop :=
  let xbar := sampleMean s x (by obtain ⟨p, hp, -⟩ := hx; exact ⟨p, hp⟩)
  let vn := (∑ p ∈ s, ((x p : ℝ) - xbar) ^ 2) / s.card
  (vn ≤ xbar ∧ αhat = 0) ∨
    (xbar < vn ∧ 0 < αhat ∧
      ∀ α, 0 < α → dispersionLogLik s x hx α ≤ dispersionLogLik s x hx αhat)

/-- **Estimate of the shape.** For an estimate $\hat\alpha \ge 0$ of the dispersion parameter,
the estimate of the shape is $\hat k = 1/\hat\alpha$, with $\hat k = \infty$ at the boundary
$\hat\alpha = 0$; it is a value in $[0, \infty]$.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def shapeEstimate (αhat : ℝ) (_hα : 0 ≤ αhat) : ENNReal :=
  (ENNReal.ofReal αhat)⁻¹

/-- **Wald interval for the dispersion parameter.** For an estimate $\hat\alpha$ with a given
standard error $\sigma_{\hat\alpha}$, the $1 - 2q$ Wald interval for $\alpha$ is

$$\big[\hat\alpha - z_{1-q}\,\sigma_{\hat\alpha},\ \hat\alpha + z_{1-q}\,\sigma_{\hat\alpha}\big],$$

where $z_{1-q}$ is the $(1-q)$-quantile of the standard normal law, $\Phi(z_{1-q}) = 1 - q$; it is
the Wald interval `MathlibExt.Probability.Statistics.ProcessInference.waldInterval` with estimate
$\hat\alpha$, standard error $\sigma_{\hat\alpha}$ and critical value $z_{1-q}$.

The standard error is an input, as on the page. The range $0 < q < 1/2$, $\hat\alpha \ge 0$ and
$\sigma_{\hat\alpha} \ge 0$ are kept as hypotheses that the formula does not use.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
def dispersionWaldInterval (αhat σ q z : ℝ) (_hα : 0 ≤ αhat) (_hq : 0 < q ∧ q < 1 / 2)
    (_hz : cdf (gaussianReal 0 1) z = 1 - q) (_hσ : 0 ≤ σ) : Set ℝ :=
  waldInterval αhat σ z

/-- **Wald interval for the shape.** The interval for the shape $k$ is obtained from the $1 - 2q$
Wald interval $[\hat\alpha - z_{1-q}\sigma_{\hat\alpha}, \hat\alpha + z_{1-q}\sigma_{\hat\alpha}]$
for $\alpha$ (`dispersionWaldInterval`) by inverting the endpoints and reversing their order:

$$\Big[\frac1{\hat\alpha + z_{1-q}\sigma_{\hat\alpha}},\
  \frac1{\hat\alpha - z_{1-q}\sigma_{\hat\alpha}}\Big],$$

reading $1/0$ as $\infty$, with upper limit $k = \infty$ when
$\hat\alpha - z_{1-q}\sigma_{\hat\alpha} \le 0$; it is an interval of $[0, \infty]$.

The hypotheses are those of `dispersionWaldInterval`.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def shapeWaldInterval (αhat σ q z : ℝ) (_hα : 0 ≤ αhat) (_hq : 0 < q ∧ q < 1 / 2)
    (_hz : cdf (gaussianReal 0 1) z = 1 - q) (_hσ : 0 ≤ σ) : Set ENNReal :=
  Set.Icc (ENNReal.ofReal (αhat + z * σ))⁻¹ (ENNReal.ofReal (αhat - z * σ))⁻¹

/-- **Delta-method variance of the shape estimate.** For an estimate $\hat\alpha > 0$ of the
dispersion parameter with asymptotic standard error $\sigma_{\hat\alpha}$, the delta method gives
the variance

$$\sigma^2_{\hat k} \approx \frac{\sigma^2_{\hat\alpha}}{\hat\alpha^4}$$

of $\hat k = 1/\hat\alpha$; the definition is the right-hand side.

The condition $\hat\alpha > 0$, which the quotient needs, is kept as a hypothesis that the formula
does not use.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def shapeDeltaVariance (αhat σ : ℝ) (_hα : 0 < αhat) : ℝ :=
  σ ^ 2 / αhat ^ 4

/-- **Method-of-moments estimator of the shape.** For a sample of counts with sample mean
$\bar x$ (`sampleMean`) and sample variance $s^2$ (`sampleVariance`), the method-of-moments
estimator of the shape $k$ is

$$\hat k_{\mathrm{mom}} = \frac{\bar x^2}{s^2 - \bar x}.$$

The condition $s^2 \ne \bar x$, which the quotient needs, is kept as a hypothesis that the formula
does not use, and at least two observations as for `sampleVariance`.

Source: as defined on the repository page *Maximum-likelihood estimation of the negative binomial
dispersion parameter*
(`maximum-likelihood-estimation-of-the-negative-binomial-dispersion-parameter.md` in
`estimation-of-negative-binomial-dispersion` under `epidemic-inference-and-surveillance` in
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing`), which credits
[J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
for highly overdispersed data, with applications to infectious diseases* (Introduction, Eq. (1),
Methods sections 2.1.1 and 2.2, Results section 3.1, and Discussion)][lloydsmith2007maximum]
(not read; unverified). -/
noncomputable def momentEstimator (s : Finset ι) (x : ι → ℕ) (hs : 2 ≤ s.card)
    (_hne : sampleVariance s x hs ≠ sampleMean s x (card_pos.mp (by omega))) : ℝ :=
  sampleMean s x (card_pos.mp (by omega)) ^ 2 /
    (sampleVariance s x hs - sampleMean s x (card_pos.mp (by omega)))

end MathlibExt.Probability.Statistics.NegativeBinomialDispersionMLE
