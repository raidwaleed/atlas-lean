/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Psychometric function with guess and lapse rates

For a sigmoid `F` (continuous and strictly increasing where it maps onto `(0, 1)`, for example a
cumulative Gaussian, logistic, Weibull or Gumbel distribution function, with its location and
slope parameters built in), a guess rate `γ ≥ 0` and a lapse rate `λ ≥ 0` with `γ + λ < 1`, the
psychometric function `ψ(x) = γ + (1 - γ - λ) F(x)` is the probability of a correct
(forced-choice) or positive (yes/no) response at stimulus intensity `x`. It rises from the lower
asymptote `γ` to the upper asymptote `1 - λ` when `F` has limits `0` and `1`.

* `psychometric`: `ψ`.
* `threshold`: the threshold `F⁻¹(p)` at performance level `p ∈ (0, 1)`, defined through `F`, not
  `ψ` (the default level is `p = 1/2`).
* `slope`: the slope `F'(F⁻¹(p))` of `F` at the threshold.
* `logLikelihood`: the binomial log-likelihood of the method of constant stimuli.

The threshold is written `sInf {x | p ≤ F x}`, the generalized inverse; where `F` is continuous
and strictly increasing onto `(0, 1)` it is the inverse `F⁻¹(p)`.

## References

* F. A. Wichmann and N. J. Hill, *The psychometric function: I. Fitting, sampling, and goodness of
  fit*, Perception & Psychophysics 63 (2001), 1293–1313 (not read; unverified).
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Neuroscience.PsychometricGuessLapse

/-- **Psychometric function with guess and lapse rates.** For a sigmoid
$F : \mathbb R \to [0, 1]$ (continuous and strictly increasing on the part of its domain mapping
onto $(0, 1)$, its location $\alpha$ and slope $\beta$ built in), a guess rate $\gamma \ge 0$ and a
lapse rate $\lambda \ge 0$ with $\gamma + \lambda < 1$,
$$\psi(x) = \gamma + (1 - \gamma - \lambda)\, F(x),$$
the probability of a correct (forced-choice) or positive (yes/no) response at stimulus intensity
$x$. If $F$ has limits $0$ and $1$, $\psi$ rises from $\gamma$ to $1 - \lambda$. -/
def psychometric (F : ℝ → ℝ) (γ lapse : ℝ) (x : ℝ) : ℝ :=
  γ + (1 - γ - lapse) * F x

/-- **Threshold at a performance level.** For a sigmoid $F$ and a level $p \in (0, 1)$, the
threshold $F^{-1}(p)$, written as the generalized inverse $\inf \{x : p \le F(x)\}$, which is the
inverse of $F$ where $F$ is continuous and strictly increasing onto $(0, 1)$. It is defined
through $F$, not through the psychometric function, so it describes the underlying sigmoid apart
from guessing and lapsing; when no level is named, $p = 1/2$. -/
def threshold (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf {x | p ≤ F x}

/-- **Slope at a performance level.** For a sigmoid $F$ (differentiable at the threshold) and a
level $p \in (0, 1)$, the derivative $F'(F^{-1}(p))$ of $F$ at the `threshold`. -/
def slope (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv F (threshold F p)

/-- **Log-likelihood of the method of constant stimuli.** For $K$ intensities $x_i$ with $n_i > 0$
trials and observed proportions $y_i$, responses modeled as independent Bernoulli trials with
success probability $\psi(x_i)$, the log-likelihood up to a term not depending on the parameters,
$$\ell = \sum_{i=1}^{K} \bigl[ n_i y_i \log \psi(x_i) + n_i (1 - y_i) \log(1 - \psi(x_i)) \bigr],$$
for the psychometric function $\psi$ of `F`, `γ` and the lapse rate `lapse`. With Lean's
$\log 0 = 0$ a zero count
contributes $0$ (the convention $0 \log 0 = 0$); the page's value $-\infty$ for a positive count
with zero model probability is not represented, and such data are outside the intended domain. -/
def logLikelihood {K : ℕ} (F : ℝ → ℝ) (γ lapse : ℝ) (x n y : Fin K → ℝ) : ℝ :=
  ∑ i, (n i * y i * Real.log (psychometric F γ lapse (x i)) +
    n i * (1 - y i) * Real.log (1 - psychometric F γ lapse (x i)))

end Domains.Biology.Neuroscience.PsychometricGuessLapse
