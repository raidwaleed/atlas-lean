/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.RenewalEliminationProbability
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# The Cori sliding-window estimator of the instantaneous reproduction number

In the renewal model the incidence `I_u` of day `u` is, given the earlier days, Poisson with mean
`R Λ_u`, where `Λ_u = ∑_{v ≥ 1} w_v I_{u-v}` is the total infectiousness and `w` the
serial-interval weights. With `R` constant on the window `W_t = {t - τ + 1, …, t}` and a gamma
prior of shape `a` and scale `b` (rate `c = 1/b`), the posterior of `R` given the incidence is the
gamma law of shape `a + ∑_{W_t} I_u` and scale `(1/b + ∑_{W_t} Λ_u)⁻¹`, with mean
`(a + ∑_{W_t} I_u) / (1/b + ∑_{W_t} Λ_u)` and coefficient of variation `(a + ∑_{W_t} I_u)^(-1/2)`.

The model, the window, the posterior shape and scale and the conjugacy are main's
`RenewalEliminationProbability.RenewalGammaModel` (with `k = τ`):
`RenewalGammaModel.posterior_windowLikelihood` and the posterior mean of
`RenewalGammaModel.hasProd_eliminationProbability`. The new item is the coefficient of variation.

## Main results

* `cori_posterior`: the gamma posterior, its mean and its coefficient of variation.

## Implementation notes

Days are the natural numbers and the incidence curve starts at day `1`, so the total
infectiousness `totalInfectiousness w I u = ∑_{v=1}^{u-1} I_{u-v} w_v` is the page's
`∑_{v ≥ 1} w_v I_{u-v}` with no cases before day `1`, and the window is cut at day `1`. The
serial-interval weights are only required to be nonnegative; the page's normalization
`∑_v w_v = 1` is not used. The conjugacy needs that every window day with `Λ_u = 0` has
`I_u = 0`: otherwise the window counts have likelihood `0` under every `R` (a Poisson law of mean
`0` puts no mass on a positive count), and the posterior is undefined.

## References

* A. Cori, N. M. Ferguson, C. Fraser and S. Cauchemez, *A new framework and software to estimate
  time-varying reproduction numbers during epidemics*, American Journal of Epidemiology 178
  (2013), 1505–1512, doi:10.1093/aje/kwt133 (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CoriSlidingWindow

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.RenewalEliminationProbability

/-- **The Cori sliding-window posterior of the instantaneous reproduction number.** In the
renewal model `M` (serial-interval weights `w`, gamma prior of shape `a` and rate `c`, that is
scale `b = 1/c`, window length `k = τ`), let $I$ be an incidence curve starting at day $1$ and $t$
a day such that every day $u$ of the window $W_t = \{t - \tau + 1, \ldots, t\}$ (cut at day $1$)
with total infectiousness $\Lambda_u = 0$ has $I_u = 0$. Write
$\alpha = a + \sum_{u \in W_t} I_u$ (`posteriorShape`) and
$\beta = (1/b + \sum_{u \in W_t} \Lambda_u)^{-1}$ (`posteriorScale`). Then:

1. the posterior density of $R$ given the window counts (likelihood times prior density, divided
   by the evidence) is the gamma density of shape $\alpha$ and scale $\beta$ (rate $\beta^{-1}$);
2. its mean is $\alpha \beta = (a + \sum_{W_t} I_u) / (1/b + \sum_{W_t} \Lambda_u)$;
3. its coefficient of variation, standard deviation over mean, is $\alpha^{-1/2}$.

Items 1 and 2 are main's `RenewalGammaModel.posterior_windowLikelihood` and the posterior mean of
`RenewalGammaModel.hasProd_eliminationProbability`; item 3 is derived here from the gamma variance
`variance_id_gammaMeasure`.

Source: A. Cori, N. M. Ferguson, C. Fraser and S. Cauchemez, American Journal of Epidemiology
178 (2013), 1505–1512 (not read; unverified). -/
theorem cori_posterior (M : RenewalGammaModel) (I : ℕ → ℕ) (t : ℕ)
    (hpos : ∀ u ∈ window M.k t, totalInfectiousness M.w I u = 0 → I u = 0) :
    (∀ R : ℝ, M.windowLikelihood I t R * gammaPDFReal M.a M.c R /
          ∫ r, M.windowLikelihood I t r ∂gammaMeasure M.a M.c =
        gammaPDFReal (M.posteriorShape I t) (M.posteriorScale I t)⁻¹ R) ∧
    ∫ R, R ∂gammaMeasure (M.posteriorShape I t) (M.posteriorScale I t)⁻¹ =
      M.posteriorShape I t * M.posteriorScale I t ∧
    Real.sqrt (variance id (gammaMeasure (M.posteriorShape I t) (M.posteriorScale I t)⁻¹)) /
        ∫ R, R ∂gammaMeasure (M.posteriorShape I t) (M.posteriorScale I t)⁻¹ =
      (Real.sqrt (M.posteriorShape I t))⁻¹ := by
  have hmain := M.hasProd_eliminationProbability I t
  have hmean := hmain.2.1
  refine ⟨hmain.1 hpos, hmean, ?_⟩
  have hα := M.posteriorShape_pos I t
  have hβ := M.posteriorScale_pos I t
  rw [variance_id_gammaMeasure hα (M.posteriorScale_inv_pos I t), hmean]
  have hvar : M.posteriorShape I t / (M.posteriorScale I t)⁻¹ ^ 2 =
      (Real.sqrt (M.posteriorShape I t) * M.posteriorScale I t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα.le, inv_pow, div_inv_eq_mul]
  rw [hvar, Real.sqrt_sq (by positivity)]
  rw [mul_div_mul_right _ _ hβ.ne']
  field_simp
  exact Real.sq_sqrt hα.le

end Domains.Biology.Epidemiology.CoriSlidingWindow
