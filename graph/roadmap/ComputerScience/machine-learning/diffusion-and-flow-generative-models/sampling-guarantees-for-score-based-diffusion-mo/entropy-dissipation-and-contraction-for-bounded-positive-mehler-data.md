# Entropy dissipation and contraction for bounded positive Mehler data

Let $\gamma$ be the standard Gaussian probability measure on $\mathbb R^d$,
where $d\ge 1$ is an integer. For $t\ge 0$ define the Mehler operator by

$$
P_t h(x)=\int h\bigl(e^{-t}x+\sqrt{1-e^{-2t}}\,z\bigr)\,d\gamma(z).
$$

For a smooth positive probability density $h$ relative to $\gamma$, write

$$
H(h)=\mathrm{KL}(h\gamma\,\|\,\gamma)=\int h\log h\,d\gamma,
\qquad I(h)=\int\frac{\|\nabla h\|^2}{h}\,d\gamma.
$$

Here the logarithm is natural and the gradient is spatial. Suppose $f$ is such
a density, all its derivatives are bounded and $0\lt m\le f\le M\lt\infty$
for some constants $m,M$. Then $P_t f$ is a smooth probability density with
the same upper and lower bounds and bounded derivatives. For $t>0$,

$$
\frac{d}{dt}H(P_t f)=-I(P_t f).
$$

At $t=0$ we have $P_0 f=f$. For all $s,t\ge 0$,

$$
I(P_{s+t}f)\le e^{-2t}I(P_s f),\qquad
H(P_t f)=\int_t^\infty I(P_r f)\,dr\le e^{-2t}H(f).
$$

## Depends on

- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Bounded smooth functions](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/bdd-smooth.md)
- [Gaussian smoothing](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/heat.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for real-valued integrands.

## Proof depends on

- [Stationarity of the standard Gaussian](ou-marginal-std-gaussian.md)
- [Gaussian average of a smoothed function along a scaled Gaussian](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/integral-heat-affine.md)
- [Derivative of Gaussian smoothing along the Mehler curve](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/has-deriv-at-heat-mehler.md)
- [Stein's lemma, coordinate form](../../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sub-mul-pi-gaussian-real.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Hölder's inequality](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md) with both exponents equal to two.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Separate the entropy identity on positive time intervals from the limits at
zero and infinity and the estimate for the shifted Fisher information.

## Sources

- M. Ledoux, I. Nourdin and G. Peccati, *Stein's method, logarithmic Sobolev and transport inequalities*, [arXiv:1403.5855v2](https://arxiv.org/pdf/1403.5855v2), §1, (1.1) on p. 2 and the bound before (1.5) on p. 4 (not read; unverified), for the Gaussian logarithmic Sobolev and entropy bounds. See also §2.3, p. 14, (2.23) via (2.13) and (1.1) (not read; unverified), for the de Bruijn argument. The reduction to finite Fisher information on p. 10 concerns (2.6) (not read; unverified). Published in *Geometric and Functional Analysis* 25 (2015), 256–306 (not read; unverified). The entropy identity and contraction for bounded positive data are derived here.
