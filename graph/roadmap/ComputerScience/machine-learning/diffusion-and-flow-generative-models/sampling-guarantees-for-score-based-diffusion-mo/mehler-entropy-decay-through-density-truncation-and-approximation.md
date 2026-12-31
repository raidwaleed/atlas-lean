# Mehler entropy decay through density truncation and approximation

Let $\gamma$ be the standard Gaussian probability measure on $\mathbb R^d$,
where $d\ge 1$ is an integer. Write $H(h)=\int h\log h\,d\gamma$ for the
relative entropy of a probability density $h$ with respect to $\gamma$,
using natural logarithms and $0\log 0=0$.

Suppose $q=f\gamma$ is a probability measure with a smooth nonnegative density
$f$. Assume that $\int\|x\|^2\,dq(x)$, $H(f)$ and
$\int\|\nabla f\|^2/f\,d\gamma$ are finite, with the last integrand taken as
zero where $f=0$. No positive lower bound or finite upper bound on $f$ is
required.

Choose any smooth $\chi:\mathbb R^d\to[0,1]$ equal to one on the closed unit
ball and zero for $\|x\|\ge 2$. For integers $n\ge 1$ put

$$
g_n(x)=\chi(x/n)f(x)+1/n,\qquad f_n=\frac{g_n}{\int g_n\,d\gamma}.
$$

Each $f_n$ is a smooth probability density bounded above and away from zero,
with all derivatives bounded. These bounds may depend on $n$. Then

$$
\|f_n-f\|_{L^1(\gamma)}\longrightarrow 0,\qquad H(f_n)\longrightarrow H(f).
$$

For every $t\ge 0$ let $q_t$ be the forward Ornstein–Uhlenbeck marginal,
the law of $e^{-t}X+\sqrt{1-e^{-2t}}\,Z$ for independent $X\sim q$ and
$Z\sim\gamma$. Write $P_t h(x)=\mathbb E[h(e^{-t}x+\sqrt{1-e^{-2t}}\,Z)]$.
Then $P_t f_n\to P_t f$ in $L^1(\gamma)$, where $P_t f$ is the
[density of the forward marginal](ou-marginal-density.md) relative to $\gamma$.
The decay estimate is

$$
\mathrm{KL}(q_t\,\|\,\gamma)\le e^{-2t}\mathrm{KL}(q\,\|\,\gamma),
$$

with equality at $t=0$.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Gaussian smoothing](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/heat.md)
- [Bounded smooth functions](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/bdd-smooth.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb R^d$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Smooth functions](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for real-valued integrands.

## Proof depends on

- [Entropy dissipation and contraction for bounded positive Mehler data](entropy-dissipation-and-contraction-for-bounded-positive-mehler-data.md)
- [A cutoff that rises from zero to one](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Forward process at time zero](ou-marginal-zero.md)
- [Stationarity of the standard Gaussian](ou-marginal-std-gaussian.md)
- [Density of the forward Ornstein–Uhlenbeck marginal relative to the standard Gaussian](ou-marginal-density.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Lower semicontinuity of relative entropy under weak convergence](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/lower-semicontinuity-under-weak-convergence/lower-semicontinuity-on-a-metric-space.md)

## Expansion

Control the normalized cutoff densities and their entropies before passing to
the forward laws at each fixed time. No convergence of Fisher information is
assumed.

## Sources

- D. Chafaï, [*From Boltzmann to random matrices and beyond*](https://afst.centre-mersenne.org/item/10.5802/afst.1459.pdf), Ann. Fac. Sci. Toulouse Math. (6) 24 (2015), §1.7, Table 1 on p. 652 and the monotonicity inequality on p. 653 with $s=0$ and $\beta=1$ (not read; unverified), for the bound by initial relative entropy. The formal calculation on pp. 653–654, with the caveat on p. 651 (not read; unverified), does not specify sufficient hypotheses for differentiating the entropy. The approximation and decay estimate are derived here.
