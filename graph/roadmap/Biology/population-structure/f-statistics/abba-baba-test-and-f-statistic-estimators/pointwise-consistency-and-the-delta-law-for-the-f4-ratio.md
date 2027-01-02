# Pointwise consistency and the delta law for the f₄ ratio

For populations $A,O,X,B,C$, fix the two real targets

$$
N=f_4(A,O;X,C),\qquad D=f_4(A,O;B,C)\ne 0,\qquad r=N/D.
$$

Interpreting $r$ as an admixture proportion requires the separate structural hypotheses of
[f₄-ratio identification](../patterson-s-f-statistics/f4-ratio.md).

Let $(\hat N_n,\hat D_n)$, $n\ge 1$, be measurable real pairs on one probability space.
Use $\hat r_n=q(\hat N_n,\hat D_n)$, where $q(x,y)=x/y$ for $y\ne 0$ and $q(x,0)=0$.
The map $q$ is Borel measurable and is continuous exactly where $y\ne 0$.
On the event $|\hat D_n-D| < |D|/2$, the estimated denominator is nonzero and

$$
|\hat r_n-r|\le \frac{2}{D^2}
\left(|D|\,|\hat N_n-N|+|N|\,|\hat D_n-D|\right).
$$

If the two estimators converge in probability to their targets, the event has probability
tending to one and $\hat r_n\to r$ in probability. If both converge almost surely, the event
holds eventually almost surely and $\hat r_n\to r$ almost surely.

Suppose the scaled errors converge **jointly** in distribution:

$$
\sqrt n\begin{pmatrix}\hat N_n-N\\ \hat D_n-D\end{pmatrix}
\Rightarrow\mathcal N_2(0,\Sigma).
$$

Then, with the row vector $v=(1/D,-N/D^2)$,

$$
\sqrt n(\hat r_n-r)\Rightarrow\mathcal N(0,\sigma^2),\qquad
\sigma^2=v\Sigma v^{\mathsf T}.
$$

The covariance $\Sigma$ may be singular. If $\sigma^2=0$, the limit is the point mass at
zero, with no second-order or studentized limit asserted. Marginal asymptotic normality
alone neither implies a joint Gaussian limit nor determines the ratio variance in general.
No existence or convergence of ratio means is assumed or asserted.

## Depends on

- [f4 statistic](../patterson-s-f-statistics/f4.md)
- [f4-ratio estimation of the admixture proportion](../patterson-s-f-statistics/f4-ratio.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md), for probability measures
- [Convergence in distribution](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Delta method](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)
- [Law of a scalar projection of a multivariate Gaussian](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/has-law-inner-multivariate-gaussian.md)

## Expansion

Separate the bound on the event where the denominator stays away from zero from the
linear projection of the joint limit. Distinguish singular covariance from zero variance
in that projection.

## Sources

The probability bounds and limit statements are derived here. For the ratio convention:

- N. Patterson et al., *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093, <https://pmc.ncbi.nlm.nih.gov/articles/PMC3522152/>, f4-ratio estimation, equations (4)–(5) (not read; unverified).
