# Weak denominators and nonexistent means of f₄-type ratios

For paired real estimates $(\hat N_n,\hat D_n)$ on one probability space, $n\ge 1$, put
$\hat r_n=\hat N_n/\hat D_n$ when $\hat D_n\ne 0$ and $\hat r_n=0$ otherwise.
Let $Z,Z'$ be independent standard normal variables. These examples concern the statistical
ratio, not the structural identification of an admixture proportion.

**Fixed numerator.** For real $N\ne 0$ and $D\in\mathbb R$ take

$$
\hat N_n=N,\qquad \hat D_n=D+Z/\sqrt n.
$$

The pair converges almost surely to $(N,D)$. For every finite $n$ both the positive and
negative parts of $\hat r_n$ have infinite expectation. Thus $\mathbb E|\hat r_n|=\infty$
and its ordinary signed expectation is undefined. Neither a symmetric principal value nor
a convention assigning zero to a nonintegrable real integral gives that expectation.

For $D\ne 0$ the ratio nevertheless converges almost surely to $N/D$. For $D=0$ its
absolute value tends to infinity in probability: for each $M > 0$,

$$
\Pr(|\hat r_n|\le M)=\Pr\left(|Z|\ge\frac{|N|\sqrt n}{M}\right)\longrightarrow 0.
$$

**Targets approaching zero.** For real $\alpha$ and $c\ne 0$, let
$D_n=c/\sqrt n$ and $N_n=\alpha D_n$. With

$$
\hat N_n=\frac{\alpha c+Z'}{\sqrt n},\qquad
\hat D_n=\frac{c+Z}{\sqrt n},
$$

both estimation errors tend to zero almost surely, but the ratio has the same
nondegenerate law $(\alpha c+Z')/(c+Z)$ for every $n$. It does not converge in probability
to $\alpha$. The fixed nonzero denominator bound and delta law do not give uniform control
as the denominator approaches zero.

**Proportional estimates.** For targets $N=D=0$, take $\hat D_n=Z/\sqrt n$ and
$\hat N_n=\alpha\hat D_n$. Both estimates tend to zero almost surely, yet $\hat r_n=\alpha$
almost surely for all $n$. In all three examples changing the ratio on a zero-denominator
event does not change its law.

## Depends on

- [Pointwise consistency and the delta law for the f₄ ratio](pointwise-consistency-and-the-delta-law-for-the-f4-ratio.md), for the ratio convention and the fixed-denominator comparison
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Adding a constant to a real Gaussian random variable](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-real-add-const.md)
- [Integral affine reciprocal](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md), on intervals bounded away from zero
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

Distinguish divergence in probability from failure of integrability at each sample size.
Compare moving targets with exact proportionality at a zero target pair.

## Related topics

- [Studentization from the delete-one covariance of block vectors](studentization-from-the-delete-one-covariance-of-block-vectors.md) assumes a fixed nonzero denominator.

## Sources

The examples and the conclusions about ordinary expectations are derived here.
