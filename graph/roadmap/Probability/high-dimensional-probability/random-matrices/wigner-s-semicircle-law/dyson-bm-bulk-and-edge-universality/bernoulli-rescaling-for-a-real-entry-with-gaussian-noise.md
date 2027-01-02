# Bernoulli rescaling for a real entry with Gaussian noise

Fix $p\ge4$, $0<\delta\le V$ and $L>0$. Let $\delta\le v\le V$, $0<g\le2$ and $0<s<\min(1/2,\delta/4)$. Put $r=1-sg/v$. Let $Z$ be centered real with variance $v$ and $\mathbb E|Z|^p\le L$. Take $B$ Bernoulli with success probability $r^3$ and $G\sim\mathcal N(0,g)$, with $Z,B,G$ mutually independent. Write

$$
Y=BZ/r,\qquad X=Y/\sqrt{1-s},\qquad W=Y+\sqrt s\,G.
$$

Then $X$ is centered with variance $(v-sg)/(1-s)$ and $W$ has the same first three moments as $Z$. Moreover

$$
\mathbb E W^4-\mathbb E Z^4=(r^{-1}-1)\mathbb E Z^4+6sgrv+s^2\mathbb E G^4.
$$

The absolute difference is at most $Ks$ and $\mathbb E|X|^p+\mathbb E|W|^p\le K$ for a constant depending only on $p,\delta,V,L$.

## Depends on

- [Expected value of a random variable](../../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Variance of a real random variable](../../../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [Independent random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Gaussian (normal) distribution on the real line](../../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Binomial theorem in a commutative semiring](../../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Change of variables formula for expected values](../../../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [The integral of a product of independent functions](../../../../foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Measurable functions of independent random variables are independent](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Independent tuples on disjoint index sets](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md)
- [Expectation of the coordinate under a real Gaussian law](../../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/expectation-of-the-real-gaussian-coordinate.md)
- [Variance of the coordinate under a real Gaussian law](../../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/variance-of-the-real-gaussian-coordinate.md)
- [Reflection of a real Gaussian law](../../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/reflection-of-a-real-gaussian-law.md)
- [Absolute moments of a centered Gaussian are integrable](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integrable-abs-rpow-gaussian-real.md)
- [Scaling of the absolute moments of a centered Gaussian](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integral-abs-rpow-gaussian-real.md)

## Expansion

Choose the success probability so that the multiplier has third moment one but second moment $r$. In the expansion of the fourth power only the terms with zero, two or four Gaussian factors survive. Use $r\ge1/2$ for the uniform bounds.

## Sources

- The statement and argument are derived here.
