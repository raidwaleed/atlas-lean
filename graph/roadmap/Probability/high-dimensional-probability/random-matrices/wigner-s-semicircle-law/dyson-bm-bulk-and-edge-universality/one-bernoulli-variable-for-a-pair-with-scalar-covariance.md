# One Bernoulli variable for a pair with scalar covariance

Fix $p\ge4$, $0<\delta\le V$ and $L>0$. Let $\delta\le v\le V$, $0<g\le2$ and $0<s<\min(1/2,\delta/4)$. Put $r=1-sg/v$. Let $Z=(Z_1,Z_2)$ be centered with covariance $vI_2$ and $\mathbb E\|Z\|^p\le L$ for the Euclidean norm. Take independent $G_1,G_2$ of law $\mathcal N(0,g)$ and a Bernoulli variable $B$ of success probability $r^3$, with $Z,B,G_1,G_2$ mutually independent. Set

$$
Y=BZ/r,\qquad X=Y/\sqrt{1-s},\qquad W=Y+\sqrt s\,(G_1,G_2).
$$

Then $X$ is centered with covariance $((v-sg)/(1-s))I_2$. For every coordinate monomial of total degree one through three, its expectations on $W$ and $Z$ agree. In degree four their absolute difference is at most $Ks$, and $\mathbb E\|X\|^p+\mathbb E\|W\|^p\le K$, with $K$ depending only on $p,\delta,V,L$.

If the law of $Z$ is invariant under every planar rotation, one may instead take $Y=\sqrt r\,Z$. This choice preserves rotation invariance for both $X$ and $W$, and preserves independence of the two coordinates if present.

## Depends on

- [Expected value of a random variable](../../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Covariance as an integral of centred real variables](../../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)
- [Independent random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Gaussian (normal) distribution on the real line](../../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Transporting a measure along a function](../../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)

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
- [Joint law of a finite independent family of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Multivariate normal distribution](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [The standard Gaussian has a density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-eq-with-density.md)
- [Lebesgue measure under an invertible affine map](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md)
- [Pushforward of a measure with density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-with-density-measurable-equiv.md)

## Expansion

Use the same $B$ in both coordinates. Its contribution to a pure signal term of total degree $k$ is $r^{3-k}$, even for mixed monomials. A term with two Gaussian factors at degree three still has a centered signal factor. In the rotation-invariant case odd moments through degree three already vanish, so no random multiplier is needed. Check rotation invariance of the Gaussian pair using its radial density.

## Sources

- The statement and argument are derived here.
