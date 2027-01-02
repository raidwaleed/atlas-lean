# Rank-based inverse normal transformation

Let $n \ge 1$, let $W_1, \dots, W_n$ be observations in a linearly ordered set, for example real numbers, and let

$$\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$$

be the rank of $W_i$. Without ties the ranks are $1, \dots, n$ in increasing order of the observations, and tied observations share the smallest rank of their group. Let $\Phi$ be the standard normal distribution function, and let $\Phi^{-1}(u) = \inf\{x \in \mathbb{R} : u \le \Phi(x)\}$ for $u \in (0, 1)$ and $\Phi^{-1}(u) = 0$ for $u \notin (0, 1)$ be its [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md). For a real number $c$, the offset, the rank-based inverse normal transformation of $W_i$ is

$$\mathrm{INT}(W_i) = \Phi^{-1}\!\left(\frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}\right),$$

where the quotient is read as $0$ if $n + 1 = 2c$.

See [Range of the fractional ranks](range-of-the-fractional-ranks.md) and [Normal distribution function at the transformed values](normal-distribution-function-at-the-transformed-values.md) for the arguments of $\Phi^{-1}$, [Transformed values of opposite ranks](transformed-values-of-opposite-ranks.md) and [Sum of the transformed values of a sample without ties](sum-of-the-transformed-values.md) for the symmetry of the transformed sample, and [Asymptotic normality of the rank-based inverse normal transformation of a fixed observation in an i.i.d. sample from a continuous distribution](asymptotic-normality-of-the-transformation.md) for large samples.

## Remarks

The intended case is a sample of a continuous phenotype without ties, with an offset $c \in [0, 1/2]$, conventionally the Blom offset $c = 3/8$.

Without ties and for offsets in $[0, 1/2]$, different offsets give $Z$-scores that are nearly linear transformations of one another, so for the score test with an intercept and no other covariate the choice of $c$ usually has little effect.

These remarks are not part of the definition.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3, Equation (3).
