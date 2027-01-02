# Range of the fractional ranks

Let $n$ and $r$ be integers with $1 \le r \le n$, and let $c < 1$ be a real number. Then

$$0 < \frac{r - c}{n + 1 - 2c} < 1 .$$

In particular this holds for every offset $c \in [0, 1/2]$.

See [Rank-based inverse normal transformation](rank-based-inverse-normal-transformation.md) for the transformation that takes the standard normal quantile of these numbers.

## Proof sketch

(outline; not compared with the source's proof)

For $r = 1$ the fractional rank is $(1-c)/(n+1-2c) > 0$, and for $r = n$ it is $(n-c)/(n+1-2c) < 1$ because $c < 1$.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3, Equation (3) (the transformation).
