# Normal distribution function at the transformed values

Let $n \ge 1$, let $W_1, \dots, W_n$ be observations in a linearly ordered set, ties allowed, with ranks $\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$, and let $c < 1$ be a real number. Let $\mathrm{INT}(W_i)$ be the [rank-based inverse normal transformation](rank-based-inverse-normal-transformation.md) with offset $c$, and let $\Phi$ be the standard normal distribution function. Then for every $i$

$$\Phi\big(\mathrm{INT}(W_i)\big) = \frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c} .$$

See [Range of the fractional ranks](range-of-the-fractional-ranks.md) for the fact that the right side lies strictly between $0$ and $1$.

## Remarks

For $c \in [0, 1/2]$ the fractional ranks lie strictly in $(0, 1)$, so all transformed values are finite. This is not part of the formal statement.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3, Equation (3) (the transformation).
