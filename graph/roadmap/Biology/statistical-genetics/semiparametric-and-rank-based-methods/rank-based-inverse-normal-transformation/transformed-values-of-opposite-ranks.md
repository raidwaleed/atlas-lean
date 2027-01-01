# Transformed values of opposite ranks

Let $n \ge 1$, let $W_1, \dots, W_n$ be observations in a linearly ordered set, ties allowed, with ranks $\operatorname{rank}(W_i) = 1 + \#\{k : W_k < W_i\}$, and let $c$ be a real number. Let $\mathrm{INT}(W_i)$ be the [rank-based inverse normal transformation](rank-based-inverse-normal-transformation.md) with offset $c$. If $\operatorname{rank}(W_i) + \operatorname{rank}(W_j) = n + 1$, then

$$\mathrm{INT}(W_j) = -\,\mathrm{INT}(W_i) .$$

See [Sum of the transformed values of a sample without ties](sum-of-the-transformed-values.md) for the consequence for the whole sample.

## Proof sketch

(outline; not compared with the source's proof)

Symmetry holds since $\frac{(n+1-r) - c}{n+1-2c} = 1 - \frac{r - c}{n+1-2c}$ for $n + 1 \ne 2c$ and $\Phi^{-1}(1-u) = -\Phi^{-1}(u)$.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3, Equation (3) (the transformation).
