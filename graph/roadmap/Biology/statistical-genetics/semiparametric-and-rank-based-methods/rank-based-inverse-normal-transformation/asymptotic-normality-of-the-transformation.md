# Asymptotic normality of the rank-based inverse normal transformation of a fixed observation in an i.i.d. sample from a continuous distribution

Let $W_1, W_2, \dots$ be independent real random variables with a common law whose distribution function $F$ is continuous. Let $c$ be a real number, and fix an index $i \ge 1$. For $n \ge i$ let $\mathrm{INT}_n(W_i)$ be the [rank-based inverse normal transformation](rank-based-inverse-normal-transformation.md) of $W_i$ in the sample $W_1, \dots, W_n$ with offset $c$. For $n \ge 1$ let $F_n(x) = \#\{k \le n : W_k \le x\}/n$ be the empirical distribution function of $W_1, \dots, W_n$. Then:

1. $F(W_i)$ is uniformly distributed on $(0, 1)$;
2. almost surely, $F_n \to F$ uniformly on $\mathbb{R}$ as $n \to \infty$;
3. $\mathrm{INT}_n(W_i)$ converges in distribution to a standard normal variable as $n \to \infty$.

See [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md) and [Glivenko–Cantelli theorem](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md) for the general results behind items 1 and 2.

## Proof sketch

(outline; not compared with the source's proof)

Asymptotic normality combines the probability integral transform, the Glivenko–Cantelli theorem and continuity of $\Phi^{-1}$ on $(0,1)$.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3, Equation (3) (the transformation).
