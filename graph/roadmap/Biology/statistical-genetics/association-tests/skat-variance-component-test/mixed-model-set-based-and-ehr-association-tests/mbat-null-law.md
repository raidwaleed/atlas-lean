# Null law of the mBAT statistic

Let $R \ne 0$ be a positive semidefinite real $m \times m$ matrix with eigenvalues $\lambda_1, \dots, \lambda_m$ and an orthonormal basis $u_1, \dots, u_m$ of corresponding eigenvectors, and let $p$ be the number of positive eigenvalues of $R$. Then the [mBAT statistic](mbat-statistic.md) satisfies

$$T_{\mathrm{mBAT}}(z) = \sum_{i : \lambda_i > 0} \lambda_i^{-1} (u_i^\top z)^2 \qquad (z \in \mathbb{R}^m),$$

and if $z \sim N(0, R)$ (the $z$-scores of the SNPs of a set under the null hypothesis that no SNP in the set is associated with the trait), then $T_{\mathrm{mBAT}}(z)$ has the [chi-square law](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md) with $p$ degrees of freedom. The hypothesis $R \ne 0$ makes $p \ge 1$.

## Proof sketch

Under the null, $u_i^\top z\sim N(0,\lambda_i)$ independently across $i$, so the $\lambda_i^{-1}(u_i^\top z)^2$ with $\lambda_i>0$ are independent and each has the chi-square law with one degree of freedom (Li et al. 2023, Equations 1–4 and the pseudo-inverse construction).

## Related topics

- [Quadratic forms of a Gaussian vector have weighted chi-square laws](gaussian-quadratic-form-weighted-chi-square-law.md)

## Sources

- A. Li, S. Liu, A. Bakshi et al., "mBAT-combo: A more powerful test to detect gene-trait associations from GWAS data", The American Journal of Human Genetics (2023), <https://doi.org/10.1016/j.ajhg.2022.12.006> (PMC9892780), Material and methods, "mBAT", Equation 3 and the pseudo-inverse of the LD matrix with the chi-square law of $p$ degrees of freedom (not read; unverified).
