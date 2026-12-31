# Null law of the fastBAT statistic

Let $R$ be a positive semidefinite real $m \times m$ matrix with eigenvalues $\lambda_1, \dots, \lambda_m$. If $z \sim N(0, R)$ (the $z$-scores of the SNPs of a set under the null hypothesis that no SNP in the set is associated with the trait, $R$ being their LD correlation matrix), then the [fastBAT statistic](fastbat-statistic.md) $T_{\mathrm{fastBAT}}(z) = z^\top z$ has the law of $\sum_{i=1}^m \lambda_i \xi_i^2$ for independent standard normal $\xi_1, \dots, \xi_m$, that is, of $\sum_i \lambda_i \chi^2_{1,i}$ with independent $\chi^2_1$ variables.

## Related topics

- [Quadratic forms of a Gaussian vector have weighted chi-square laws](gaussian-quadratic-form-weighted-chi-square-law.md)

## Sources

- A. Li, S. Liu, A. Bakshi et al., "mBAT-combo: A more powerful test to detect gene-trait associations from GWAS data", The American Journal of Human Genetics (2023), <https://doi.org/10.1016/j.ajhg.2022.12.006> (PMC9892780), Material and methods, "The sum-$\chi^2$ strategy", Equation 5 (not read; unverified).
