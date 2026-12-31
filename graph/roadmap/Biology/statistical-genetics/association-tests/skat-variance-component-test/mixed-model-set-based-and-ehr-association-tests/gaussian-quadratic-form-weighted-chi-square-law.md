# Quadratic forms of a Gaussian vector have weighted chi-square laws

Let $V$ be a positive semidefinite real $m \times m$ matrix with positive semidefinite square root $V^{1/2}$, let $A$ be a symmetric real $m \times m$ matrix, and let $\Lambda_1, \dots, \Lambda_m$ be the eigenvalues of the symmetric matrix $(V^{1/2})^\top A V^{1/2}$. If $x \sim N(0, V)$, then $x^\top A x$ has the law of $\sum_{j=1}^m \Lambda_j \xi_j^2$ for independent standard normal $\xi_1, \dots, \xi_m$, and the $\Lambda_j$ are the eigenvalues of $VA$ with multiplicity: $\det(tI - VA) = \prod_j (t - \Lambda_j)$.

## Related topics

- [A standard Gaussian quadratic form has a weighted chi-square law](../std-gaussian-map-inner-eq-weighted-chi-s.md)
- [Chi-square law of the inverse-covariance quadratic form](../../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-quad-form-multivariate-gaussian.md), the case $A = V^{-1}$ for positive definite $V$, with the chi-square law of $m$ degrees of freedom.

## Sources

- A. Li, S. Liu, A. Bakshi et al., "mBAT-combo: A more powerful test to detect gene-trait associations from GWAS data", The American Journal of Human Genetics (2023), <https://doi.org/10.1016/j.ajhg.2022.12.006> (PMC9892780), Material and methods, "mBAT", Equation 1, stated there for $x \sim N(0, \Sigma)$ with the eigenvalues of $\Sigma A$ in descending order (not read; unverified).
