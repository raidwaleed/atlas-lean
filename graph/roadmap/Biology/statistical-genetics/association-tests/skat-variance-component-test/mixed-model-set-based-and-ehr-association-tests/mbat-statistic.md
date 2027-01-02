# The mBAT statistic

Let $R$ be a real $m \times m$ matrix (the LD correlation matrix of the $m$ SNPs of a set, such as a gene region) and $z \in \mathbb{R}^m$ (their GWAS $z$-scores). The *mBAT statistic* is

$$T_{\mathrm{mBAT}}(z) = z^\top R^- z .$$

Here $R^-$ is obtained from $R$ by the continuous functional calculus of $x \mapsto x^{-1}$, with the convention $0^{-1} = 0$. For symmetric $R$ with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$, $R^- = \sum_{\lambda_i \ne 0} \lambda_i^{-1} u_i u_i^\top$; for positive semidefinite $R$ this is the pseudo-inverse $U D^{-1} U^\top$, with $D = \operatorname{diag}(\lambda_1, \dots, \lambda_p)$ the diagonal matrix of the $p$ positive eigenvalues and $U \in \mathbb{R}^{m \times p}$ the matrix of their orthonormal eigenvectors. For $R$ not symmetric, $R^- = 0$ and $T_{\mathrm{mBAT}} = 0$.

## Remarks

The source's claims beyond the statement above.

Under the null hypothesis that no SNP in the set is associated with the trait, and if moreover $z \sim N(0, R)$ with $R \ne 0$ (assumed here; source not consulted), the [null law of the mBAT statistic](mbat-null-law.md) is the chi-square law with $p$ degrees of freedom; the [fastBAT statistic](fastbat-statistic.md) is the companion test.

With standardized genotypes $X \in \mathbb{R}^{n\times m}$, true joint effects $\beta$, unit phenotypic variance, and each individual SNP explaining a negligible proportion of variance, the variance explained by the set is $V_g = \beta^\top R \beta$, and the marginal estimates satisfy $b = R\beta + e$ with $\operatorname{Var}(e) \approx R/n$. Without the noise $e$, and for invertible $R$, substituting $\beta = R^{-1} b$ gives $V_g = b^\top R^{-1} b$ and, since $z = \sqrt n\, b$, $T_{\mathrm{mBAT}} = n\, b^\top R^{-1} b = n V_g$; with noise this holds only as far as the noise is small compared with the signal (derived here, source not consulted). So mBAT tests for nonzero joint variance explained, and is not attenuated by *masking* (marginal effects cancelling because two causal effects have the same sign while their LD correlation is negative, or opposite signs while it is positive). fastBAT weights directions by $\lambda_i$, favouring the dominant LD direction; mBAT weights all identifiable directions equally, which recovers signal in low-eigenvalue directions where masked effects live (Li et al. 2023, Material and methods, "mBAT", Equation 4 and the surrounding discussion (not read; unverified)). These relations hold only approximately.

## Sources

- A. Li, S. Liu, A. Bakshi et al., "mBAT-combo: A more powerful test to detect gene-trait associations from GWAS data", The American Journal of Human Genetics (2023), <https://doi.org/10.1016/j.ajhg.2022.12.006> (PMC9892780), Material and methods, "mBAT", Equation 3 and the pseudo-inverse of the LD matrix (not read; unverified).
