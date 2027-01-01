# Trans-ethnic genetic covariance and heritability of a SNP category

Let $a_{C'}(k)$ be real numbers, the values of finitely many annotations $C'$ at the SNPs $k$, and let $S$ be a finite set of SNPs, for instance the set of the SNPs $k$ with $a_C(k)=1$ for a binary annotation $C$. For a family $b=(b_{C'})_{C'}$ of real coefficients, the total of $S$ is

$$\sum_{k\in S}\sum_{C'}a_{C'}(k)\,b_{C'},$$

where the inner sum runs over all annotations. It is called

- the trans-ethnic genetic covariance $\rho_g(S)$ of $S$ when $b=\theta$ are the coefficients of the covariance of the causal effects in two populations;
- the heritability $h^2_{gp}(S)$, on the scale of the per-allele effects, of $S$ in population $p$ when $b$ are the coefficients of the variance of the causal effects in population $p$.

When $S$ is the set of the SNPs of a binary annotation $C$, one also writes $\rho_g(C)$ and $h^2_{gp}(C)$.

See [Trans-ethnic LD score regression of z-score products](trans-ethnic-ld-score-regression-of-z-score-products.md) for a model with the coefficients $\theta$, and [Weighted least-squares fit of trans-ethnic z-score products](weighted-least-squares-fit-of-trans-ethnic-z-score-products.md) for estimated ones.

## Remarks

In a model with $\operatorname{Cov}(\beta_{1k},\beta_{2k})=\sum_{C'}a_{C'}(k)\,\theta_{C'}$ for every SNP $k$, where $\beta_{pk}$ is the per-allele effect of SNP $k$ in population $p$, one has $\rho_g(S)=\sum_{k\in S}\operatorname{Cov}(\beta_{1k},\beta_{2k})$. This is not part of the definition.

## Sources

- H. Shi, S. Gazal, M. Kanai, E. M. Koch, et al., "Population-specific causal disease effect sizes in functionally important regions impacted by selection", Nature Communications 12 (2021), Results (Equation (1)) and Methods, <https://doi.org/10.1038/s41467-021-21286-1> (PMC7889654).
