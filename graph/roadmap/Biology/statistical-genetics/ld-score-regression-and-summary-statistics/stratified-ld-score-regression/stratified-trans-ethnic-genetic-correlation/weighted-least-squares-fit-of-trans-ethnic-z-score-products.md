# Weighted least-squares fit of trans-ethnic z-score products

Let $N_1,N_2\ge0$ be integers, the sample sizes of the studies of two populations, let $J$ be a finite set of SNPs, and for each $j\in J$ let $w_j\ge0$ be a weight and $z_{1j},z_{2j}\in\mathbb R$ the observed z-scores of SNP $j$ in the two studies. Let $\ell_\times(j,C)$ be real numbers, for $j\in J$ and finitely many annotations $C$. A family $(\theta_C)_C$ of real coefficients is called a weighted least-squares fit when it minimizes

$$b\mapsto\sum_{j\in J}w_j\Bigl(z_{1j}z_{2j}-\sqrt{N_1N_2}\sum_C\ell_\times(j,C)\,b_C\Bigr)^2$$

over all families $b=(b_C)_C$ of real numbers.

See [Trans-ethnic LD score regression of z-score products](trans-ethnic-ld-score-regression-of-z-score-products.md) for a model in which the mean of $Z_{1j}Z_{2j}$ has the form of the fitted term, with the trans-ethnic LD scores as $\ell_\times(j,C)$.

## Remarks

A fit need not be unique: if $\sum_C\ell_\times(j,C)\,b_C=0$ for all $j\in J$, then adding $b$ to a fit gives a fit. This is not part of the definition.

## Sources

- H. Shi, S. Gazal, M. Kanai, E. M. Koch, et al., "Population-specific causal disease effect sizes in functionally important regions impacted by selection", Nature Communications 12 (2021), Results (Equation (1)) and Methods, <https://doi.org/10.1038/s41467-021-21286-1> (PMC7889654).
