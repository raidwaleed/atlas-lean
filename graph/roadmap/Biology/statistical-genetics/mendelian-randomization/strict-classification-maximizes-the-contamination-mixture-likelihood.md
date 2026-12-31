# The strict classification maximizes the contamination mixture likelihood

Take the [contamination mixture method](contamination-mixture-profile-likelihood-estimator.md) for $J$ genetic variants, with the valid and invalid factors $L_{V,j}(\theta)$ and $L_{F,j}$ of variant $j$, the likelihood $L(\theta,\zeta)$ of a configuration $\zeta\in\{0,1\}^J$ and the profile likelihood $L_p(\theta)=\prod_j\max\{L_{V,j}(\theta),L_{F,j}\}$. For $\theta\in\mathbb R$ let $\hat\zeta^\theta_j=1$ if $L_{V,j}(\theta)>L_{F,j}$, and $\hat\zeta^\theta_j=0$ otherwise, so also if the two factors are equal. Then $\hat\zeta^\theta$ maximizes $L(\theta,\cdot)$, and

$$\max_{\zeta\in\{0,1\}^J}L(\theta,\zeta)=L(\theta,\hat\zeta^\theta)=L_p(\theta).$$

## Depends on

- [Profile-likelihood estimator of the contamination mixture method](contamination-mixture-profile-likelihood-estimator.md), for the likelihood, its factors and the profile likelihood

## Proof depends on

None.

## Expansion

The likelihood factorizes over the variants, so the maximization decouples into $J$ choices between two positive factors. It remains to compare the statement with the source, in particular the choice in a tie, and with the declarations recorded as its counterpart.

## Sources

- S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson, "A robust and efficient method for Mendelian randomization with hundreds of genetic variants", Nature Communications 11, 376 (2020), <https://doi.org/10.1038/s41467-019-14156-4> (PMC6969055). Methods, "Contamination mixture method", the maximization after Eq. (8).
