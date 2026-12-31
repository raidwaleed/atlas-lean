# The profile likelihood of the contamination mixture is continuous

Take the [contamination mixture method](contamination-mixture-profile-likelihood-estimator.md) for $J$ genetic variants, with the valid and invalid factors $L_{V,j}(\theta)$ and $L_{F,j}$ of variant $j$. The profile likelihood

$$L_p(\theta)=\prod_{j=1}^J\max\{L_{V,j}(\theta),L_{F,j}\}$$

is a continuous function of $\theta\in\mathbb R$.

## Depends on

- [Profile-likelihood estimator of the contamination mixture method](contamination-mixture-profile-likelihood-estimator.md), for the factors and the profile likelihood

## Proof depends on

None.

## Expansion

Each factor is a maximum of a continuous function of $\theta$ and a constant.

A related fact is not part of the statement: the set of the variants with $L_{V,j}(\theta)>L_{F,j}$ changes only at values of $\theta$ where $L_{V,j}(\theta)=L_{F,j}$ for some $j$. Indeed the difference $L_{V,j}(\theta)-L_{F,j}$ is continuous in $\theta$, so its sign is locally constant where it is not $0$.

It remains to compare the statement with the source and with the declaration recorded as its counterpart.

## Sources

- S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson, "A robust and efficient method for Mendelian randomization with hundreds of genetic variants", Nature Communications 11, 376 (2020), <https://doi.org/10.1038/s41467-019-14156-4> (PMC6969055). Methods, "Contamination mixture method", the paragraph after Eq. (9).
