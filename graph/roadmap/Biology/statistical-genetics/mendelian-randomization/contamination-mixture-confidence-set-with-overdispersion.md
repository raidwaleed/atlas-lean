# Confidence set of the contamination mixture method with overdispersion

Take the [contamination mixture method](contamination-mixture-profile-likelihood-estimator.md) for $J$ genetic variants, with the valid and invalid factors $L_{V,j}(\theta)$ and $L_{F,j}$ of variant $j$, standard errors $s_j=\mathrm{se}(\hat\theta_j)$ and estimate $\hat\theta_p$. Let $S$ be the set of the variants with $L_{V,j}(\hat\theta_p)>L_{F,j}$, the selected valid variants, and suppose that it has $k\ge2$ elements. Let

$$b=\frac{\sum_{j\in S}\hat\theta_j/s_j^2}{\sum_{j\in S}1/s_j^2},\qquad \hat\phi=\Big(\frac1{k-1}\sum_{j\in S}\frac{(\hat\theta_j-b)^2}{s_j^2}\Big)^{1/2}.$$

So $b$ is the [inverse-variance-weighted estimate](ivw.md) for the regression of the ratio estimates in $S$ on the constant $1$, and $\hat\phi$ is the residual standard error of this regression. To allow overdispersion among the selected valid variants, the cutoff $\chi^2_{1,0.95}$ of the [confidence set](contamination-mixture-confidence-set.md) is replaced by $\max(1,\hat\phi^2)\,\chi^2_{1,0.95}$:

$$\big\{\theta\in\mathbb R : 2[\log L_p(\hat\theta_p)-\log L_p(\theta)]\le\max(1,\hat\phi^2)\,\chi^2_{1,0.95}\big\}.$$

For $k<2$ the regression has no positive number of residual degrees of freedom, and the set is not defined.

## Depends on

- [Profile-likelihood estimator of the contamination mixture method](contamination-mixture-profile-likelihood-estimator.md), for the profile likelihood and the estimate
- [Confidence set of the contamination mixture method](contamination-mixture-confidence-set.md)
- [Inverse-variance-weighted estimator](ivw.md)

## Proof depends on

None.

## Expansion

It remains to compare the regression and the residual standard error with the source, in particular its scale and the number of selected variants that it needs, and to compare the definition with the declaration recorded as its counterpart.

## Sources

- S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson, "A robust and efficient method for Mendelian randomization with hundreds of genetic variants", Nature Communications 11, 376 (2020), <https://doi.org/10.1038/s41467-019-14156-4> (PMC6969055). Methods, "Contamination mixture method", Eq. (4) and the overdispersion adjustment after Eq. (9).
