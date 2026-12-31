# Profile-likelihood estimator of the contamination mixture method

Let $J$ genetic variants have [ratio estimates](ratio-estimate.md) $\hat\theta_j$ with standard errors $\mathrm{se}(\hat\theta_j)>0$, treated as fixed and known (variants strongly associated with the risk factor, so $\hat\theta_j$ is approximately normal). Model each estimate as a two-component mixture:

$$\hat\theta_j \sim N\big(\theta, \mathrm{se}(\hat\theta_j)^2\big) \ \text{if variant } j \text{ is a valid instrument}, \qquad \hat\theta_j \sim N\big(0, \psi^2 + \mathrm{se}(\hat\theta_j)^2\big) \ \text{otherwise},$$

where invalid variants estimate other values $\theta_{F,j} \sim N(0,\psi^2)$ and $\psi > 0$ is a fixed dispersion parameter. With a configuration $\zeta \in \{0,1\}^J$ ($\zeta_j = 1$ iff $j$ is valid), the likelihood is

$$L(\theta,\zeta) = \prod_{j=1}^J\Big[\zeta_j\,\frac{1}{\sqrt{2\pi\,\mathrm{se}(\hat\theta_j)^2}}\exp\Big(-\frac{(\theta-\hat\theta_j)^2}{2\,\mathrm{se}(\hat\theta_j)^2}\Big) + (1-\zeta_j)\,\frac{1}{\sqrt{2\pi(\psi^2 + \mathrm{se}(\hat\theta_j)^2)}}\exp\Big(-\frac{\hat\theta_j^2}{2(\psi^2 + \mathrm{se}(\hat\theta_j)^2)}\Big)\Big].$$

**Profile likelihood and estimate.** Let $L_{V,j}(\theta)$ and $L_{F,j}$ be the valid and the invalid factor of variant $j$, that is, the two summands of the $j$-th factor without $\zeta_j$ and $1-\zeta_j$. The profile likelihood is

$$L_p(\theta) = \prod_{j=1}^J \max\{L_{V,j}(\theta), L_{F,j}\}.$$

For every $\theta$ it is the maximum of $L(\theta,\zeta)$ over the configurations $\zeta$, [attained at $\hat\zeta^\theta_j = \mathbf 1\{L_{V,j}(\theta) > L_{F,j}\}$](strict-classification-maximizes-the-contamination-mixture-likelihood.md), so it is computed in $O(J)$ per value of $\theta$ instead of $O(2^J)$.

The estimate $\hat\theta_p$ is a value of $\theta\in\mathbb R$ at which $L_p$ attains its maximum over $\mathbb R$.

## Depends on

- [Ratio estimate of a single SNP](ratio-estimate.md)

## Related results

- [The strict classification maximizes the contamination mixture likelihood](strict-classification-maximizes-the-contamination-mixture-likelihood.md)
- [The profile likelihood of the contamination mixture is continuous](contamination-mixture-profile-likelihood-is-continuous.md)
- [Confidence set of the contamination mixture method](contamination-mixture-confidence-set.md)
- [Confidence set of the contamination mixture method with overdispersion](contamination-mixture-confidence-set-with-overdispersion.md)

## Expansion

The likelihood factorizes over variants given $(\theta,\zeta)$, so the inner maximization over $\zeta$ decouples into $J$ independent binary choices; the profile log-likelihood is a sum of pointwise maxima of a concave quadratic in $\theta$ and a constant, hence piecewise quadratic and possibly multimodal. A variant is classed valid exactly when $|\theta - \hat\theta_j|$ is small relative to its standard error, which bounds the influence of outlying (pleiotropic) variants. The authors recommend a sensitivity analysis in $\psi$, starting from $1.5$ times the standard deviation of the ratio estimates.

## Sources

- S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson, "A robust and efficient method for Mendelian randomization with hundreds of genetic variants", Nature Communications 11, 376 (2020), <https://doi.org/10.1038/s41467-019-14156-4> (PMC6969055). Methods, "Contamination mixture method", Eqs. (5)–(8) and the paragraph before Eq. (9).
