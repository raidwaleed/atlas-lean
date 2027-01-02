# Profile-likelihood estimator of the contamination mixture method

Let $J$ genetic variants have [ratio estimates](ratio-estimate.md) $\hat\theta_j\in\mathbb R$ with standard errors $\mathrm{se}(\hat\theta_j)>0$, and let $\psi>0$ be a fixed dispersion parameter. For $\theta\in\mathbb R$ the valid factor $L_{V,j}(\theta)$ and the invalid factor $L_{F,j}$ of variant $j$ are

$$
L_{V,j}(\theta)=\frac{1}{\sqrt{2\pi\,\mathrm{se}(\hat\theta_j)^2}}\exp\Big(-\frac{(\theta-\hat\theta_j)^2}{2\,\mathrm{se}(\hat\theta_j)^2}\Big),\qquad L_{F,j}=\frac{1}{\sqrt{2\pi(\psi^2 + \mathrm{se}(\hat\theta_j)^2)}}\exp\Big(-\frac{\hat\theta_j^2}{2(\psi^2 + \mathrm{se}(\hat\theta_j)^2)}\Big).
$$

The **profile likelihood** is

$$
L_p(\theta) = \prod_{j=1}^J \max\{L_{V,j}(\theta), L_{F,j}\},
$$

where the empty product, for $J=0$, is $1$. An **estimate** $\hat\theta_p$ is a value of $\theta\in\mathbb R$ at which $L_p$ attains its maximum over $\mathbb R$. The declaration is the set of all estimates; for $J=0$ every real number is an estimate.

## Related results

- [The strict classification maximizes the contamination mixture likelihood](strict-classification-maximizes-the-contamination-mixture-likelihood.md)
- [The profile likelihood of the contamination mixture is continuous](contamination-mixture-profile-likelihood-is-continuous.md)
- [Confidence set of the contamination mixture method](contamination-mixture-confidence-set.md)
- [Confidence set of the contamination mixture method with overdispersion](contamination-mixture-confidence-set-with-overdispersion.md)

## Remarks

The source's claims beyond the statement above. The standard errors are treated as fixed and known, the variants are taken to be strongly associated with the risk factor, and the ratio estimates are taken to be approximately normal. Each estimate is modelled as a two-component mixture:

$$
\hat\theta_j \sim N\big(\theta, \mathrm{se}(\hat\theta_j)^2\big) \ \text{if variant } j \text{ is a valid instrument}, \qquad \hat\theta_j \sim N\big(0, \psi^2 + \mathrm{se}(\hat\theta_j)^2\big) \ \text{otherwise},
$$

where invalid variants estimate other values $\theta_{F,j} \sim N(0,\psi^2)$. With a configuration $\zeta \in \{0,1\}^J$ ($\zeta_j = 1$ iff $j$ is valid), the likelihood is

$$
L(\theta,\zeta) = \prod_{j=1}^J\big[\zeta_j\,L_{V,j}(\theta) + (1-\zeta_j)\,L_{F,j}\big].
$$

For every $\theta$ the profile likelihood is the maximum of $L(\theta,\zeta)$ over the configurations $\zeta$, [attained at $\hat\zeta^\theta_j = \mathbf 1\{L_{V,j}(\theta) > L_{F,j}\}$](strict-classification-maximizes-the-contamination-mixture-likelihood.md). So $L_p(\theta)$ is computed from the $2J$ factors, in $O(J)$ operations for $J\ge1$, instead of from the $2^J$ values $L(\theta,\zeta)$.

The authors recommend a sensitivity analysis in $\psi$, starting from $1.5$ times the standard deviation of the ratio estimates.

The following is derived here from the definitions. A strong association with the risk factor does not by itself make a ratio estimate approximately normal. If the estimated associations of a variant with the outcome and with the risk factor are jointly normal, or independent and each approximately normal, and the second one is strong, that is, its standard error is small compared with the absolute value of its mean, then the ratio estimate is constant or approximately normal. For given $\theta$ and $\zeta$, the product $L(\theta,\zeta)$ is the joint density of the ratio estimates, at their observed values, if they are independent with the normal laws above. The starting value $1.5$ times the standard deviation of the ratio estimates can be used only when it is defined and positive, since the method needs $\psi>0$.

Variant $j$ is classed valid, $L_{V,j}(\theta)>L_{F,j}$, exactly when

$$
\frac{(\theta-\hat\theta_j)^2}{\mathrm{se}(\hat\theta_j)^2}<\frac{\hat\theta_j^2}{\psi^2+\mathrm{se}(\hat\theta_j)^2}+\log\frac{\psi^2+\mathrm{se}(\hat\theta_j)^2}{\mathrm{se}(\hat\theta_j)^2}.
$$

For all other $\theta$, so for a variant whose ratio estimate is far from $\theta$ in this sense, the factor of variant $j$ in $L_p(\theta)$ is $L_{F,j}$, which does not depend on $\theta$. So, however far $\theta$ is from $\hat\theta_j$, the factor of an outlying (pleiotropic) variant does not fall below $L_{F,j}$. This does not bound its influence on the estimate $\hat\theta_p$.

The profile log-likelihood $\log L_p$ is a sum over the variants of the maximum of a concave quadratic in $\theta$ and a constant, hence piecewise a polynomial in $\theta$ of degree at most $2$, and it can have several local maxima.

## Sources

- S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson, "A robust and efficient method for Mendelian randomization with hundreds of genetic variants", Nature Communications 11, 376 (2020), <https://doi.org/10.1038/s41467-019-14156-4> (PMC6969055). Methods, "Contamination mixture method", Eqs. (5)–(8) and the paragraph before Eq. (9).
