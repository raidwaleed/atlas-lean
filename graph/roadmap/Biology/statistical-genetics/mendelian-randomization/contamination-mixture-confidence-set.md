# Confidence set of the contamination mixture method

Take the [contamination mixture method](contamination-mixture-profile-likelihood-estimator.md) for $J$ genetic variants, with the valid and invalid factors $L_{V,j}(\theta)$ and $L_{F,j}$ of variant $j$. Let $L_p$ be the profile likelihood, let $\hat\theta_p$ be the estimate, a maximizer of $L_p$, and let $\chi^2_{1,0.95}$ be the $0.95$-quantile of the chi-square law with one degree of freedom, that is, its [upper critical value](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-critical-value.md) at the level $0.05$. The $95\%$ confidence set of the method is

$$\big\{\theta\in\mathbb R : 2[\log L_p(\hat\theta_p)-\log L_p(\theta)]\le\chi^2_{1,0.95}\big\}.$$

The name refers to the level of the test that is inverted. The definition contains no claim on the coverage.

## Depends on

- [Profile-likelihood estimator of the contamination mixture method](contamination-mixture-profile-likelihood-estimator.md), for the profile likelihood and the estimate
- [Upper critical value of a chi-square law](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-critical-value.md)

## Proof depends on

None.

## Expansion

It remains to compare the definition with the source and with the declaration recorded as its counterpart, which allows any reference value instead of $\hat\theta_p$ and contains the factor of the [set with overdispersion](contamination-mixture-confidence-set-with-overdispersion.md).

## Remarks

The source's claims beyond the statement above. The set inverts Wilks' likelihood-ratio test. It need not be symmetric or connected, and disjoint pieces indicate groups of variants with distinct causal estimates.

## Sources

- S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson, "A robust and efficient method for Mendelian randomization with hundreds of genetic variants", Nature Communications 11, 376 (2020), <https://doi.org/10.1038/s41467-019-14156-4> (PMC6969055). Methods, "Contamination mixture method", Eq. (9) and the paragraph after it.
