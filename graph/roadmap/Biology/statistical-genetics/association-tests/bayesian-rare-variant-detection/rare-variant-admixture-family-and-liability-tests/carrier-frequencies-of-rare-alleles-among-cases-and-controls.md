# Carrier frequencies of rare alleles among cases and controls

Let each of the two alleles that an individual has at a gene be, independently of the other, a null rare allele with probability $\alpha f$, a harmless rare allele with probability $(1 - \alpha)f$, and a common allele with probability $1 - f$, where $f \in (0, 1)$ and $\alpha \in (0, 1]$. Put $q = \alpha f$. Let $G$ be the number of null alleles, let $\beta, T \in \mathbb{R}$, and let the individual be a case if $\beta G + \varepsilon \ge T$ and a control otherwise, where $\varepsilon$ is standard normal and independent of the two alleles. With the standard normal distribution function $\Phi$, the probability of being a case is

$$\kappa = (1 - q)^2\bigl(1 - \Phi(T)\bigr) + 2q(1 - q)\bigl(1 - \Phi(T - \beta)\bigr) + q^2\bigl(1 - \Phi(T - 2\beta)\bigr) \in (0, 1).$$

The proportions of individuals with at least one rare allele, null or harmless, among cases and among controls are

$$P(\text{rare carrier} \mid \text{case}) = 1 - \frac{(1 - f)^2\bigl(1 - \Phi(T)\bigr)}{\kappa}, \qquad P(\text{rare carrier} \mid \text{control}) = 1 - \frac{(1 - f)^2\,\Phi(T)}{1 - \kappa}.$$

## Depends on

- [Case indicator of the threshold model](../../../ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/case-ind.md)
- [Hardy–Weinberg proportions](../../../../population-genetics/hardy-weinberg-law/offspring-apply.md)

## Proof depends on

None.

## Remarks

These remarks are not part of the formal statement. Given $\kappa$ and $\alpha$, the parameters $q$ and $\beta$ are fitted, where the model allows it, from the carrier counts in cases and controls, and give the [liability variance explained by the null alleles](liability-variance-explained-by-a-rare-null-allele-burden.md). For rare alleles the carrier frequency in controls estimates the population frequency when the disease is rare both without a null allele and among carriers of one. The estimate is sensitive to $\alpha$: lumping harmless missense alleles with null ones dilutes the per-allele effect, so the same carrier enrichment implies a smaller $\beta$ on more alleles; the estimate can be more sensitive to $\alpha$ than to the prevalence $\kappa$. The restrictions to data that the model can fit and to a rare disease are added here.

## Sources

- R. Do, N. O. Stitziel, H.-H. Won, A. B. Jørgensen, S. Duga, P. Angelica Merlini et al., "Exome sequencing identifies rare LDLR and APOA5 alleles conferring risk for myocardial infarction", Nature (2015), Methods "Estimation of Heritability Explained by a Burden of Rare Mutations in the APOA5 and LDLR Genes", <https://doi.org/10.1038/nature13917>, PMCID PMC4319990.
- The formulas are derived here; the source is credited for the model.
