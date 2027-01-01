# Case probability of a carrier of a rare null allele

In the model of [the liability variance explained by a rare null-allele burden](liability-variance-explained-by-a-rare-null-allele-burden.md), let the residual variance be $\sigma^2 = 1$: an individual has $G \in \{0, 1, 2\}$ null alleles, which is a sum of two independent indicators of probability $q \in (0, 1)$, its liability is $\ell = \beta G + \varepsilon$ with $\beta \in \mathbb{R}$ and a standard normal $\varepsilon$ independent of $G$, and it is a case if $\ell \ge T$. A carrier is an individual with $G \ge 1$. With the standard normal distribution function $\Phi$,

$$P(\text{case} \mid G \ge 1) = \frac{2(1 - q)\bigl(1 - \Phi(T - \beta)\bigr) + q\bigl(1 - \Phi(T - 2\beta)\bigr)}{2 - q},$$

and therefore

$$\bigl|P(\text{case} \mid G \ge 1) - \bigl(1 - \Phi(T - \beta)\bigr)\bigr| \le \frac{q}{2 - q}.$$

So the case probability of a carrier tends to $1 - \Phi(T - \beta)$, that of a carrier of exactly one null allele, as $q \to 0$ with $\beta$ and $T$ fixed.

## Depends on

- [Liability variance explained by a rare null-allele burden](liability-variance-explained-by-a-rare-null-allele-burden.md)
- [Case indicator of the threshold model](../../../ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/case-ind.md)

## Proof depends on

None.

## Sources

- R. Do, N. O. Stitziel, H.-H. Won, A. B. Jørgensen, S. Duga, P. Angelica Merlini et al., "Exome sequencing identifies rare LDLR and APOA5 alleles conferring risk for myocardial infarction", Nature (2015), Methods "Estimation of Heritability Explained by a Burden of Rare Mutations in the APOA5 and LDLR Genes", <https://doi.org/10.1038/nature13917>, PMCID PMC4319990.
- The formula and the bound are derived here; the source is credited for the model.
