# Liability variance explained by a rare null-allele burden

Let the rare alleles of a gene have total population frequency $f \in (0, 1)$, and let a fraction $\alpha \in (0, 1]$ of them be **null** (function-destroying) and the others harmless, so that the null alleles have frequency $q = \alpha f$. Let the two alleles of an individual be independent and each be null with probability $q$ ([Hardy–Weinberg proportions](../../../../population-genetics/hardy-weinberg-law/offspring-apply.md)), and let $G \in \{0, 1, 2\}$ be the number of null alleles. Let the liability be

$$\ell = \beta G + \varepsilon,$$

where $\beta \in \mathbb{R}$ is the effect of one null allele and the residual $\varepsilon$ is normal with mean $0$ and variance $\sigma^2 \ge 0$ and independent of the genotype. Then

$$\operatorname{Var}(\beta G) = 2q(1 - q)\beta^2, \qquad \operatorname{Var}(\ell) = 2q(1 - q)\beta^2 + \sigma^2,$$

so the fraction of the liability variance that the burden explains is

$$V = \frac{\operatorname{Var}(\beta G)}{\operatorname{Var}(\ell)} = \frac{2q(1 - q)\beta^2}{2q(1 - q)\beta^2 + \sigma^2},$$

where $0/0$ is read as $0$ if $\beta = 0$ and $\sigma^2 = 0$. In particular, $V = 2q(1 - q)\beta^2$ if $\operatorname{Var}(\ell) = 1$.

Suppose moreover that $\sigma^2 = 1$, so that $\beta$ is measured in standard deviations of the residual, let $T \in \mathbb{R}$ be a threshold, and call an individual a [case](../../../ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/case-ind.md) if $\ell \ge T$. With the standard normal distribution function $\Phi$,

$$P(\text{case} \mid G = 1) = 1 - \Phi(T - \beta), \qquad P(\text{case} \mid G = 0) = 1 - \Phi(T),$$

$$\bigl|P(\text{case}) - (1 - \Phi(T))\bigr| \le 1 - (1 - q)^2, \qquad \bigl|P(\text{case}) - (1 - \Phi(T))\bigr| \le 2q.$$

See [Case probability of a carrier of a rare null allele](case-probability-of-a-carrier-of-a-rare-null-allele.md) for carriers of one or two null alleles, and [Carrier frequencies of rare alleles among cases and controls](carrier-frequencies-of-rare-alleles-among-cases-and-controls.md) for the fit of $q$ and $\beta$ from carrier counts.

## Remarks

These remarks are not part of the formal statement. The formulas for the variances hold also for $f = 1$, when every allele of the gene is rare and $q = \alpha$, and so does the one for $V$ when $\operatorname{Var}(\ell) > 0$; the declaration has $0 < f < 1$.

The burden explains the fraction $V$ of the liability variance, and the share of the heritability $h^2$ it accounts for is $V / h^2$, for every positive variance of the liability and every $h^2 > 0$.

For $\sigma^2 > 0$ and $0 < \kappa < 1$, disease occurs when $\ell$ exceeds the threshold $T$ set by the prevalence $\kappa$. The conditions on the variances, on $h^2$ and on $\kappa$ are added here.

If the liability variance is normalized to $1$, so that $\sigma^2 = 1 - 2q(1 - q)\beta^2$, and if $\sigma > 0$, then $P(\text{case} \mid G = 1) = 1 - \Phi((T - \beta)/\sigma)$ and $P(\text{case} \mid G = 0) = 1 - \Phi(T/\sigma)$. As $q \to 0$ with $\beta$ and $T$ fixed, $\sigma \to 1$, so for a carrier, that is, for $G \ge 1$, $P(\text{case} \mid G \ge 1) \to 1 - \Phi(T - \beta)$, and $P(\text{case}) \to 1 - \Phi(T)$. The condition $\sigma > 0$, the exact formulas and the reading as a limit are added here.

The source's claims beyond the statement above. For early-onset myocardial infarction (prevalence 3–5%), rare APOA5 alleles are estimated to explain 0.08–0.17% and rare LDLR alleles 0.13–0.32% of the liability variance. Each of these is less than 1% of the heritability whenever $h^2 > 0.32$; this condition is added here.

## Proof sketch

(outline; not compared with the source's proof)

For a biallelic locus with allele frequency $q$ and per-allele effect $\beta$, $\mathrm{Var}(\beta G) = \beta^2 \cdot 2q(1-q)$ under Hardy–Weinberg equilibrium, which gives $V$. For $\sigma^2=1$, a carrier of exactly one null allele has liability shifted by $\beta$, hence the case probability $1 - \Phi(T - \beta)$.

## Sources

- R. Do, N. O. Stitziel, H.-H. Won, A. B. Jørgensen, S. Duga, P. Angelica Merlini et al., "Exome sequencing identifies rare LDLR and APOA5 alleles conferring risk for myocardial infarction", Nature (2015), Methods "Rare Variant Association Analysis", "Estimation of Heritability Explained by a Burden of Rare Mutations in the APOA5 and LDLR Genes" and "Sample Size Extrapolations and Power Calculations for Burden of Rare Variants", <https://doi.org/10.1038/nature13917>, PMCID PMC4319990.
