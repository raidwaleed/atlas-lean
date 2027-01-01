# Weir–Cockerham variance components of allele frequencies

Consider one biallelic locus with allele $A$, sampled from $r$ subpopulations that are replicates of the same evolutionary process. Let $p$ be the expected frequency of $A$ over replicate populations. For a gene copy define the indicator $x = 1$ if it carries $A$ and $x = 0$ otherwise. Assume each copy in the pairs below has the same marginal probability $p$ of carrying $A$, with $0<p<1$. Write

- $F$ for the correlation of $x$ between the two gene copies within an individual (total inbreeding),
- $\theta$ for the correlation of $x$ between gene copies in different individuals of the same subpopulation (coancestry),
- when $\theta\ne 1$, $f$ for the within-individual coefficient relative to the subpopulation, defined by $1 - F = (1 - f)(1 - \theta)$.

Then the total variance $p(1-p)$ of $x$ decomposes into three components, between subpopulations, between individuals within subpopulations, and between gene copies within individuals:

$$\sigma_a^2 = p(1-p)\,\theta, \qquad \sigma_b^2 = p(1-p)\,(F - \theta), \qquad \sigma_c^2 = p(1-p)\,(1 - F),$$

with $\sigma_a^2 + \sigma_b^2 + \sigma_c^2 = p(1-p)$. These are covariance components, not variances of independent effects, and need not be nonnegative: $\sigma_b^2 < 0$ whenever $F < \theta$. For example, in identical replicate populations made entirely of heterozygotes, with a fair random ordering of the two copies chosen independently for each individual, $p = \tfrac12$, $F = -1$ and $\theta = 0$, so $\sigma_b^2 = -\tfrac14$. The first two coefficients can be recovered as

$$\theta = \frac{\sigma_a^2}{\sigma_a^2 + \sigma_b^2 + \sigma_c^2}, \qquad F = 1 - \frac{\sigma_c^2}{\sigma_a^2 + \sigma_b^2 + \sigma_c^2}.$$

If $\theta\ne 1$, then also

$$f = 1 - \frac{\sigma_c^2}{\sigma_b^2 + \sigma_c^2}.$$

Here $\theta$ plays the role of Wright's $F_{ST}$, $F$ of $F_{IT}$ and $f$ of $F_{IS}$.

## Depends on

- [Wright's hierarchical F-statistics identity](hierarchical-f-statistics.md)

## Proof depends on

None beyond the definitions of covariance and correlation.

## Expansion

Let $V=p(1-p)$, and let $C_I$ and $C_S$ denote the covariances of the two indicators within an individual and between different individuals of the same subpopulation, respectively. Each indicator has variance $V$, so $C_I=VF$ and $C_S=V\theta$. The successive increments from $0$ to $C_S$, then to $C_I$, then to $V$ are $C_S$, $C_I-C_S$ and $V-C_I$. These give the three displayed components and telescope to $V$. In particular, the middle increment is a difference of covariances, not the variance of a random effect.

Dividing by $V>0$ gives the ratios for $\theta$ and $F$. The other denominator is $\sigma_b^2+\sigma_c^2=V-C_S=V(1-\theta)$. Only when it is nonzero can one divide $1-F=(1-f)(1-\theta)$ by $1-\theta$ to recover $f$.

For example, let each replicate subpopulation independently be fixed for $A$ with probability $p$ and for the other allele otherwise. Copies in the same subpopulation agree almost surely, so $F=\theta=1$ despite $V>0$. The proposed ratio for $f$ then involves $0/0$, and the identity reduces to $0=0$. If $p$ itself is $0$ or $1$, even the two correlations are undefined.

## Sources

- B. S. Weir and C. C. Cockerham, *Estimating F-statistics for the analysis of population structure*, Evolution 38 (1984), 1358–1370. <https://doi.org/10.1111/j.1558-5646.1984.tb05657.x>
