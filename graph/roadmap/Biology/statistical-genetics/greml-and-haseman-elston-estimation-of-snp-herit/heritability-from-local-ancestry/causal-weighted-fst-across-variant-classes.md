# Causal-variant $F_{ST}$ split over variant classes

**Setting.** Two ancestral populations $P_0$ and $P_1$ have allele frequencies $p_{s,0}, p_{s,1} \in (0,1)$ at $N$ SNPs $s = 1, \dots, N$. As in [Heritability explained by local ancestry in a two-way admixed population](local-ancestry-heritability-identity.md), an admixed diploid individual has a random global ancestry proportion with mean $\theta \in (0,1)$. Given this proportion, at each SNP the maternal and the paternal local ancestry are independent, and each comes from $P_1$ with probability equal to the proportion. Each of the two haplotypes carries at SNP $s$ an allele drawn with the frequency of its local ancestral population. For each SNP, the maternal and paternal allele draws for the two populations are four independent variables, and together they are independent of the global ancestry and of all local ancestries. Let $g_s \in \{0,1,2\}$ be the genotype at SNP $s$, let $\sigma_{g,s}^2 = \operatorname{Var}(g_s)$, and let $\gamma_s \in \{0,1,2\}$ be the number of haplotypes with local ancestry $P_1$ at SNP $s$.

Let $\beta_1, \dots, \beta_N$ be real effects and $h^2 = \sum_s \beta_s^2$. Partition the SNPs into finitely many disjoint classes $L$ (for example rare and common variants), and let $N_L$ be the number of SNPs in $L$. Put

$$d_s = \frac{(p_{s,1} - p_{s,0})^2}{\sigma_{g,s}^2}, \qquad h_L^2 = \sum_{s \in L} \beta_s^2, \qquad F_{STC} = \sum_{s=1}^N \frac{\beta_s^2}{h^2}\, d_s,$$

$$F_{ST}^{L} = \sum_{s \in L} \frac{\beta_s^2}{h_L^2}\, d_s, \qquad E_L = \frac{1}{N_L} \sum_{s \in L} d_s .$$

A quotient with denominator $0$ is read as $0$. So $F_{STC} = 0$ if $h^2 = 0$, $F_{ST}^{L} = 0$ if $h_L^2 = 0$, and $E_L = 0$ if $N_L = 0$.

**Statement.**

1. The heritability and the causal-variant differentiation split over the classes:

    $$h^2 = \sum_L h_L^2, \qquad F_{STC} = \sum_L \frac{h_L^2}{h^2}\, F_{ST}^{L}.$$

2. Suppose that the global ancestry proportion is almost surely equal to $\theta$. Let $y = \sum_s \beta_s\,(g_s - \mathbb E[g_s])/\sigma_{g,s} + \varepsilon$ have variance $1$, where $\varepsilon$ is square-integrable and independent of the vector of all genotypes $g_s$ and all local ancestries $\gamma_s$. Suppose that $\operatorname{Cov}(\gamma_s, \gamma_{s'}) = 0$ for all $s \neq s'$ with $\beta_s \neq 0$ and $\beta_{s'} \neq 0$. Then the heritability explained by local ancestry, $h_\gamma^2 = \operatorname{Var}\bigl(\mathbb E[y \mid \gamma_1, \dots, \gamma_N]\bigr)$, is

    $$h_\gamma^2 = 2\theta(1-\theta)\, h^2 \sum_L \frac{h_L^2}{h^2}\, F_{ST}^{L}.$$

3. Let $L$ be a class and $b$ a real number with $N_L\, b \neq 0$. If

    $$h_L^2 = N_L\, b \qquad\text{and}\qquad \sum_{s \in L} \beta_s^2\, d_s = N_L\, b\, E_L,$$

    then $F_{ST}^{L} = E_L$.
4. If all SNPs lie in one class $L$, then $h_L^2 = h^2$ and $F_{ST}^{L} = F_{STC}$.

## Remarks

The declaration also takes, in items 1, 3 and 4, any random variables $g_s$ in place of the genotypes and any frequencies $p_{s,0}, p_{s,1} \in [0,1]$.

The source's claims beyond the statement above. If within each class with $h_L^2 \neq 0$ the effect sizes are independent of the ancestral allele frequencies, then, approximating $h_L^2 = \sum_{s \in L} \beta_s^2$ by $N_L\,\mathbb{E}[\beta^2]$ and $\sum_{s \in L} \beta_s^2 (p_{s,1}-p_{s,0})^2/\sigma_{g,s}^2$ by $N_L\,\mathbb{E}[\beta^2]\,\mathbb{E}_{s \in L}\big[(p_{s,1}-p_{s,0})^2/\sigma_{g,s}^2\big]$, where $N_L$ is the number of SNPs in $L$ and $\mathbb{E}[\beta^2]$ the mean squared effect size in $L$, the class-specific differentiation is approximately the class average, $F_{ST}^{L} \approx \mathbb{E}_{s \in L}\big[(p_{s,1}-p_{s,0})^2/\sigma_{g,s}^2\big]$; with a single class (the infinitesimal model) and $h^2 \neq 0$ this approximates $F_{STC}$ by the average-of-ratios $F_{ST} = \mathbb{E}_s\big[(p_{s,1}-p_{s,0})^2/\sigma_{g,s}^2\big]$. Item 3 is the case in which both substitutions are exact and $N_L b \neq 0$, with $b$ for the mean squared effect size and $E_L$ for the class average.

When global ancestry varies, the identity of item 2 is the plug-in approximation of the page [Heritability explained by local ancestry in a two-way admixed population](local-ancestry-heritability-identity.md).

The average of ratios $\frac1N \sum_s d_s$ shrinks when many rare variants with ratios $d_s$ below this average are included. The value of $F_{STC}$, and hence the plug-in estimate $h^2 \approx h_\gamma^2/(2\theta(1-\theta) F_{STC})$ for $F_{STC} \neq 0$, can depend on how heritability is split across frequency classes: with class values $0.054$ (rare) and $0.182$ (common) and $10\%/90\%$ of heritability in the two classes, $F_{STC} = 0.1 \cdot 0.054 + 0.9 \cdot 0.182 = 0.1692$. Using a wrong $F_{STC}$, also not $0$, scales the heritability estimate by the ratio of the true to the assumed value.

A highly differentiated causal locus, for example the Duffy-null allele for white blood cell count, inflates $F_{STC}$ for that trait when its ratio $d_s$ is larger than the value of $F_{STC}$ from the other causal SNPs; positive selection can produce such a locus. Conditioning on ancestry at such a locus as a fixed effect has been proposed as a correction.

## Proof sketch

(outline; not compared with the source's proof)

The identity in item 1 is a regrouping of the sum defining $F_{STC}$ by class.

## Sources

- N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to characterize the heritability of complex traits", Nature Genetics 46 (2014), <https://doi.org/10.1038/ng.3139> (PMC4244251). Online Methods, Equations (1)-(15); Eq. (4) is stated there as an approximation.
