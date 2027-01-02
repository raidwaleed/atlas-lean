# Trans-ethnic LD score regression of z-score products

Let two populations $p=1,2$ have association studies of the same trait with $N_1$ and $N_2$ individuals, and let $1,\dots,M$ be the SNPs. Let $a_C(k)$ be real numbers, the values of finitely many annotations $C$ at the SNPs $k$, and let $\theta_C$ be real coefficients. On a probability space let $\beta_{pk}$ be the per-allele causal effect of SNP $k$ in population $p$ and $e_{pj}$ the sampling noise at SNP $j$ in population $p$, random variables such that

- the effects are square integrable with $\mathbb E[\beta_{pk}]=0$, and $\mathbb E[\beta_{pk}\beta_{pl}]=0$ for $k\ne l$ in each population $p$;
- $\operatorname{Cov}(\beta_{1k},\beta_{2k})=\sum_Ca_C(k)\,\theta_C$ for every $k$, and $\operatorname{Cov}(\beta_{1k},\beta_{2l})=0$ for $k\ne l$;
- the noise is integrable with $\mathbb E[e_{pj}]=0$, the vectors $(e_{1j})_j$ and $(e_{2j})_j$ are independent, and the vector of all effects is independent of the vector of all noise terms.

For real numbers $r_{pjk}$ (the linkage disequilibrium between SNPs $j$ and $k$ in population $p$) and $\sigma_{pk}$ (the genotype standard deviation of SNP $k$ in population $p$) put

$$Z_{pj}=\sqrt{N_p}\sum_kr_{pjk}\,\sigma_{pk}\,\beta_{pk}+e_{pj},\qquad\ell_\times(j,C)=\sum_kr_{1jk}\,r_{2jk}\,\sigma_{1k}\,\sigma_{2k}\,a_C(k).$$

Then for every SNP $j$

$$\mathbb E[Z_{1j}Z_{2j}]=\sqrt{N_1N_2}\sum_C\ell_\times(j,C)\,\theta_C.$$

See [Weighted least-squares fit of trans-ethnic z-score products](weighted-least-squares-fit-of-trans-ethnic-z-score-products.md) for estimates of the coefficients $\theta_C$, and [Trans-ethnic genetic covariance and heritability of a SNP category](trans-ethnic-genetic-covariance-and-heritability-of-a-snp-category.md) for the quantities of a category that are computed from such coefficients.

## Remarks

In the small-effect approximation with standardised genotypes, $r_{pjk}$ is the Pearson correlation of the genotypes at $j$ and $k$ in population $p$. A one-standard-deviation change at $k$ corresponds to the effect $\sigma_{pk}\beta_{pk}$ because $\beta_{pk}$ is measured per allele. These choices explain the coefficients of the approximation; the expectation identity is exact for the displayed model. This is not part of the formal statement.

The number $\ell_\times(j,C)$ is called the trans-ethnic LD score of SNP $j$ with respect to $C$; in practice it can be computed from reference panels matched to the two populations. In applications $Z_{pj}$ can be taken as an approximation of the marginal z-score of SNP $j$ in the study of population $p$; the identity is exact for $Z_{pj}$, and holds for the observed statistics only as far as this approximation does. The statement needs no assumption on the residuals of the individual phenotypes in the two studies. The independence of the two noise vectors is an assumption that is made for studies without common individuals. It does not remove the terms with $k\ne l$ in the proof below, which concern the effects and not the noise. The model has effects per allele, so the genotype standard deviations $\sigma_{pk}$, which depend on the allele frequencies, appear in the formula. This is not part of the formal statement.

## Proof sketch

Multiplying the two expressions gives the double sum $\sqrt{N_1N_2}\sum_k\sum_lr_{1jk}r_{2jl}\,\sigma_{1k}\sigma_{2l}\,\beta_{1k}\beta_{2l}$ and three terms that contain noise. The latter have mean zero, because $e_{1j}$ and $e_{2j}$ are centred, independent of each other and of the effects. In the double sum $\mathbb E[\beta_{1k}\beta_{2l}]=\operatorname{Cov}(\beta_{1k},\beta_{2l})$, because the effects are centred, and this vanishes for $k\ne l$. What remains is $\sqrt{N_1N_2}\sum_kr_{1jk}r_{2jk}\sigma_{1k}\sigma_{2k}\operatorname{Cov}(\beta_{1k},\beta_{2k})$, and inserting the linear annotation model gives the formula.

## Sources

- H. Shi, S. Gazal, M. Kanai, E. M. Koch, et al., "Population-specific causal disease effect sizes in functionally important regions impacted by selection", Nature Communications 12 (2021), Results (Equation (1)) and Methods, <https://doi.org/10.1038/s41467-021-21286-1> (PMC7889654).
