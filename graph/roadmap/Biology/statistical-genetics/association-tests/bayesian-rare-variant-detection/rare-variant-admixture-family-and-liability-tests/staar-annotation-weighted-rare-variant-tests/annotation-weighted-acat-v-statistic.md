# Annotation-weighted ACAT-V statistic

Consider a finite set of variants $j$, real numbers $a_1, a_2 > 0$, and for each variant $j$ of the
set a real number $\mathrm{MAF}_j$ with $0 < \mathrm{MAF}_j < 1$, its minor allele frequency, and a
real number $\hat\pi_j$, its estimated probability of being causal. Let $w_j$ be the density of the
Beta distribution with parameters $a_1$ and $a_2$ at $\mathrm{MAF}_j$,

$$w_j = \mathrm{Beta}(\mathrm{MAF}_j; a_1, a_2) = \frac{\Gamma(a_1 + a_2)}{\Gamma(a_1)\,\Gamma(a_2)}\, \mathrm{MAF}_j^{a_1 - 1} (1 - \mathrm{MAF}_j)^{a_2 - 1}.$$

Let every variant $j$ also have a natural number $\mathrm{MAC}_j$, its minor allele count, and suppose
that at least one variant of the set has $\mathrm{MAC}_j \le 10$. Let $p_0$ be a real number with
$0 < p_0 < 1$, and for every variant $j$ with $\mathrm{MAC}_j > 10$ let $p_j$ be a real number with
$0 < p_j < 1$. Put

$$c_j = \hat\pi_j w_j^2\, \mathrm{MAF}_j (1 - \mathrm{MAF}_j),$$

and let $\overline{c}$ be the average of $c_j$ over the variants with $\mathrm{MAC}_j \le 10$. The
annotation-weighted ACAT-V statistic is

$$Q_{\mathrm{ACAT\text{-}V}} = \overline{c}\, \tan\Big(\Big(\frac12 - p_0\Big)\pi\Big) + \sum_{j \,:\, \mathrm{MAC}_j > 10} c_j \tan\Big(\Big(\frac12 - p_j\Big)\pi\Big).$$

See
[Estimated causal probability of a variant from a quantitative annotation](estimated-causal-probability-from-a-quantitative-annotation.md)
and
[Estimated causal probability of a variant from a qualitative annotation](estimated-causal-probability-from-a-qualitative-annotation.md)
for two choices of $\hat\pi_j$. See [Annotation-weighted burden statistic](annotation-weighted-burden-skat-and-acat-v-statistics.md)
and [Annotation-weighted SKAT statistic](annotation-weighted-skat-statistic.md) for the two other statistics.

## Remarks

The source's claims beyond the statement above.

For a variant $j$ with $\mathrm{MAC}_j > 10$, the number $p_j$ is the single-variant p-value of the
marginal score of $j$. The number $p_0$ is the p-value of the annotation-weighted burden statistic of
the variants with $\mathrm{MAC}_j \le 10$. See [Marginal score of a genetic variant](marginal-score-of-a-genetic-variant.md)
for the score.

Each annotation $k = 0, \dots, K$ gives estimates $\hat\pi_{jk}$, a burden p-value $p_{0,k}$ and a
statistic $Q_{\mathrm{ACAT\text{-}V},k}$, with $\hat\pi_{jk}$ in the place of $\hat\pi_j$ and $p_{0,k}$ in the place of $p_0$, if $0 < p_{0,k} < 1$. The intercept annotation $k = 0$ has $\hat\pi_{j0} = 1$ for every variant and
gives the ACAT-V statistic that is weighted by the minor allele frequencies alone.

For fixed nonnegative numbers $c_j$ with $s=\overline{c}+\sum_{j:\,\mathrm{MAC}_j>10}c_j>0$, if $p_0$
and the $p_j$ are independent and uniform on $(0,1)$, then $Q_{\mathrm{ACAT\text{-}V}}/s$ has the standard
Cauchy law. This is not part of the formal statement.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
