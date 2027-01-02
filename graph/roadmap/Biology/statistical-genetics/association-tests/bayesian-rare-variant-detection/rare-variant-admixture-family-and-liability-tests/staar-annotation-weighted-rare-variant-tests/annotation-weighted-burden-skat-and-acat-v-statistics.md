# Annotation-weighted burden statistic

Consider a finite set of variants $j$, real numbers $a_1, a_2 > 0$, and for each variant $j$ of the
set a real number $\mathrm{MAF}_j$ with $0 < \mathrm{MAF}_j < 1$, its minor allele frequency, and a
real number $\hat\pi_j$, its estimated probability of being causal. Let $w_j$ be the density of the
Beta distribution with parameters $a_1$ and $a_2$ at $\mathrm{MAF}_j$,

$$w_j = \mathrm{Beta}(\mathrm{MAF}_j; a_1, a_2) = \frac{\Gamma(a_1 + a_2)}{\Gamma(a_1)\,\Gamma(a_2)}\, \mathrm{MAF}_j^{a_1 - 1} (1 - \mathrm{MAF}_j)^{a_2 - 1}.$$

For a finite set of subjects $i$ with real traits $Y_i$, real genotypes $G_{ij}$ and real fitted
means $\hat\mu_i$, let $S_j = \sum_i G_{ij}(Y_i - \hat\mu_i)$ be the marginal score of variant $j$.
The annotation-weighted burden statistic is

$$Q_{\mathrm{Burden}} = \Big(\sum_{j} \hat\pi_j w_j S_j\Big)^2,$$

which is $0$ for the empty set of variants.

See [Marginal score of a genetic variant](marginal-score-of-a-genetic-variant.md) for
the scores $S_j$, and
[Estimated causal probability of a variant from a quantitative annotation](estimated-causal-probability-from-a-quantitative-annotation.md)
and
[Estimated causal probability of a variant from a qualitative annotation](estimated-causal-probability-from-a-qualitative-annotation.md)
for two choices of $\hat\pi_j$. See [Annotation-weighted SKAT statistic](annotation-weighted-skat-statistic.md) and
[Annotation-weighted ACAT-V statistic](annotation-weighted-acat-v-statistic.md) for the two other statistics.
See
[Default SKAT variant weight from the Beta(1, 25) density](../../../skat-variance-component-test/beta-weight.md)
for the square of $w_j$ with $a_1 = 1$ and $a_2 = 25$.

## Remarks

The source's claims beyond the statement above.

The effect of variant $j$ on the trait is modelled as $\beta_j = c_j \gamma_j$, where $c_j$ is a
latent indicator, equal to $1$ if the variant is causal and to $0$ if not, $\pi_j = \mathbb{E}[c_j]$
is the probability that the variant is causal, and $|\gamma_j|$ is proportional to $w_j$. So $\beta_j = 0$ whenever $c_j = 0$, which has probability $1 - \pi_j$. The burden test uses, in place of this model, the assumption that $\beta_j$ is proportional to $\pi_j w_j$.

There are annotations $k = 0, \dots, K$, and each of them gives estimates $\hat\pi_{jk}$ and a
statistic $Q_{\mathrm{Burden},k}$, with $\hat\pi_{jk}$ in the place of $\hat\pi_j$. The intercept
annotation $k = 0$ has $\hat\pi_{j0} = 1$ for every variant and gives the burden statistic that is
weighted by the minor allele frequencies alone.

If $w_j$ strictly decreases in $\mathrm{MAF}_j$, as for $(a_1,a_2)=(1,25)$, weighting by the minor
allele frequencies alone gives rarer variants more weight than more common ones, whether they are causal
or not. An annotation that ranks the variants likely to be functional above the others raises their
weight relative to the others. This is not part of the formal statement.

For a fixed set of variants and fixed numbers $\hat\pi_j$ and $w_j$, suppose that under the null hypothesis
the vector of the scores $S_j$ of $n$ subjects, divided by $\sqrt n$, converges in distribution as $n\to\infty$
to a normal vector with mean $0$ and covariance matrix $V$. Then $Q_{\mathrm{Burden}}/n$ converges in
distribution to $\sum_{j,l}\hat\pi_jw_jV_{jl}w_l\hat\pi_l$ times a $\chi^2_1$ variable. Through the matrix
$V$ this limit accounts for linkage disequilibrium among the variants. This is not part of the formal
statement.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
