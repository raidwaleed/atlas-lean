# Annotation-weighted SKAT statistic

Consider a finite set of variants $j$, real numbers $a_1, a_2 > 0$, and for each variant $j$ of the
set a real number $\mathrm{MAF}_j$ with $0 < \mathrm{MAF}_j < 1$, its minor allele frequency, and a
real number $\hat\pi_j$, its estimated probability of being causal. Let $w_j$ be the density of the
Beta distribution with parameters $a_1$ and $a_2$ at $\mathrm{MAF}_j$,

$$w_j = \mathrm{Beta}(\mathrm{MAF}_j; a_1, a_2) = \frac{\Gamma(a_1 + a_2)}{\Gamma(a_1)\,\Gamma(a_2)}\, \mathrm{MAF}_j^{a_1 - 1} (1 - \mathrm{MAF}_j)^{a_2 - 1}.$$

For a finite set of subjects $i$ with real traits $Y_i$, real genotypes $G_{ij}$ and real fitted
means $\hat\mu_i$, let $S_j = \sum_i G_{ij}(Y_i - \hat\mu_i)$ be the marginal score of variant $j$.
The annotation-weighted SKAT statistic is

$$Q_{\mathrm{SKAT}} = \sum_{j} \hat\pi_j w_j^2 S_j^2,$$

which is $0$ for the empty set of variants.

See [Marginal score of a genetic variant](marginal-score-of-a-genetic-variant.md) for
the scores $S_j$, and
[Estimated causal probability of a variant from a quantitative annotation](estimated-causal-probability-from-a-quantitative-annotation.md)
and
[Estimated causal probability of a variant from a qualitative annotation](estimated-causal-probability-from-a-qualitative-annotation.md)
for two choices of $\hat\pi_j$. See [Annotation-weighted burden statistic](annotation-weighted-burden-skat-and-acat-v-statistics.md)
and [Annotation-weighted ACAT-V statistic](annotation-weighted-acat-v-statistic.md) for the two other
statistics. See
[SKAT variance-component score statistic](../../../skat-variance-component-test/skat-q.md) for the
SKAT statistic of a linear null model.

## Remarks

The source's claims beyond the statement above.

Each annotation $k = 0, \dots, K$ gives estimates $\hat\pi_{jk}$ and a statistic
$Q_{\mathrm{SKAT},k}$, with $\hat\pi_{jk}$ in the place of $\hat\pi_j$. The intercept annotation
$k = 0$ has $\hat\pi_{j0} = 1$ for every variant and gives the SKAT statistic that is weighted by the
minor allele frequencies alone.

The test assumes that the effects $\beta_j$ of the variants on the trait are uncorrelated and that $\beta_j$ has mean $0$ and variance
$\pi_{jk} w_j^2 \tau_k$, where $\pi_{jk}$ is the probability that the variant is causal, estimated by
$\hat\pi_{jk}$, and $\tau_k$ is a variance component.

In a Gaussian working model, fix $G$ and $D=\operatorname{diag}(\pi_{jk}w_j^2)$, and let
$\beta\sim N(0,\tau_kD)$. Given $\beta$, let the traits be independent normal variables with means
$\mu_i+(G\beta)_i$ and known common variance $\sigma^2>0$. At the fitted null means, the marginal
log-likelihood has right derivative
$\frac{1}{2\sigma^4}\sum_j\pi_{jk}w_j^2S_j^2-\frac{1}{2\sigma^2}\operatorname{tr}(GDG^\top)$ at
$\tau_k=0$. This is not part of the formal statement.

For a fixed set of variants and fixed numbers $\hat\pi_j\ge0$ and $w_j$, suppose that under the null
hypothesis the vector of the scores $S_j$ of $n$ subjects, divided by $\sqrt n$, converges in distribution as
$n\to\infty$ to a normal vector with mean $0$ and covariance matrix $V$. Then $Q_{\mathrm{SKAT}}/n$ converges
in distribution to $\sum_i\lambda_iX_i$ with independent $\chi^2_1$ variables $X_i$ and the eigenvalues
$\lambda_i$ of $D^{1/2}VD^{1/2}$, where $D=\operatorname{diag}(\hat\pi_jw_j^2)$. Through the matrix
$V$ this limit accounts for linkage disequilibrium among the variants. This is not part of the formal
statement.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
