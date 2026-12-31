# Marginal score of a genetic variant

Consider a finite set of subjects $i$ with real traits $Y_i$ and real numbers $\hat\mu_i$, the fitted
means of the traits under a null model. For a variant $j$ with real genotypes $G_{ij}$, the marginal
score of $j$ is

$$S_j = \sum_i G_{ij} (Y_i - \hat\mu_i).$$

See [Annotation-weighted burden statistic](annotation-weighted-burden-skat-and-acat-v-statistics.md)
and [Annotation-weighted SKAT statistic](annotation-weighted-skat-statistic.md) for two statistics of a
set of variants that are built from the marginal scores.

## Remarks

The source's claims beyond the statement above.

For $n$ subjects with traits $Y_i$ of mean $\mu_i$, covariates $X_i$ and genotypes
$G_i = (G_{i1}, \dots, G_{ip})$ of a set of $p$ rare variants, the model with link function $g$ is

$$g(\mu_i) = \alpha_0 + X_i^\top \alpha + G_i^\top \beta.$$

For related samples the right-hand side has an additional term $b_i$, where the random effect
$b = (b_1, \dots, b_n)$ has the law $N(0, \sum_l \theta_l \Phi_l)$, with variance components $\theta_l$ and $n \times n$ matrices $\Phi_l$, and $\mu_i$ is the mean of $Y_i$ given $b$. The null hypothesis
is $\beta = 0$, and the $\hat\mu_i$ are computed under the null model, which is the model with
$\beta = 0$.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
