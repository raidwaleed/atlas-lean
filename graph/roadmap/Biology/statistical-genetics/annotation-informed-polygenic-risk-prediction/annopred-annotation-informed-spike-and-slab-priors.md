# Annotation-scaled spike-and-slab prior

Let $M$ SNPs, numbered $1, \dots, M$, carry a finite family of annotation categories $S_j \subseteq \{1, \dots, M\}$ with real coefficient estimates $\hat\tau_j$. The per-SNP estimate of SNP $i$ is $\sum_{j : i \in S_j} \hat\tau_j$. Suppose that the total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$ of these estimates is positive. Let $p_0 \in (0,1]$ be the overall proportion of causal SNPs and $\hat H^2 > 0$ an estimate of the heritability. Put

$$\hat\sigma_i^2 = c \sum_{j : i \in S_j} \hat\tau_j, \qquad c = \frac{\hat H^2}{\sum_k \sum_{j : k \in S_j} \hat\tau_j},$$

so that $c > 0$ and $\sum_i \hat\sigma_i^2 = \hat H^2$, and suppose that $\hat\sigma_i^2 \ge 0$ for every $i$. The *annotation-scaled prior* of the effect size $\beta_i$ of SNP $i$ is the probability measure

$$\beta_i \sim p_0\, \mathcal{N}\!\Big(0, \frac{\hat\sigma_i^2}{p_0}\Big) + (1 - p_0)\,\delta_0$$

on $\mathbb R$, the mixture with weights $p_0$ and $1 - p_0$ of a normal law and the point mass at $0$. For $\hat\sigma_i^2 = 0$ the normal law is the point mass at $0$.

## Remarks

The source's claims beyond the statement above. With standardized phenotype and genotypes and $Y = X\beta + \varepsilon$, let $S_0, S_1, \dots, S_K$ be functional annotation categories ($S_0$ the whole genome) and suppose, as in [stratified LD-score regression](../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/integral-chi-sq-of-annot.md) with its [random-effects model](../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/model.md), that per-SNP heritability is additive over overlapping annotations: $\mathrm{Var}(\beta_i) = \sum_{j : i \in S_j} \tau_j$, with $\hat\tau_j$ estimated from GWAS summary statistics. The estimates $\hat\tau_j$ can be negative, so the prior is defined only under the conditions above. The proportion $p_0$ is a tuning parameter, and $\hat H^2$ is a summary-statistic estimate of chip heritability (an approximation to the Haseman–Elston estimator computed from the mean of $N\hat\beta_i^2$ and the mean LD score). Rescaling by $c$ adapts per-SNP heritabilities estimated with all reference SNPs to the much smaller set of SNPs used for prediction.

Either this prior or the [annotation-class prior](annotation-class-spike-and-slab-prior.md) is combined with the [block-conditional likelihood of the marginal effects](block-conditional-likelihood-of-marginal-effects.md), and posterior means are computed by Gibbs sampling within LD blocks; $p_0$ and the choice of prior are tuned on held-out data. Annotations that concentrate heritability (conserved or tissue-specific functional regions) increase prediction accuracy across several complex diseases relative to annotation-agnostic priors.

See [Variances under the annotation-scaled prior](variances-under-the-annotation-scaled-prior.md).

## Sources

- Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X, Zhao H, "Leveraging functional annotations in genetic risk prediction for human complex diseases" (2017), Methods, "Heritability partition" and "Empirical prior of effect size", <https://doi.org/10.1371/journal.pcbi.1005589>, PMCID PMC5481142.
