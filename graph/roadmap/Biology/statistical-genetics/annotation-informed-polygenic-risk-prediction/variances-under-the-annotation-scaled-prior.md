# Variances under the annotation-scaled prior

Take $M$ SNPs with annotation categories $S_j$, real estimates $\hat\tau_j$ of positive total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$, a proportion $p_0 \in (0,1]$ and an estimate $\hat H^2 > 0$ as for the [annotation-scaled prior](annopred-annotation-informed-spike-and-slab-priors.md). Put $c = \hat H^2 / \sum_k \sum_{j : k \in S_j} \hat\tau_j$ and $\hat\sigma_i^2 = c \sum_{j : i \in S_j} \hat\tau_j$, and suppose that $\hat\sigma_i^2 \ge 0$ for every $i$. Then:

1. $c > 0$.
2. The annotation-scaled prior of $\beta_i$ is $p_0\, \mathcal{N}(0, \hat\sigma_i^2/p_0) + (1 - p_0)\,\delta_0$.
3. The prior variance of $\beta_i$ is $\hat\sigma_i^2$.
4. The sum of the prior variances over all SNPs is $\hat H^2$.
5. If one category is the set of all SNPs and $\hat\tau_j = 0$ for every other category, then for every $i$

$$\beta_i \sim p_0\, \mathcal{N}\!\Big(0, \frac{\hat H^2}{M p_0}\Big) + (1 - p_0)\,\delta_0 .$$

## Remarks

The source's claims beyond the statement above. The prior in item 5 is the point-normal prior of LDpred. If no annotation is informative, that is, if all per-SNP estimates are equal, then $\hat\sigma_i^2 = \hat H^2/M$ for every $i$, and every SNP has the prior in item 5.

## Proof sketch

Both parts of the mixture have mean $0$, so $\mathrm{Var}(\beta_i) = p_0 \cdot \hat\sigma_i^2/p_0 = \hat\sigma_i^2$, and summing gives $\hat H^2$ by the choice of $c$. In item 5 every per-SNP estimate is the same number $\hat\tau$, the total is $M\hat\tau$, and $\hat\sigma_i^2 = \hat H^2/M$.

## Sources

- Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X, Zhao H, "Leveraging functional annotations in genetic risk prediction for human complex diseases" (2017), Methods, "Heritability partition" and "Empirical prior of effect size", <https://doi.org/10.1371/journal.pcbi.1005589>, PMCID PMC5481142 (not read; unverified).
