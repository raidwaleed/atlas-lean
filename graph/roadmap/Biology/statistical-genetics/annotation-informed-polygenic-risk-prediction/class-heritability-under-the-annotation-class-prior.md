# Class heritability under the annotation-class prior

Take $M$ SNPs with annotation categories $S_j$, real estimates $\hat\tau_j$ whose total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$ is not zero, a proportion $p_0 \in (0,1]$, a real $\hat H^2$ and $H_0^2 > 0$ as for the [annotation-class prior](annotation-class-spike-and-slab-prior.md). Let $T_i$, $M_{T_i}$, $\hat H_{T_i}^2$, $V = H_0^2/(p_0 M)$ and $p_{T_i} = p_0 M \hat H_{T_i}^2/(M_{T_i} H_0^2)$ be as there, and suppose that $0 \le p_{T_i} \le 1$ for every $i$. Then, for every $i$:

1. The annotation-class prior of $\beta_i$ is $p_{T_i}\, \mathcal{N}(0, V) + (1 - p_{T_i})\,\delta_0$.
2. The expected heritability of $T_i$, that is, the sum of $\mathbb E[\beta_k^2]$ over $k \in T_i$, is $p_{T_i} M_{T_i} V$.
3. $p_{T_i} M_{T_i} V = \hat H_{T_i}^2$.
4. If one category is the set of all SNPs and $\hat\tau_j = 0$ for every other category, then $p_{T_i} = p_0 \hat H^2/H_0^2$, so every SNP has the same prior

$$\beta_i \sim p\, \mathcal{N}(0, V) + (1 - p)\,\delta_0, \qquad p = \frac{p_0 \hat H^2}{H_0^2} .$$

## Remarks

The source's claims beyond the statement above. For $\hat H^2 > 0$ the prior in item 4 is the point-normal prior of LDpred.

Derived here: if all per-SNP estimates are equal, then $\hat H_{T_i}^2 = (M_{T_i}/M)\, \hat H^2$, so $p_{T_i} = p_0 \hat H^2/H_0^2$ for every $i$, and every SNP has the prior in item 4. Its causal proportion is $p$, which is $p_0$ if and only if $\hat H^2 = H_0^2$, and the sum of its variances over the $M$ SNPs is $M p V = \hat H^2$.

## Proof sketch

The expected number of causal SNPs in $T_i$ is $p_{T_i} M_{T_i}$ and each causal SNP contributes $V$, so the expected heritability of $T_i$ is $p_{T_i} M_{T_i} V = p_0 M V\, \hat H_{T_i}^2/H_0^2 = \hat H_{T_i}^2$. In item 4 every per-SNP estimate is the same number, so $\hat H_{T_i}^2 = (M_{T_i}/M)\, \hat H^2$.

## Sources

- Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X, Zhao H, "Leveraging functional annotations in genetic risk prediction for human complex diseases" (2017), Methods, "Heritability partition" and "Empirical prior of effect size", <https://doi.org/10.1371/journal.pcbi.1005589>, PMCID PMC5481142 (not read; unverified).
