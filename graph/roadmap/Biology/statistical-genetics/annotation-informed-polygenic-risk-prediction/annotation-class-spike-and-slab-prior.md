# Annotation-class spike-and-slab prior

Let $M$ SNPs, numbered $1, \dots, M$, carry a finite family of annotation categories $S_j \subseteq \{1, \dots, M\}$ with real coefficient estimates $\hat\tau_j$. Suppose that the total $\sum_k \sum_{j : k \in S_j} \hat\tau_j$ of the per-SNP estimates $\sum_{j : k \in S_j} \hat\tau_j$ is not zero. Let $p_0 \in (0,1]$ and $H_0^2 > 0$ be a reference proportion of causal SNPs and a reference heritability, which fix the variance of a causal effect, and let $\hat H^2 \in \mathbb R$ be an estimate of the heritability.

Let $T_i$ be the set of SNPs with exactly the same annotation membership as SNP $i$, and $M_{T_i} = |T_i|$. The heritability of $T_i$ is estimated by apportioning $\hat H^2$ in proportion to the per-SNP estimates,

$$\hat H_{T_i}^2 = \frac{\sum_{k \in T_i} \sum_{j : k \in S_j} \hat\tau_j}{\sum_{k} \sum_{j : k \in S_j} \hat\tau_j}\, \hat H^2 .$$

Let $V$ be the variance of a causal effect, so that $H_0^2 = p_0 M V$, and put

$$V = \frac{H_0^2}{p_0 M}, \qquad p_{T_i} = \frac{p_0\, M\, \hat H_{T_i}^2}{M_{T_i}\, H_0^2} .$$

Suppose that $0 \le p_{T_i} \le 1$ for every $i$, that is, $0 \le \hat H_{T_i}^2 \le M_{T_i} H_0^2 / (p_0 M)$. The *annotation-class prior* of the effect size $\beta_i$ of SNP $i$ is the probability measure

$$\beta_i \sim p_{T_i}\, \mathcal{N}(0, V) + (1 - p_{T_i})\,\delta_0$$

on $\mathbb R$, the mixture with weights $p_{T_i}$ and $1 - p_{T_i}$ of a normal law and the point mass at $0$.

## Remarks

The setting of the source and the use of the prior are described on the page on the [annotation-scaled prior](annopred-annotation-informed-spike-and-slab-priors.md), which has a common causal proportion and effect sizes that depend on the annotations. Here the variance of a causal effect is common, and the causal proportion depends on the annotations.

See [Class heritability under the annotation-class prior](class-heritability-under-the-annotation-class-prior.md).

## Sources

- Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X, Zhao H, "Leveraging functional annotations in genetic risk prediction for human complex diseases" (2017), Methods, "Heritability partition" and "Empirical prior of effect size", <https://doi.org/10.1371/journal.pcbi.1005589>, PMCID PMC5481142 (not read; unverified).
