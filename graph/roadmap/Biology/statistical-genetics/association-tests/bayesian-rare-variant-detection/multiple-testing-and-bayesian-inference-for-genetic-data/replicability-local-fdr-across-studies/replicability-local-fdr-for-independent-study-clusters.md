# Replicability local fdr for independent study clusters

Let $m,k\ge0$ be integers, let $f_0^j,f_1^j$ be the null and the non-null density of a [two-groups model](../../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/two-groups-model.md) for each study $j=1,\dots,m$, and let $z\in\mathbb R^m$. Let $C_1,\dots,C_M$ be pairwise disjoint sets, possibly empty, with union $\{1,\dots,m\}$, the study clusters. For each $l$ let $P_l$ be a real function on $\{0,1\}^{C_l}$, and let the prior be

$$\pi(h)=\prod_{l=1}^MP_l(h_{C_l}),\qquad h\in\{0,1\}^m,$$

where $h_{C_l}$ is the restriction of $h$ to the studies of $C_l$. For $g\in\{0,1\}^{C_l}$ write $|g|=\sum_{j\in C_l}g_j$ and

$$P(z_{C_l}\mid g)=\prod_{j\in C_l:\,g_j=1}f_1^j(z_j)\prod_{j\in C_l:\,g_j=0}f_0^j(z_j),\qquad V_l(s)=\frac{\sum_{|g|=s}P(z_{C_l}\mid g)\,P_l(g)}{\sum_{g}P(z_{C_l}\mid g)\,P_l(g)}\quad(s=0,1,\dots),$$

where the sums run over $g\in\{0,1\}^{C_l}$ and $V_l(s)=0$ when the denominator is $0$. Then the [replicability local fdr](at-least-k-of-m-replicability-local-fdr.md) for the prior $\pi$ is

$$\mathrm{fdr}_k(z)=\sum_{s=0}^{k-1}\ \sum_{t_1+\dots+t_M=s}\ \prod_{l=1}^MV_l(t_l),$$

where the inner sum runs over the integers $t_1,\dots,t_M\ge0$ with sum $s$.

## Remarks

Suppose that, for every $l$, $P_l$ is a probability on $\{0,1\}^{C_l}$ and the denominator of $V_l$ is positive. Then $V_l(s)$ is the posterior probability, given the z-scores of the cluster, that the gene is non-null in exactly $s$ studies of $C_l$. The formula says that $\mathrm{fdr}_k(z)$ is the mass below $k$ of the convolution of these $M$ distributions.

For $k,M\ge1$ and given numbers $V_l(s)$ with $s<k$, adding one cluster at a time and keeping the entries below $k$ takes $O(k^2)$ arithmetic operations for each cluster, so $O(k^2M)$ for the gene. The sums over configurations run over the $2^{|C_l|}$ configurations of one cluster instead of all $2^m$. This is not part of the formal statement.

## Sources

- D. Amar, R. Shamir, D. Yekutieli, "Extracting replicable associations across multiple studies: empirical Bayes algorithms for controlling the false discovery rate", *PLOS Computational Biology* 13 (2017), e1005700, <https://doi.org/10.1371/journal.pcbi.1005700>; preprint "Extracting replicable associations across multiple studies: algorithms for controlling the false discovery rate", arXiv:1609.01118 (2016), Results: "An algorithm for combining study clusters". <https://doi.org/10.48550/arXiv.1609.01118>
