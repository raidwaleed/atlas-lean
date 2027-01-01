# At-least-$k$-of-$m$ replicability local fdr

Let $m,k\ge0$ be integers. For each study $j=1,\dots,m$ let $f_0^j$ and $f_1^j$ be the null and the non-null density of a [two-groups model](../../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/two-groups-model.md), let $z=(z_1,\dots,z_m)\in\mathbb R^m$ be the z-scores of one gene, and let $\pi$ be a real function on the configurations $h=(h_1,\dots,h_m)\in\{0,1\}^m$, where $h_j=1$ means that the gene is non-null in study $j$. Write $|h|=\sum_jh_j$ and

$$P(z\mid h)=\prod_{j:\,h_j=1}f_1^j(z_j)\prod_{j:\,h_j=0}f_0^j(z_j).$$

The replicability local fdr of the gene is

$$\mathrm{fdr}_k(z)=\begin{cases}\dfrac{\sum_{|h|<k}P(z\mid h)\,\pi(h)}{\sum_{h}P(z\mid h)\,\pi(h)}&\text{if the denominator is not }0,\\[2ex]0&\text{otherwise,}\end{cases}$$

where the denominator runs over all configurations $h\in\{0,1\}^m$. The null proportions of the two-groups models do not enter.

See [Replicability local fdr for independent studies](replicability-local-fdr-for-independent-studies.md) and [Replicability local fdr for independent study clusters](replicability-local-fdr-for-independent-study-clusters.md) for two kinds of product priors $\pi$, and [Upper bound on replicability local fdr under truncated configuration priors](upper-bound-on-replicability-local-fdr-under-truncated-configuration-priors.md) for a prior that is known on some configurations only.

## Remarks

Suppose that $\pi$ is a probability on $\{0,1\}^m$, that the configuration $H$ of the gene has law $\pi$, and that, given $H=h$, the z-scores $Z_1,\dots,Z_m$ are independent, $Z_j$ with density $f_{h_j}^j$. Then $\mathrm{fdr}_k(Z)$ is a version of the conditional probability $P(|H|<k\mid Z)$. Calling the gene *replicated* when it is non-null in at least $k$ studies, this is the posterior probability that it is not replicated. Consequently, if $\alpha$ is a real number for which the event $\{\mathrm{fdr}_k(Z)\le\alpha\}$ has positive probability, then $P\bigl(|H|<k\mid\mathrm{fdr}_k(Z)\le\alpha\bigr)\le\alpha$: among the genes selected by this threshold, the Bayes false discovery rate for replication is at most $\alpha$. This is not part of the definition.

For independent study clusters, a cluster prior can be fitted separately by expectation–maximization over the configurations of that cluster. For a multiple-gene decision, suppose the local probabilities used are the posterior probabilities of non-replication conditional on all data used for selection. Then for any nonempty finite selected set the posterior expected fraction of false replication calls is the average of those probabilities, by linearity of conditional expectation. For a finite set of candidate genes, sorting them by increasing probability and retaining a nonempty prefix with running average at most a given number $\alpha$ therefore controls that posterior fraction at level $\alpha$; make no calls if no such prefix exists. This is not part of the definition.

## Sources

- D. Amar, R. Shamir, D. Yekutieli, "Extracting replicable associations across multiple studies: empirical Bayes algorithms for controlling the false discovery rate", *PLOS Computational Biology* 13 (2017), e1005700, <https://doi.org/10.1371/journal.pcbi.1005700>; preprint "Extracting replicable associations across multiple studies: algorithms for controlling the false discovery rate", arXiv:1609.01118 (2016), Results: "Preliminaries and notations", "An $O(mnk)$ algorithm under independence assumption" (lemma and proposition) and "An algorithm for combining study clusters". <https://doi.org/10.48550/arXiv.1609.01118>
