# Replicability local fdr for independent studies

Let $m,k\ge0$ be integers. For each study $j=1,\dots,m$ let $\pi_0^j\in[0,1]$, $f_0^j$ and $f_1^j$ be the null proportion, the null density and the non-null density of a [two-groups model](../../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/two-groups-model.md), with mixture density $f^j=\pi_0^jf_0^j+(1-\pi_0^j)f_1^j$. Let $z\in\mathbb R^m$ be such that $f^j(z_j)\ne0$ for every $j$, and let the prior on the configurations $h\in\{0,1\}^m$ factorize over the studies:

$$\pi(h)=\prod_{j:\,h_j=1}(1-\pi_0^j)\prod_{j:\,h_j=0}\pi_0^j.$$

Then the [replicability local fdr](at-least-k-of-m-replicability-local-fdr.md) for this prior is

$$\mathrm{fdr}_k(z)=\sum_{|h|<k}\ \prod_{j:\,h_j=1}\frac{(1-\pi_0^j)f_1^j(z_j)}{f^j(z_j)}\prod_{j:\,h_j=0}\frac{\pi_0^jf_0^j(z_j)}{f^j(z_j)},$$

where $|h|=\sum_jh_j$. Moreover, with the [local false discovery rates](../../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/local-fdr.md) $\mathrm{fdr}^j(z_j)=\pi_0^jf_0^j(z_j)/f^j(z_j)$ of the studies and $p_j=1-\mathrm{fdr}^j(z_j)$,

$$\mathrm{fdr}_k(z)=\sum_{s=0}^{k-1}\pi_p(s),$$

where $\pi_p$ is the [Poisson-binomial mass function](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/poisson-binomial-pmf.md) of the vector $p=(p_1,\dots,p_m)$.

## Remarks

Here $p_j\in[0,1]$ is the posterior probability that the gene is non-null in study $j$, so $\mathrm{fdr}_k(z)$ is the probability that fewer than $k$ of $m$ independent trials with success probabilities $p_1,\dots,p_m$ succeed.

The numbers $\pi_p(s)$ can be computed by adding one study at a time. Put $U_0(0)=1$, $U_0(s)=0$ for $s\ge1$, $U_j(-1)=0$ and

$$U_j(s)=(1-p_j)\,U_{j-1}(s)+p_j\,U_{j-1}(s-1)\qquad(1\le j\le m,\ s\ge0);$$

then $U_m(s)=\pi_p(s)$. This is the [recurrence for the Poisson-binomial mass function](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/poisson-binomial-pmf-cons-succ.md). For $k,m\ge1$ only the entries with $s<k$ are needed, so once $p$ is known the value $\mathrm{fdr}_k(z)$ takes $O(mk)$ arithmetic operations, and $n$ genes take $O(nmk)$. This is not part of the formal statement.

## Sources

- D. Amar, R. Shamir, D. Yekutieli, "Extracting replicable associations across multiple studies: empirical Bayes algorithms for controlling the false discovery rate", *PLOS Computational Biology* 13 (2017), e1005700, <https://doi.org/10.1371/journal.pcbi.1005700>; preprint "Extracting replicable associations across multiple studies: algorithms for controlling the false discovery rate", arXiv:1609.01118 (2016), Results: "An $O(mnk)$ algorithm under independence assumption" (lemma and proposition). <https://doi.org/10.48550/arXiv.1609.01118>
