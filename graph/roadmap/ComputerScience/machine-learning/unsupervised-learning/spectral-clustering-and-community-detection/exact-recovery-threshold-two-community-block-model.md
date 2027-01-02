# Exact recovery threshold for the two-community stochastic block model

For the symmetric two-community stochastic block model with logarithmic degrees, exact recovery is possible when $(\sqrt a-\sqrt b)^2>2$ and impossible when $(\sqrt a-\sqrt b)^2<2$; at equality it is impossible for $b=0$ and possible for $b>0$.

**Theorem (Abbe–Bandeira–Hall; Mossel–Neeman–Sly).** Let $n$ be even and let $G\sim\mathrm{SBM}(n,p,q)$ be a random graph on $n$ vertices split uniformly at random into two communities of size $n/2$, where vertex pairs are joined independently with probability $p=a\log n/n$ within a community and $q=b\log n/n$ across, with constants $a>b\ge0$. Say exact recovery is solvable if some estimator outputs the true partition (up to swapping the labels) with probability tending to one. Then:

1. if $(\sqrt a-\sqrt b)^2>2$, exact recovery is solvable, and the maximum likelihood estimator (minimum bisection) achieves it;
2. if $(\sqrt a-\sqrt b)^2<2$, exact recovery is not solvable: every estimator fails with probability bounded away from zero (indeed tending to one).

Equivalently, the threshold is $\frac{a+b}{2}-\sqrt{ab}=1$.

**At the threshold.** If $(\sqrt a-\sqrt b)^2=2$, the answer depends on $b$. For $b=0$, that is, $a=2$, exact recovery is not solvable, so for $b=0$ it is solvable exactly when $(\sqrt a-\sqrt b)^2>2$. For $b>0$ it is solvable, again by the minimum bisection. Both proofs are in the Expansion.

## Expansion

Upper bound: the maximum likelihood estimator is the minimum bisection, and it fails only if some balanced partition at distance $m\ge1$ swaps from the truth has at most as many cross edges; bound this probability for each $m$ by a sharp Chernoff estimate for the difference of two sums of Bernoulli variables and take a union bound over all balanced alternatives, which converges when $(\sqrt a-\sqrt b)^2>2$ (the dominant term is $m=1$: each of the order $n^2$ single swaps succeeds with probability at most $n^{-(\sqrt a-\sqrt b)^2+o(1)}$, giving total $n^{2-(\sqrt a-\sqrt b)^2+o(1)}\to0$). Lower bound: below the threshold, with high probability each community contains vertices with more neighbors in the other community than in their own (with isolated vertices handled separately when $b=0$); swapping one such vertex from each side gives a partition at least as likely as the truth, so no estimator succeeds with probability tending to one.

Equality with $b=0$, $a=2$: each community is an Erdős–Rényi graph on $n/2$ vertices with edge probability $2\log n/n$. The number of its isolated vertices is asymptotically Poisson with mean $\frac12$, independently for the two communities. So with probability bounded away from zero both communities have an isolated vertex. Swapping two such vertices gives a partition with the same likelihood, so on this event every estimator fails with conditional probability at least $\frac12$.

Equality with $b>0$: consider the partitions that arise from the truth by swapping $m$ vertices of each community, where $1\le m\le n/4$ (larger $m$ are the same after exchanging the labels). There are at most $n^{2m}/(4^mm!^2)$ of them. Such a swap changes the status of $mn(1-\frac{2m}n)$ pairs within the communities and of as many pairs across, so by the Chernoff bound the new partition has at most as many cross edges as the truth with probability at most $n^{-2m(1-2m/n)}$. So the expected number of those that are at least as good as the truth is at most $n^{4m^2/n}/(4^mm!^2)$, and the sum of these bounds over $m>m_0$ tends to $0$ as $m_0\to\infty$, uniformly in large $n$. For each fixed $m$ the bound improves by a factor $O(1/\sqrt{m\log n})$: under the tilted law the difference of the two edge counts has a variance of order $m\log n$, because $b>0$, so no single value has a larger probability than this, and the weights of the values decrease geometrically. So the expected number of all partitions that are at least as good as the truth tends to $0$, and the minimum bisection is the truth with probability tending to one. For $b=0$ this factor is missing.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Sources

- E. Abbe, A. S. Bandeira and G. Hall, *Exact recovery in the stochastic block model*, IEEE Transactions on Information Theory 62(1) (2016), main threshold theorems. <https://doi.org/10.1109/TIT.2015.2490670>
- E. Mossel, J. Neeman and A. Sly, *Consistency thresholds for the planted bisection model*, Electronic Journal of Probability 21 (2016), threshold theorems. <https://doi.org/10.1214/16-EJP4185>
