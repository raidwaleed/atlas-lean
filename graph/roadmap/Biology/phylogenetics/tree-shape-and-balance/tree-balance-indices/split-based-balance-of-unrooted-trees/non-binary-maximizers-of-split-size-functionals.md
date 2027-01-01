# Non-binary maximizers of split-size functionals

Let $n\ge6$ and $m=\lfloor n/2\rfloor$, and let $f$ be non-negative and non-decreasing on $\{2,\ldots,m\}$ with $f(2)=0$. Let $\Phi_f$ be the split-size functional of [Extremes of split-size functionals of unrooted phylogenetic trees](caterpillars-maximize-increasing-split-functionals.md) on the unrooted phylogenetic trees on a set $X$ of $n$ taxa; caterpillars are defined there too.

**Theorem.** Some unrooted phylogenetic tree on $X$ that is not binary has the same value of $\Phi_f$ as a caterpillar on $X$, and this value is the maximum of $\Phi_f$ over all unrooted phylogenetic trees on $X$. Contracting the two edges of a caterpillar that cut off two taxa each gives such a tree.

## Proof sketch

This is derived here; the source is cited for the functional only. Take a caterpillar on $X$. Since $n\ge6$, the two edges that cut off two taxa each are different, and each of them gives a split of size $2$. Contracting both removes these two splits and no other, and it gives a tree with two inner vertices of degree four, which is not binary. Since $f(2)=0$, the value of $\Phi_f$ does not change. It is the maximum, since $f$ is non-decreasing and caterpillars have the maximal value.

## Depends on

- [Extremes of split-size functionals of unrooted phylogenetic trees](caterpillars-maximize-increasing-split-functionals.md)

## Proof depends on

- [Extremes of split-size functionals of unrooted phylogenetic trees](caterpillars-maximize-increasing-split-functionals.md)

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Section 2 (the trees, their splits and the functional), <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.
