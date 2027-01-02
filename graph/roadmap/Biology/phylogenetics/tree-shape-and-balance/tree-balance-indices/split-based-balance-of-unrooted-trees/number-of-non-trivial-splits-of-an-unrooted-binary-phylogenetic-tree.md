# Number of non-trivial splits of an unrooted binary phylogenetic tree

Let $X$ be a finite set of $n$ taxa, and let $T$ be an unrooted binary phylogenetic tree on $X$: a finite tree whose vertices of degree one are labelled bijectively by $X$ and whose other vertices have degree three. A *non-trivial split* of $T$ is an unordered pair $\{A, X \setminus A\}$, where $A$ and $X \setminus A$ are the sets of taxa on the two sides of an edge of $T$ and both have at least two elements.

**Theorem.** The tree $T$ has exactly $\max(n-3, 0)$ non-trivial splits.

See [Extremes of split-size functionals of unrooted phylogenetic trees](caterpillars-maximize-increasing-split-functionals.md) for the sizes of these splits.

## Proof sketch

There is no such tree for $n \le 1$. For $n = 2$ the tree is a single edge, which gives no non-trivial split. Let $n \ge 3$. Counting degrees, the tree has $n-2$ vertices of degree three and $2n-3$ edges, and $n$ of these edges end at a taxon. Each of the other $n-3$ edges joins two vertices of degree three and has at least two taxa on each side. Two different edges give different splits, since a vertex on the path between them has a third edge, which leads to a further taxon.

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Definition 1 (for $n \ge 6$), <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.
