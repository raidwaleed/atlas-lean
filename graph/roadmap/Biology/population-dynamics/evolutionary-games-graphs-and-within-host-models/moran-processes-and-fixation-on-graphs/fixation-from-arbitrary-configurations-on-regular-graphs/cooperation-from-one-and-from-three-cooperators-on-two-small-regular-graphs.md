# Cooperation from one and from three cooperators on two small regular graphs

For $m \in \{2, 3\}$, let $H_m$ be the graph whose vertices are the cells of a grid with $m$ rows and three columns, in which two distinct cells are adjacent when they lie in the same row or in the same column. So $H_2$ is the triangular prism, and $H_3$ is the $3 \times 3$ rook's graph.

Consider the donation game with $b > c > 0$ under [death–birth updating](../weak-selection-for-cooperation-from-any-configur/db-game-matrix.md) with selection intensity $w$, and let $\rho_S(w)$ be the [probability that cooperators take over](../evolutionary-dynamics-on-graphs/fixation-prob-from.md) from the set $S$ of cooperators.

1. The prism $H_2$ is connected and $3$-regular. For no $b > c > 0$ and no vertex $x$ is $\rho_{\{x\}}(w) > 1/6$ for all sufficiently small $w > 0$. If $S$ is the first row and $b/c > 12$, then $\rho_S(w) > 3/6$ for all sufficiently small $w > 0$.
2. The rook's graph $H_3$ is connected and $4$-regular. If $b/c > 28$, then for every vertex $x$, $\rho_{\{x\}}(w) > 1/9$ for all sufficiently small $w > 0$. If $S$ consists of the third cell of the first row, the second cell of the second row and the first cell of the third row, then for no $b > c > 0$ is $\rho_S(w) > 3/9$ for all sufficiently small $w > 0$.

See [Weak selection for cooperation from any configuration on regular graphs](weak-selection-for-cooperation-from-any-configuration-on-regular-graphs.md) for the general criterion.

## Remarks

So on small graphs the placement and the number of cooperators matter: on $H_2$ no single cooperator is favoured, but the first row is for $b/c > 12$; on $H_3$ every single cooperator is favoured for $b/c > 28$, but the three cells of item 2 are not for any $b > c > 0$. The first row of $H_3$ also has three cells, and its critical ratio is $44/3$, while that of the three cells of item 2 is $\infty$.

## Proof sketch

The general criterion compares $b/c$ with the critical ratio of $S$. On $H_2$ a single cooperator has critical ratio $\infty$, since $6 \le 2 \cdot 3$, and the first row has critical ratio $12$. On $H_3$ a single cooperator has critical ratio $7/(9/4 - 2) = 28$, and the three cells of item 2 have critical ratio $\infty$.

## Sources

- Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs", *Scientific Reports* 6 (2016), 39181, Results, *Strategic placement of cooperators in (small) social networks*, and Fig. 2(b) (the rook's graph). <https://doi.org/10.1038/srep39181> (PMC5177945)
