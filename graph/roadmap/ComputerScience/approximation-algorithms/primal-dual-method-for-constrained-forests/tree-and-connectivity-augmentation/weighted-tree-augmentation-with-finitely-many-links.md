# Weighted tree augmentation with a finite set of links

An instance of the [weighted tree augmentation problem](weighted-tree-augmentation.md) with a finite set of links consists of a spanning tree $G=(V,E)$, that is, a tree with vertex set $V$, a finite set $L$ of *links*, which are unordered pairs of distinct vertices, and weights $w:L \to \mathbb{R}_{> 0}$. The definitions below need less: they make sense for every simple graph $G$ and all weights $w:L \to \mathbb{R}$.

For a link $\ell=uv$ let $P_\ell \subseteq E$ be the set of the edges of the paths from $u$ to $v$ in $G$; in a tree this is the edge set of the unique $u$-$v$ path. The link $\ell$ *covers* the edges in $P_\ell$. A set $F \subseteq L$ is *feasible* if $\bigcup_{\ell \in F}P_\ell=E$. It is *optimal* if it is feasible and $w(F) \le w(F')$ for every feasible $F' \subseteq L$, where $w(F)=\sum_{\ell \in F}w(\ell)$. The task is to find an optimal set, that is, a feasible set whose weight is

$$
\min\Big\{w(F) : F \subseteq L,\ \bigcup_{\ell \in F}P_\ell=E\Big\}.
$$

If no feasible set exists, no set is optimal.

## Remarks

The source's claims beyond the statement above.

If a feasible set exists, an optimal set exists and attains this minimum: there are finitely many feasible sets, since $L$ is finite.

For the spanning tree $G$, equivalently, $F$ is a minimum-weight set such that the multigraph $(V, E \uplus F)$ of the tree edges and the links of $F$ is 2-edge-connected: see [Weighted tree augmentation and 2-edge-connectivity](weighted-tree-augmentation-and-two-edge-connectivity.md).

The page [Weighted tree augmentation problem (WTAP)](weighted-tree-augmentation.md) does not ask that $L$ is finite. It also has the unweighted case and the cut LP.

## Sources

- Greg N. Frederickson, Joseph JaJa, "Approximation Algorithms for Several Graph Augmentation Problems", SIAM Journal on Computing (1981).
- Vera Traub, Rico Zenklusen, "A Better-Than-2 Approximation for Weighted Tree Augmentation", FOCS (2021), arXiv:2104.07114.
