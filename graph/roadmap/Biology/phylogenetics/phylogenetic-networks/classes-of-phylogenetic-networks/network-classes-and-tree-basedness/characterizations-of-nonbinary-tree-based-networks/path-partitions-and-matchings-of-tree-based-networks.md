# Path partitions and matchings of tree-based networks

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point; the subdivided $T$ is a *support tree*. For a digraph $D=(V,A)$ let $\mathcal G_D$ be its bipartite representation, with two copies $V_1,V_2$ of $V$ and an edge $\{u,v\}$ for each arc $(u,v)\in A$.

**Theorem (path partitions).** For a phylogenetic network $N=(V,A)$ on $X$ the following are equivalent:

1. $N$ is tree-based;
2. $N$ has an antichain $A'\subseteq V$ and a partition of $V$ into $|A'|$ chains, each forming a path of $N$ that ends at a leaf;
3. for every $U\subseteq V$ there are vertex-disjoint paths ending at leaves such that each element of $U$ lies on exactly one of them;
4. $V$ can be partitioned into vertex-disjoint paths each ending at a leaf;
5. $\mathcal G_N$ has a matching of size $|V|-|X|$.

## Depends on

None.

## Proof depends on

- [Tree-basedness through binary refinements and spanning trees](tree-basedness-through-binary-refinements-and-spanning-trees.md)

## Expansion

A support tree assigns to each non-leaf vertex one outgoing tree arc to follow, so following these arcs partitions $V$ into paths ending at leaves; conversely such a path partition, with each path's first vertex attached by its incoming arc, is a spanning tree with leaves in $X$. A matching in $\mathcal G_N$ picks for each vertex at most one successor and one predecessor, and has size $|V|-|X|$ exactly when every non-leaf vertex has a successor, i.e. a path partition.

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 3 "Characterisations and metrics", subsections "Bipartite graphs and tree-based characterisations" and "Generalising tree-based characterisations", <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
