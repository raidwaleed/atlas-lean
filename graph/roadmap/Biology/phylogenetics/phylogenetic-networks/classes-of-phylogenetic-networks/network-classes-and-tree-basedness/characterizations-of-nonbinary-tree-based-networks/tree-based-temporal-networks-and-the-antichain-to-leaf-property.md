# Tree-based temporal networks and the antichain-to-leaf property

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point; the subdivided $T$ is a *support tree*. $N$ is *temporal* if some $\lambda:V\to\mathbb R$ increases strictly along tree arcs and is constant along reticulation arcs. $N$ has the *antichain-to-leaf property* if every antichain of $k$ vertices is joined to leaves by $k$ vertex-disjoint paths.

**Theorem (temporal networks).** A temporal phylogenetic network is tree-based if and only if it satisfies the antichain-to-leaf property. For general networks this property is necessary but not sufficient.

## Depends on

None.

## Proof depends on

- [Distinct representatives of a family of finite sets](../../../../../../GraphTheory/matchings-and-flows/hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md)

## Expansion

For temporal networks the proof inducts on vertices: children of the root are tree vertices or leaves, the earliest layer is contracted into the root, and Hall's theorem applied to omnians in that layer extends a support tree of the contracted network. Nonbinary temporal networks need not have temporal binary refinements, so the binary result cannot be invoked directly.

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 3 "Characterisations and metrics", subsection "Characterising temporal tree-based networks", <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
