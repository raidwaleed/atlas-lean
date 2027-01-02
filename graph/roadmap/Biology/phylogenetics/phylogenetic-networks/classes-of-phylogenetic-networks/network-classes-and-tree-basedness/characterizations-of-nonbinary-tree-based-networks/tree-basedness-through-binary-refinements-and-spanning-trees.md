# Tree-basedness through binary refinements and spanning trees

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point; the subdivided $T$ is a *support tree*.

**Lemma.** $N$ is tree-based if and only if some binary refinement of $N$ is tree-based, if and only if $N$ has a rooted spanning tree with the same root whose leaves all lie in $X$. (A tree-based network may also have binary refinements that are not tree-based.)

## Depends on

None.

## Proof depends on

None.

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 2.1 "Tree-based networks" (the equivalence lemma), <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
