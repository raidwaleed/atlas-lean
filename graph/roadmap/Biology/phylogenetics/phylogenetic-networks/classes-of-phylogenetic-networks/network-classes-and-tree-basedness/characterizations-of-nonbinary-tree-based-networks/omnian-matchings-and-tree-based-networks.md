# Omnian matchings and tree-based networks

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). An *omnian* is a non-leaf vertex all of whose children are reticulations. $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point; the subdivided $T$ is a *support tree*. Let $\mathcal B_N$ be the bipartite graph on omnians $O$ and reticulations $R$ with an edge for each arc from an omnian to a reticulation.

**Theorem (omnian matchings).** $N$ is tree-based if and only if $\mathcal B_N$ has a matching of size $|O|$. If $\mathcal B_N$ has no maximal path starting and ending at omnians then $N$ is tree-based, and for binary $N$ this is equivalent. The binary characterization by matchings that cover all reticulations in the tree-vertex/reticulation graph does not extend to nonbinary networks.

## Depends on

None.

## Proof depends on

None.

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 3 "Characterisations and metrics", subsections "Bipartite graphs and tree-based characterisations" and "Generalising tree-based characterisations", <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
