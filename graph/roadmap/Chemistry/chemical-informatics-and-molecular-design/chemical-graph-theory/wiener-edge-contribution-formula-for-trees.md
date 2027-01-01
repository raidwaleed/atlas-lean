# Wiener's edge-contribution formula for trees

The Wiener index of a finite tree, the sum of all pairwise distances, equals the sum over its edges of the product of the numbers of vertices on the two sides of the edge.

Let $T=(V,E)$ be a finite tree with $n=|V|\ge1$ vertices, and let $d(u,v)$ be the number of edges on the unique path from $u$ to $v$. The Wiener index is

$$W(T)=\sum_{\{u,v\}\subseteq V,\ u\ne v} d(u,v),$$

the sum over unordered pairs of distinct vertices. For an edge $e\in E$ let $T-e$ be the forest obtained by deleting $e$ and keeping every vertex, and write $n_1(e)$ and $n_2(e)$ for the numbers of vertices of the components of $T-e$ that contain the one and the other end of $e$ (the order of the two is irrelevant). Then

$$W(T)=\sum_{e\in E} n_1(e)\,n_2(e).$$

For $n=1$ both sides are $0$ (no pairs, no edges).

See [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/spanning-trees-steiner-trees-and-network-design/wiener-connectors/minimum-wiener-connector-wiener-index.md) for the Wiener index; here $S$ is the set of all vertices.

## Remarks

The source's claims beyond the statement above. For an edge $e\in E$ the forest $T-e$ has exactly two components, one with each end of $e$, so $n_2(e)=n-n_1(e)$. Each summand satisfies $1\le n_1(e)\le n-1$, so every edge contributes at least $n-1$.

Wiener introduced the path number of a paraffin's carbon skeleton (a tree, hydrogens suppressed) to correlate boiling points, and computed it bond by bond in exactly this way. For graphs with cycles the formula fails; its generalizations are the [Szeged index](szeged-index.md) and the [cut method for partial cubes](cut-method-for-wiener-index-of-partial-cubes.md).

## Proof sketch

Write $W(T)=\sum_{\{u,v\}}\sum_{e\in E}[e\in P_{uv}]$ where $P_{uv}$ is the edge set of the unique $u$–$v$ path, and exchange the sums. An edge $e$ lies on $P_{uv}$ exactly when $u$ and $v$ lie in different components of $T-e$: if they were in the same component, that component contains a $u$–$v$ path avoiding $e$, which by uniqueness is $P_{uv}$; conversely, if they lie in different components every $u$–$v$ path uses $e$. Hence edge $e$ is counted by exactly $n_1(e)n_2(e)$ pairs.

## Sources

- Harry Wiener, *Structural Determination of Paraffin Boiling Points*, Journal of the American Chemical Society 69(1) (1947) 17–20. <https://doi.org/10.1021/ja01193a005>
- Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak Mathematical Journal 26(2) (1976) 283–296. <https://doi.org/10.21136/cmj.1976.101401>
