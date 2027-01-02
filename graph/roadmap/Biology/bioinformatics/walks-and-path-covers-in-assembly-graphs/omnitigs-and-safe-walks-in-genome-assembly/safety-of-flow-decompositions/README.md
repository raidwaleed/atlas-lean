# Safety of flow decompositions

RNA transcript assembly reconstructs transcripts and their abundances by decomposing the flow on a splice graph, a [flow graph](../is-flow-graph.md), into weighted source-to-sink paths. A path $P$ is [$w$-safe](../is-wsafe.md) if in every [flow decomposition](../flow-decomposition.md) the paths that contain it have total weight at least $w$, and [safe](../is-safe-3.md) if this holds for some $w>0$. Safety is defined by a quantifier over all decompositions, but it is a local quantity: for a path $P$ with at least two vertices and its [excess flow](../excess-flow.md) $f_P$, and for $w>0$, the path $P$ is [$w$-safe if and only if $f_P\ge w$](../is-wsafe-iff.md), and it is [safe if and only if $f_P>0$](../is-safe-iff.md).

- [Linear-scan enumeration of maximal safe flow paths](linear-scan-enumeration-of-maximal-safe-flow-paths.md)

## Idea

Let $P$ have at least two vertices and let $w>0$. At worst, all flow on edges that leave $P$ at internal vertices could have entered $P$ through its first edge. Whatever exceeds this maximum leakage must traverse all of $P$, so $P$ is $f_P$-safe. Conversely, if $f_P<w$, take any decomposition carrying more than $\max(f_P,0)$ weight along all of $P$. Some decomposition path enters $P$ after its first edge and leaves before its last edge, and it can be swapped with a path that traverses $P$: one new path enters at the first edge and leaves at the internal exit, the other enters at the internal entry and leaves at the last edge. Each swap reduces the weight on $P$ while preserving every edge flow, until only $f_P$ (or $0$) remains. The update rules for [prepending](../excess-flow-cons.md) and [appending](../excess-flow-append.md) an edge to a path with at least two vertices follow directly from the two summation forms of $f_P$.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372 (2022), Section 2 (preliminaries), Section 3 (Definition 1, Theorem 1, Lemma 1), <https://doi.org/10.48550/arXiv.2201.10372>.
