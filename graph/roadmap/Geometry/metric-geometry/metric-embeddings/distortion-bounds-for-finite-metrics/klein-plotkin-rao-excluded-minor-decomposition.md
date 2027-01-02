# Klein–Plotkin–Rao decomposition of minor-free graphs

A graph with no K_{r,r} minor can be cut, at capacity cost proportional to r times its total capacity-weighted length divided by Delta, into pieces of weak diameter O(r^2 Delta); consequently its uniform multicommodity flow–cut gap is O(r^3).

**Theorem (Klein, Plotkin and Rao, 1993).** There are absolute constants $C_1, C_2, C_3$ such that the following holds. Let $r \ge 2$ be an integer and let $G = (V, E)$ be a finite connected graph with no minor isomorphic to $K_{r,r}$ (minors arise by deleting edges and vertices and contracting edges). Let $\ell : E \to [0, \infty)$ be edge lengths, $d_\ell$ the induced weighted shortest-path distance on $V$, $\mathrm{cap} : E \to [0, \infty)$ capacities, $W = \sum_{e \in E} \mathrm{cap}(e)\, \ell(e)$, and $\Delta > 0$. Then there is a set $F \subseteq E$ of edges whose total capacity satisfies

$$
\sum_{e \in F} \mathrm{cap}(e) \le C_1\, \frac{r\, W}{\Delta},
$$

such that every connected component $K$ of $(V, E \setminus F)$ has *weak diameter* at most $C_2 r^2 \Delta$: $d_\ell(u, v) \le C_2 r^2 \Delta$ for all $u, v \in K$, distances being measured in $G$. A polynomial-time algorithm, run on an arbitrary graph, outputs either such a set $F$ or a $K_{r,r}$ minor. Note that the left side is the capacity of the cut edges, not their capacity times length; the right side scales correctly, since multiplying all lengths and $\Delta$ by the same factor leaves it unchanged.

Consequently, for the uniform multicommodity flow problem on such a graph with $|V| \ge 2$ (one commodity with unit demand for every unordered pair of distinct vertices, edge capacities $\mathrm{cap}$), the maximum concurrent flow value $\lambda^*$ and the minimum ratio cut $\Phi^* = \min_{\emptyset \ne S \subsetneq V} \mathrm{cap}(E(S, V \setminus S)) / (|S|\, |V \setminus S|)$ satisfy $\lambda^* \le \Phi^* \le C_3 r^3 \lambda^*$.

## Expansion

*Chopping.* First delete the edges longer than $\Delta$; they cost at most $W/\Delta$, since $\sum_{\ell(e) > \Delta} \mathrm{cap}(e) \le \sum_e \mathrm{cap}(e)\, \ell(e)/\Delta$. The slabs below look only at the labels of vertices and miss long edges: if all edges of $K_5$, which has no $K_{3,3}$ minor, have the same length $\Lambda$ much larger than $\Delta$, each round separates only the chosen root from the rest, and after three rounds two vertices at distance $\Lambda$ are still together. Then perform $r$ rounds on what remains. In each round, in every current piece choose a root and compute weighted distances from it inside the piece; choose an offset $a \in [0, \Delta)$ and delete the edges whose endpoints have labels in different slabs $[a + j\Delta, a + (j + 1)\Delta)$, $j \in \mathbb{Z}$. An edge $e$ with labels differing by at most $\ell(e)$ is deleted for a set of offsets of measure at most $\min(\ell(e), \Delta)$, so for a uniformly random offset the expected deleted capacity in one round is at most $W/\Delta$, and some offset achieves at most the average; over $r$ rounds the deleted capacity is at most $rW/\Delta$, so altogether at most $(r + 1)W/\Delta$. Zero-length edges are never deleted, and edges of zero capacity cost nothing.

*Weak diameter.* If after the $r$ rounds some component contained two vertices at $G$-distance more than $C_2 r^2 \Delta$, then from the nested slabs of the successive rounds and shortest paths joining far-apart vertices Klein, Plotkin and Rao extract $r$ disjoint connected branch sets on one side and $r$ on the other, each of the first adjacent to each of the second, i.e. a $K_{r,r}$ minor. They work with unit lengths and replace an edge of integral length by a path; the same argument works for real lengths as long as no edge is longer than a slab is wide. *Flow–cut gap.* By linear programming duality, $\lambda^* = \min_\ell W(\ell) / \sum_{\{u,v\}} d_\ell(u, v)$ over nonnegative lengths for which the sum of all pair distances is positive. Take an optimal $\ell$, let $n = |V|$ and let $\mu$ be the average pairwise distance, so that $W = \lambda^* \mu \binom{n}{2}$, and apply the decomposition with $\Delta = \mu/(4 C_2 r^2)$; the components then have weak diameter at most $\mu/4$. If every component has at most $n/2$ vertices, group the components into two sides with at least $n/4$ vertices each; the cut between them costs at most $C_1 r W/\Delta$, so its ratio is $O(r^3) \lambda^*$. If a component $A$ has more than $n/2$ vertices, put $h(v) = d_\ell(v, A)$. From $d_\ell(u, v) \le h(u) + h(v) + \mu/4$, summed over all pairs, one gets $\sum_v h(v) \ge 3n\mu/8$, hence $\sum_{\{u,v\}} |h(u) - h(v)| \ge |A| \sum_v h(v) \ge 3n^2\mu/16$, while $\sum_{uv \in E} \mathrm{cap}(uv)\, |h(u) - h(v)| \le W$; averaging over the thresholds of $h$, one of the cuts $\{h \le \tau\}$ has ratio $O(1) \lambda^*$. (In this case the pieces may separate most of the pair distance and still only few pairs, as in a star whose length sits on one pendant edge, so grouping alone would not do.) The inequality $\lambda^* \le \Phi^*$ holds in every graph.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph minors and the extraction of a $K_{r,r}$ minor from layered shortest-path decompositions
- Weighted shortest-path layering with random or averaged offsets, and the per-edge cutting probability
- Linear programming duality between maximum concurrent flow and minimum length-weighted metrics
- Rounding a decomposition into a ratio cut for uniform demands

## Depends on

- [Leighton–Rao multicommodity flow–cut gap theorem](../../../../GraphTheory/matchings-and-flows/network-flows/t-joins-dijoins-and-network-flows/leighton-rao-multicommodity-flow-cut-gap.md)
- [Graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Leighton–Rao multicommodity flow–cut gap theorem](../../../../GraphTheory/matchings-and-flows/network-flows/t-joins-dijoins-and-network-flows/leighton-rao-multicommodity-flow-cut-gap.md)
- [Graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Sources

- P. Klein, S. A. Plotkin and S. Rao, "Excluded minors, network decomposition, and multicommodity flow", *Proceedings of the 25th ACM Symposium on Theory of Computing* (STOC 1993), 682–690, [https://doi.org/10.1145/167088.167261](https://doi.org/10.1145/167088.167261) (main decomposition lemma and the uniform-demand flow–cut theorem, stated in the abstract).
