# The chromatic index is a lower bound for the list chromatic index

Let $M$ be a loopless [multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) with finitely many edges, and let $k \ge 0$ be an integer. Suppose that $M$ is $k$-list-edge-colorable: for every assignment of a finite list $S_e$ of at least $k$ colors to each edge $e$, there is a proper edge coloring $c$ with $c(e) \in S_e$ for every $e$. Then the [chromatic index](../multigraph-chromatic-index.md) of $M$ satisfies $\chi'(M) \leq k$.

Equivalently, since the [list chromatic index](../exists-list-chromatic-index.md) $\chi'_\ell(M)$ is the least such $k$, every loopless multigraph $M$ with finitely many edges satisfies

$$
\chi'(M) \leq \chi'_\ell(M).
$$

## Proof sketch

Give every edge the same list of $k$ colors. A proper coloring from these lists is an ordinary proper edge coloring with at most $k$ colors; see [List-colorable graphs are colorable](../../../list-colorings-and-choosability/list-coloring/colorable.md) for the same step for simple graphs. This also covers the empty edge set: the empty coloring needs no colors.

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, p. 1 (definitions and the inequality).
- A. Blumenthal, On Galvin's Theorem and Stable Matchings, Auburn University thesis, 2016, §1.1 (edge coloring as line graph coloring and the common-list argument).
