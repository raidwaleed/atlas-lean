# The chromatic number of a Cartesian product of two graphs

Let $G$ and $H$ be simple graphs, finite or infinite, each with at least one vertex. Their *Cartesian product* $G \mathbin{\square} H$ has the pairs $(g, h)$ of a vertex $g$ of $G$ and a vertex $h$ of $H$ as its vertices. Two vertices $(g, h)$ and $(g', h')$ are adjacent when $g = g'$ and $h$ is adjacent to $h'$ in $H$, or $h = h'$ and $g$ is adjacent to $g'$ in $G$. The chromatic number $\chi$ of a graph is the least integer $k \ge 0$ for which the graph has a [proper colouring](../graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md) with $k$ colours, and $\infty$ if there is no such integer. Then

$$
\chi(G \mathbin{\square} H) = \max(\chi(G), \chi(H)).
$$

## Expansion

Choose a vertex $h_0$ of $H$. A proper colouring of $G \mathbin{\square} H$ gives a proper colouring of $G$ with the same colours, by the colour of $(g, h_0)$ for $g$. So $\chi(G \mathbin{\square} H) \ge \chi(G)$, and in the same way $\chi(G \mathbin{\square} H) \ge \chi(H)$. For the other inequality let $k = \max(\chi(G), \chi(H))$ be finite; then $k \ge 1$. Let $c$ and $d$ be proper colourings of $G$ and of $H$ with the colours $0, \dots, k - 1$. Give $(g, h)$ the colour $c(g) + d(h)$ modulo $k$. For two adjacent vertices exactly one of the two summands changes, and it changes to a different number in the same range, so the colours are different. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Sabidussi for the chromatic number of the Cartesian product, compare the statement with it, in particular whether infinite graphs are allowed, and give the place.

## Depends on

- [A coloring as a homomorphism to a complete graph](../graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md), for proper colourings

## Proof depends on

None.

## Related topics

- [Edge connectivity of Cartesian products](../paths-cycles-connectivity/connectivity-cuts-and-menger/cartesian-edge-connectivity/edge-cut-number-box-prod.md), for another parameter of this product
- [Hedetniemi's conjecture is false](../graph-coloring/part-02/hedetniemi-s-conjecture/hedetniemi-conjecture-refuted.md), for the chromatic number of the tensor product

## Sources

- G. Sabidussi, *Graphs with given group and given graph-theoretical properties*, Canadian Journal of Mathematics 9 (1957), 515–525 (not read; unverified).
