# Weichsel's theorem on connected components of a tensor product of graphs

Let $G$ and $H$ be [connected](../paths-cycles-connectivity/reachability-and-connectedness/connected-iff.md) simple graphs, finite or infinite, each with at least one edge. Their [tensor product](../graph-coloring/part-02/hedetniemi-s-conjecture/tensor-prod.md) $G \times H$ has the pairs $(g, h)$ of a vertex $g$ of $G$ and a vertex $h$ of $H$ as its vertices, and $(g, h)$ and $(g', h')$ are adjacent when $g$ is adjacent to $g'$ in $G$ and $h$ is adjacent to $h'$ in $H$. A graph is *bipartite* if it has a proper colouring with two colours.

Then the number of connected components of $G \times H$ is $2$ if $G$ and $H$ are both bipartite, and $1$ otherwise.

## Expansion

Let $l \ge 0$ be an integer. There is a walk with $l$ edges from $(g, h)$ to $(g', h')$ in $G \times H$ if and only if there are a walk with $l$ edges from $g$ to $g'$ in $G$ and a walk with $l$ edges from $h$ to $h'$ in $H$. In $G$ and in $H$ every vertex has a neighbour, so a walk can be made longer by two edges without changing its ends, by going to a neighbour and back. Hence $(g, h)$ and $(g', h')$ are joined by a walk in $G \times H$ as soon as there are walks from $g$ to $g'$ and from $h$ to $h'$ whose numbers of edges have the same parity.

Suppose that one of the graphs, say $G$, is not bipartite. Then $G$ has a cycle with an odd number of edges, and one can go from $g$ to this cycle, around it, back to $g$ and then to $g'$, or directly from $g$ to $g'$. So there are walks from $g$ to $g'$ of both parities, and $G \times H$ is connected. If both graphs are bipartite, choose proper colourings $c$ of $G$ and $d$ of $H$ with the colours $0$ and $1$. Along every edge of $G \times H$ both colours change, so $c(g) + d(h)$ modulo $2$ is constant on each connected component. Both values occur, since $G$ has an edge. If the value is the same for $(g, h)$ and $(g', h')$, then any walk from $g$ to $g'$ and any walk from $h$ to $h'$ have the same parity, so the two vertices lie in the same component. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Weichsel for the theorem on the connectedness of the product, compare the definition of the product and the statement with it and give the place.

## Depends on

- [Tensor product of graphs](../graph-coloring/part-02/hedetniemi-s-conjecture/tensor-prod.md), for the definition
- [Connectedness by walks in a nonempty graph](../paths-cycles-connectivity/reachability-and-connectedness/connected-iff.md), for connected graphs
- [A coloring as a homomorphism to a complete graph](../graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md), for proper colourings

## Proof depends on

- [A walk in a simple graph](../paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md), for the walks
- [Bipartite graphs are the graphs without odd cycles](../social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md), for the odd cycle

## Sources

- P. M. Weichsel, *The Kronecker product of graphs*, Proceedings of the American Mathematical Society 13 (1962), 47–52 (not read; unverified).
