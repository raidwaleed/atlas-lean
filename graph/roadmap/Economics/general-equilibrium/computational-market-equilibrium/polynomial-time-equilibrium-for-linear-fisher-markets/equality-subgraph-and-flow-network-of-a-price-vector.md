# Equality subgraph of a price vector in a linear Fisher market

Consider a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) with a finite set $A$ of goods, each in unit supply, a finite set $B$ of buyers with budgets $e_i > 0$ and utility rates $u_{ij} \ge 0$, every buyer having $u_{ij} > 0$ for some good. Let $p \in \mathbb{R}^A$ with every $p_j > 0$.

The *bang per buck* of buyer $i$ is $\alpha_i = \max_{j \in A} u_{ij}/p_j$. The *equality subgraph* $G(p)$ is the bipartite graph on the disjoint union of $A$ and $B$ with an edge between good $j$ and buyer $i$ when $u_{ij}/p_j = \alpha_i$.

See [Flow network of a price vector in a linear Fisher market](flow-network-of-a-price-vector-in-a-linear-fisher-market.md) for a network built from this graph.

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 3, the bang per buck and the equality subgraph. Locators are to the published article, read from the copy on the fourth author's university page, pages 22:6–22:8.
