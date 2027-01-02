# Flow network of a price vector in a linear Fisher market

Consider a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) with a finite set $A$ of goods, each in unit supply, a finite set $B$ of buyers with budgets $e_i > 0$ and utility rates $u_{ij} \ge 0$, every buyer having $u_{ij} > 0$ for some good. Let $p \in \mathbb{R}^A$ with every $p_j > 0$. Let $G(p)$ be the [equality subgraph](equality-subgraph-and-flow-network-of-a-price-vector.md) of $p$.

The network $N(p)$ has a source $s$, a sink $t$ and the disjoint union of $A$ and $B$ as its other nodes. Its arcs are

- an arc of capacity $p_j$ from $s$ to each good $j$;
- an arc of infinite capacity from good $j$ to buyer $i$ for each edge of $G(p)$ between $j$ and $i$;
- an arc of capacity $e_i$ from each buyer $i$ to $t$.

See [Invariant of a price vector in a linear Fisher market](invariant-of-a-price-vector-in-a-linear-fisher-market.md) for a condition on the cuts of $N(p)$.

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 3, the network $N(p)$. Locators are to the published article, read from the copy on the fourth author's university page, pages 22:6–22:8.
