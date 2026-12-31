# Invariant of a price vector in a linear Fisher market

Consider a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) with a finite set $A$ of goods, each in unit supply, a finite set $B$ of buyers with budgets $e_i > 0$ and utility rates $u_{ij} \ge 0$, every buyer having $u_{ij} > 0$ for some good. Let $p \in \mathbb{R}^A$ with every $p_j > 0$. Let $N(p)$ be the [flow network](flow-network-of-a-price-vector-in-a-linear-fisher-market.md) of $p$, with source $s$ and sink $t$.

An $s$–$t$ cut is a partition of the nodes of $N(p)$ into a part that contains $s$ and a part that contains $t$. Its capacity is the sum of the capacities of the arcs that lead from the part of $s$ to the part of $t$.

The price vector $p$ satisfies the *Invariant* if the cut that separates $\{s\}$ from all other nodes is a minimum $s$–$t$ cut of $N(p)$, that is, if its capacity is at most the capacity of every $s$–$t$ cut of $N(p)$.

See [The Invariant is a Hall condition](the-invariant-is-a-hall-condition.md) for a condition on sets of goods.

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 3, the Invariant. Locators are to the published article, read from the copy on the fourth author's university page, pages 22:6–22:8.
