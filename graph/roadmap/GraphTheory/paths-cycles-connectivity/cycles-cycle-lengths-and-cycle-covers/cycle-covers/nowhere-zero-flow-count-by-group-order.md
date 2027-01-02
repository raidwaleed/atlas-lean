# The number of nowhere-zero flows depends only on the group order

Let $G$ be a finite loopless multigraph with vertex set $V$, edge set $E$, and a fixed orientation. Let $\Gamma$ be a finite abelian group of order $q$. The number of nowhere-zero $\Gamma$-flows depends only on $q$ (Tutte). Explicitly, it is

$$
\sum_{A\subseteq E}(-1)^{|E|-|A|}q^{|A|+c(A)-|V|},
$$

where $c(A)$ counts the connected components of the spanning subgraph on the edge set $A$, including isolated vertices. In particular, for finite abelian groups of equal order, the existence of a nowhere-zero flow over one implies existence over the other.

## Proof sketch

Use the count $q^{|A|+c(A)-|V|}$ of all $\Gamma$-flows that vanish outside an edge set $A$, and apply inclusion–exclusion over the edges with label zero.

## Related topics

- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md): the definition of a nowhere-zero $\Gamma$-flow.
- [Spanning subgraph of a multigraph on an edge set](../../../matchings-and-flows/network-flows/flow-polynomials/spanning.md): the graph whose components $c(A)$ counts.
- [Flow polynomial of a multigraph](../../../matchings-and-flows/network-flows/flow-polynomials/flow-polynomial.md): the sum above is its value at $q$.

## Sources

- R. Diestel, *Graph Theory*, 6th ed. (2025), §6.3, Theorem 6.3.1, for Tutte's theorem (1954) that the number depends only on the order of the group, and Corollary 6.3.2, for the last sentence (not read; unverified).
- M. Beck and T. Zaslavsky, [*The number of nowhere-zero flows on graphs and signed graphs*, §1, (1.1), p. 2, and §3, p. 6](https://arxiv.org/pdf/math/0309331v4#page=6), for the conservation law and Tutte's theorem (not read; unverified).
- A. D. Sokal, [*The multivariate Tutte polynomial (alias Potts model) for graphs and matroids*, §2.4, Theorem 2.4, (2.21)–(2.24), pp. 7–8](https://arxiv.org/pdf/math/0503607v1#page=7), for the explicit formula (not read; unverified).
