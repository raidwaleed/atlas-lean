# Toughness of claw-free graphs

Let $G$ be a finite connected noncomplete simple graph that is [claw-free](../../independence-and-domination/independence-polynomial-of-claw-free-graphs/is-claw-free.md). Then $t(G) = \kappa(G)/2$.

Here claw-free means that no vertex of $G$ has three different neighbours that are pairwise not adjacent. The toughness $t(G)$ and the number $\kappa(G)$ are those of [Toughness and vertex connectivity](toughness-and-connectivity.md): $\kappa(G)$ is the least number of vertices of a set $S$ for which $G - S$ has at least two connected components, and $t(G)$ is the least value of $|S|$ divided by the number of components of $G - S$, over all such sets $S$.

## Expansion

The inequality $t(G) \le \kappa(G)/2$ holds for every finite connected noncomplete simple graph. For the other inequality let $S$ be any set of vertices such that $G - S$ has $c \ge 2$ components. For each component $D$ the set of the vertices of $S$ that have a neighbour in $D$ separates $D$ from the other components, so it has at least $\kappa(G)$ elements. On the other hand, a vertex of $S$ has neighbours in at most two components, because neighbours in three different components would be three pairwise nonadjacent neighbours. Counting the pairs of a component and a vertex of $S$ that has a neighbour in it gives $c \, \kappa(G) \le 2 |S|$, so $|S| / c \ge \kappa(G) / 2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Matthews and Sumner for the theorem on the toughness of graphs without an induced claw, compare the definitions and the statement with it and give the place.

## Depends on

- [Toughness and vertex connectivity](toughness-and-connectivity.md), for the definitions
- [Claw-free graph](../../independence-and-domination/independence-polynomial-of-claw-free-graphs/is-claw-free.md)

## Proof depends on

- [Toughness and vertex connectivity](toughness-and-connectivity.md), for the upper bound

## Sources

- M. M. Matthews and D. P. Sumner, "Hamiltonian results in $K_{1,3}$-free graphs", *Journal of Graph Theory* 8 (1984), 139–146 (not read; unverified).
