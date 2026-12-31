# Counting equivalence and equivalent stable partitions

Let $G,H$ be finite simple undirected graphs of the same positive order. They agree on all
sentences of two-variable counting logic if and only if there are partitions of their vertex
sets into nonempty classes $(D_i)_{i\in I}$ and $(D'_i)_{i\in I}$ such that:

- $|D_i|=|D'_i|$ for each $i$;
- for every $i,j$ there is a number $s_{ij}$ such that every vertex of $D_i$ has $s_{ij}$
  neighbors in $D_j$ and every vertex of $D'_i$ has $s_{ij}$ neighbors in $D'_j$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](../pebble-games/counting-equivalence.md)
- [Common equitable colorings](../../../../ComputerScience/machine-learning/graph-neural-network-verification/is-common-equitable-coloring.md)

## Proof depends on

- [Stable vertex colors and counting with two variables](stable-vertex-colors-and-counting-with-two-variables.md): refine the disjoint union of $G$ and $H$ from one shared color, splitting by the old color and the number of neighbors of each old color, until no class splits; then $G$ and $H$ agree on all $C^2$ sentences exactly when every stable class $C$ has $|C\cap V(G)|=|C\cap V(H)|$. This page is planned, so the node stays not ready.
- Forward direction (plain text). Assume $C^2$ agreement. For each stable class $C$ put $D_C=C\cap V(G)$ and $D'_C=C\cap V(H)$; by the equal multiplicities both are nonempty or both empty, and the classes with both nonempty index the two partitions, with $|D_C|=|D'_C|$. As the partition is stable, all vertices of $C$ have the same number $s_{CC'}$ of neighbors in each stable class $C'$, and as there are no edges between the two graphs of the union, these neighbors of a vertex of $D_C$ lie in $D_{C'}$, and those of a vertex of $D'_C$ in $D'_{C'}$.
- Reverse direction (plain text). Given the partitions, put $B_i=D_i\cup D'_i$. By induction on the rounds, every class of the refinement is a union of blocks $B_i$: this holds for the single initial class, and if it holds before a round, two vertices of one block $B_i$ have the same old color and, in each old class $\bigcup_{j\in J}B_j$, the same number $\sum_{j\in J}s_{ij}$ of neighbors, so they keep a common color. Hence each stable class $C$ is a union $\bigcup_{i\in I_C}B_i$, and $|C\cap V(G)|=\sum_{i\in I_C}|D_i|=\sum_{i\in I_C}|D'_i|=|C\cap V(H)|$, which is $C^2$ agreement by the page above.

## Expansion

- Formalize the statement, derived here.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §4.1, pp. 14–15, stable partitions and Lemma 4.2.
