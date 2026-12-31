# Fractional isomorphism and the bijective two-pebble game

Let $G,H$ be finite nonempty simple undirected graphs with adjacency matrices $A,B$.
The following conditions are equivalent:

1. $G$ and $H$ are fractionally isomorphic.
2. The equation $AX=XB$ admits a good real solution $X$.
3. Player II has a winning strategy in the bijective two-pebble game on $G,H$ from the empty board.

The orders need not be assumed equal. A good real solution is doubly stochastic, with positive
entries throughout the matched blocks of its induced stable partitions and zeros elsewhere.
Corresponding classes have the same sizes and neighbor counts.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Fractional isomorphism and the system ISO](../fractional-isomorphism.md)
- [Good solutions of a compatibility equation](../good-solutions.md)
- [The counting (bijective) $k$-pebble game](../../pebble-games/bijective-game.md)

## Proof depends on

- [Fractional isomorphism and the system ISO](../fractional-isomorphism.md): graphs of different orders are not fractionally isomorphic, and a doubly stochastic real solution of $AX=XB$ is a solution of $\mathrm{ISO}$.
- [Good solutions of a compatibility equation](../good-solutions.md): a good real solution is a doubly stochastic, hence square, solution whose row and column partitions come from the connected components of the nonzero entries of $XX^{\mathsf T}$ and $X^{\mathsf T}X$.
- [Fractional isomorphism and two-variable counting logic](../fractional-counting.md): for graphs of the same positive order, condition 1 holds exactly when $G$ and $H$ agree on all $C^2$ sentences.
- [Counting logic and bijective play](../../pebble-games/logical-characterizations/bijective-play.md): with $k=2$ and $s=0$, for the graphs as structures with one symmetric relation, player II wins the bijective game from the empty board, announcing a bijection before player I picks the new vertex, exactly when $G$ and $H$ agree on all $C^2$ sentences; neither holds when the orders differ.
- [Counting equivalence and equivalent stable partitions](../counting-partitions.md): $C^2$ agreement gives partitions $(D_i)_{i\in I}$ and $(D'_i)_{i\in I}$ into nonempty classes with $|D_i|=|D'_i|$ and numbers $s_{ij}$ of neighbors in $D_j$, respectively $D'_j$, common to all vertices of $D_i$ and of $D'_i$.
- Orders (plain text). If $|G|\ne|H|$, condition 1 fails by the first page, condition 2 fails as a good real solution is square, and condition 3 fails by bijective play. From now on the orders are equal and positive.
- Construction of a good solution (plain text). Given the partitions, set $X_{ab}=1/|D_i|$ for $a\in D_i$, $b\in D'_i$ and $X_{ab}=0$ across different indices. It is nonnegative with row and column sums one, as $|D_i|=|D'_i|$. Counting the ordered adjacent pairs between $D_i$ and $D_j$ in both orders, which is possible as $A$ is symmetric, gives $|D_i|s_{ij}=|D_j|s_{ji}$. For $a\in D_i$ and $b\in D'_j$, $(AX)_{ab}=s_{ij}/|D_j|$ and $(XB)_{ab}=s_{ji}/|D_i|$, as $b$ has $s_{ji}$ neighbors in $D'_i$; so $AX=XB$.
- Support condition (plain text). By the entry formula of a matrix product and the index swap of the transpose (Mathlib, `Matrix.mul_apply`, `Matrix.transpose_apply`), $(XX^{\mathsf T})_{aa'}=\sum_bX_{ab}X_{a'b}$; for $a,a'\in D_i$ the sum restricts to $b\in D'_i$, where each term is $1/|D_i|^2$, so it is $|D'_i|/|D_i|^2=1/|D_i|>0$, and for $a\in D_i$, $a'\in D_j$ with $i\ne j$ no $b$ makes both factors nonzero, so it is $0$ (Mathlib, `Finset.sum_subset`, `Finset.sum_const`). Likewise $(X^{\mathsf T}X)_{bb'}=1/|D'_i|$ when $b,b'\in D'_i$ and $0$ otherwise, so the induced partitions are exactly $(D_i)$ and $(D'_i)$ with the same index set. $X$ is positive on $D_i\times D'_i$ and zero across, the neighbor sums are the common $s_{ij}$, and $|D_i|=|D'_i|$: $X$ is good. This settles 1 $\Rightarrow$ 2 via $C^2$ agreement; 2 $\Rightarrow$ 1 holds as a good real solution solves $\mathrm{ISO}$; and 1 $\Leftrightarrow$ 3 is the composition of the two logical characterizations.

## Expansion

- Formalize the statement, derived here.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §4.3, Corollary 4.9(a), p. 19, Definition 4.7 and Lemma 4.8, pp. 18–19;
  §4.1, Theorem 4.3, pp. 15–16.
