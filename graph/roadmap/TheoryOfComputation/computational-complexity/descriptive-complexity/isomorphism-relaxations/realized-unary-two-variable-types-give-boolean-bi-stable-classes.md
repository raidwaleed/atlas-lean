# Realized unary two-variable types give Boolean bi-stable classes

Let $G,H$ be finite nonempty [simple undirected graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md),
not necessarily of the same order. Use first-order logic with equality and adjacency,
without counting. Only the two names $x,y$ are available, and both may be rebound.
The *unary type* of a vertex consists of all formulas with just $x$ free that hold at
that vertex in its own graph.

Suppose $G$ and $H$ [agree on every sentence in this fragment](../pebble-games/variable-equivalence.md).
Then they realize the same set $I$ of unary types. For each $i\in I$ there is a formula
$\theta_i(x)$ in the fragment defining exactly the vertices of type $i$ in both graphs.
Write $D_i$ for this class in $G$ and $D'_i$ for its counterpart in $H$.

These partitions into nonempty classes are **Boolean bi-stable** in the following sense.
For every $i,j\in I$, every $a\in D_i$ and every $b\in D'_i$:

- $a$ has a neighbor in $D_j$ if and only if $b$ has a neighbor in $D'_j$.
- $a$ has a nonneighbor in $D_j$ distinct from $a$ if and only if $b$ has a nonneighbor
  in $D'_j$ distinct from $b$.

Both tests include $i=j$. The second uses the loop-free complement, so a singleton
class supplies no distinct nonneighbor to its own vertex. The tests compare existence,
not the numbers of witnesses or the sizes of paired classes.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable first-order logic](../pebble-games/variable-equivalence.md), with $k=2$

## Proof depends on

- [First-order logic on finite structures and the queries it defines](../finite-model-theory/first-order-logic-on-finite-structures.md), for satisfaction under an assignment
- [Truth of a renamed formula](../../../../Logic/first-order-logic/first-order-syntax/realize-rename.md)
- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md)

## Sources

- The construction from realized unary types is derived here.

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic* 80(3) (2015), 797–844 (not read; unverified), for the terminology of Boolean bi-stability and b-equivalence.
