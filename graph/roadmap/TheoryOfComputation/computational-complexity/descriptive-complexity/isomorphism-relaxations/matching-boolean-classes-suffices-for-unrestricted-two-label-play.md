# Matching Boolean classes suffices for unrestricted two-label play

Let $G,H$ be finite nonempty [simple undirected graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md).
Suppose their vertex sets have [Boolean bi-stable partitions](realized-unary-two-variable-types-give-boolean-bi-stable-classes.md)
$(D_i)_{i\in I}$ and $(D'_i)_{i\in I}$ into nonempty classes. This means that for every
$i,j\in I$, any $a\in D_i$ and $b\in D'_i$ give the same answers to two questions about
$D_j$ and $D'_j$, respectively: is there a neighbor in the indicated class, and is there
a **distinct** nonneighbor in it? Neither the graph orders nor the corresponding class
sizes have to agree. There is no assumption that formulas define the classes.

In the [plain two-pebble game](../pebble-games/plain-game.md), a position matches classes
if the two vertices carrying each occupied label lie in corresponding classes. Starting
from any such position that also preserves equality and adjacency in both directions,
player II can maintain class matching and a partial isomorphism throughout infinite
play. This holds in particular from the empty board. Player I may reuse either label
and choose either graph at every round. Player II answers after the choice and need
not announce a bijection.

At every such starting position the two assignments agree on all first-order formulas
in equality and adjacency whose free names are occupied labels and which use only the
two reusable names, without counting. In particular, $G$ and $H$ satisfy exactly the
same [two-variable sentences](../pebble-games/variable-equivalence.md) without counting.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Realized unary two-variable types give Boolean bi-stable classes](realized-unary-two-variable-types-give-boolean-bi-stable-classes.md), for the two class tests
- [The plain $k$-pebble game](../pebble-games/plain-game.md), with $k=2$
- [Equivalence in $k$-variable first-order logic](../pebble-games/variable-equivalence.md), with $k=2$

## Proof depends on

- [Back-and-forth systems for the plain two-pebble game on graphs](two-pebble-correspondences/back-and-forth-systems-for-the-plain-two-pebble-game.md), for the two extension conditions
- [First-order logic on finite structures and the queries it defines](../finite-model-theory/first-order-logic-on-finite-structures.md), for the quantifier clauses

## Related results

- [First-order logic and plain play](../pebble-games/logical-characterizations/plain-play.md), for general numbers of labels and relational signatures

## Sources

- The strategy and the agreement of formulas at class-matching positions are derived here.

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic* 80(3) (2015), 797–844 (not read; unverified), for the terminology of Boolean bi-stability and b-equivalence.
