# At two pebbles the enlarged-position test recovers full counting equivalence

Let $G$ and $H$ be finite nonempty simple undirected graphs. For an integer $r\ge 1$,
write $G\equiv_C^r H$ if the graphs agree on every first-order sentence with equality and
counting quantifiers using at most $r$ variable names.

For an integer $k\ge 2$, write $G\equiv_C^{ < k}H$ if player II has a strategy to play
forever from the empty board in the weak bijective $k$-pebble game. The board holds at most
$k-1$ distinct pairs. Player I marks one old pair for removal if the board is full, and none
otherwise. Player II announces a bijection between the vertex sets before player I chooses
a pair from it.
The enlarged set, including any marked pair, must be an injective partial matching
preserving edges and nonedges. To form the next board, remove the marked pair, if any,
from the old set and then insert the chosen pair. If the orders differ, II loses immediately.

At two pebbles the weak game characterizes agreement on two-variable counting sentences:

$$
G\equiv_C^{ < 2}H\quad\Longleftrightarrow\quad G\equiv_C^2 H.
$$

For every integer $k\ge 3$ the implications are

$$
G\equiv_C^k H\quad\Longrightarrow\quad G\equiv_C^{ < k}H
\quad\Longrightarrow\quad G\equiv_C^{k-1} H.
$$

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](counting-equivalence.md)
- [Weak bijective $k$-pebble equivalence](weak-bijective-game.md)

## Proof depends on

- [The counting (bijective) $k$-pebble game](bijective-game.md)
- [The ordinary and weak bijection games sandwich each other at adjacent widths](the-ordinary-and-weak-bijection-games-sandwich-each-other-at-adjacent-widths.md)
- [Counting logic and bijective play](logical-characterizations/bijective-play.md)

## Sources

The equivalence and implications are derived here. For the move conventions:

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic*
  80(3) (2015), 797–844 (not read; unverified).
