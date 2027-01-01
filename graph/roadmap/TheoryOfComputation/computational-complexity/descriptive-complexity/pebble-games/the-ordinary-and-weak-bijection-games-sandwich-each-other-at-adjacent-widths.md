# The ordinary and weak bijection games sandwich each other at adjacent widths

Let $G$ and $H$ be finite nonempty simple undirected graphs with vertex sets $U$ and $V$.
Let $k\ge 2$ be an integer. Start both games with empty boards. In either game, player II
announces a bijection $f:U\to V$ before player I chooses $u\in U$ for the pair $(u,f(u))$.
If the graphs have different orders, II loses immediately.

For each integer $r\ge 1$, let $B_r(G,H)$ mean that II has a winning strategy in the
ordinary bijective game with $r$ labels. Before II announces the bijection, player I names
a label and clears it if occupied. The new pair goes on that label and the board is tested.
Distinct labels may hold the same pair.

Let $W_k(G,H)$ mean that II has a winning strategy in the weak game. The board is a set of
at most $k-1$ pairs. Before II announces the bijection, player I marks a pair if the board
is full and marks none otherwise. Test the union of the board and the new pair **before**
any removal. To form the next board, remove the marked pair, if any, from the old set and
then insert the new pair. Thus a marked pair chosen again stays on the board.

A win requires II to maintain an injective partial matching preserving both adjacency and
nonadjacency at every test, without a round limit. Then

$$
B_k(G,H)\quad\Longrightarrow\quad W_k(G,H)\quad\Longrightarrow\quad B_{k-1}(G,H).
$$

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [The counting (bijective) $k$-pebble game](bijective-game.md)
- [Weak bijective $k$-pebble equivalence](weak-bijective-game.md)

## Proof depends on

None.

## Sources

The comparison is derived here. For the move conventions:

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic*
  80(3) (2015), 797–844 (not read; unverified).
