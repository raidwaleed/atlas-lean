# Encoding vertex colors with leaves keeps weak wins of II and counting wins of I

Let $A,B$ be nonempty finite simple undirected graphs of the same order $N$ with
each vertex assigned one color in $\{1,\ldots,t\}$. For each vertex of color $i$,
attach $i(N+1)$ new leaves adjacent only to that vertex, and then forget the colors.
Write $A^+,B^+$ for these uncolored graphs. For every integer $k\ge3$:

- If II wins the [weak bijective $k$-pebble game](../weak-bijective-game.md) on $A,B$, then II wins it on $A^+,B^+$.
- If I wins the [ordinary bijective $k$-pebble game](../bijective-game.md) on $A,B$, then I wins it on $A^+,B^+$.

All games start empty. On the colored graphs each local test requires matching
colors; the announced bijection is not required in advance to preserve colors.
These are the two directions not covered by
[Encoding vertex colors with leaves in two bijective games](encoding-vertex-colors-with-leaves.md),
which uses the same construction.

## Depends on

- [The counting (bijective) $k$-pebble game](../bijective-game.md)
- [Weak bijective $k$-pebble equivalence](../weak-bijective-game.md)

## Proof depends on

- [Counting logic and bijective play](../logical-characterizations/bijective-play.md), for the second item: a $C^k$ sentence that separates
  $A,B$ is translated into one that separates $A^+,B^+$
- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)

## Expansion

A good expansion separates, for the first item, the fact that II still wins from a subset of a position from which II wins the weak game, and
the translation of $C^k$ sentences in the second item.

## Sources

The statement and its proof are derived here. The construction is that of
[Encoding vertex colors with leaves in two bijective games](encoding-vertex-colors-with-leaves.md).
