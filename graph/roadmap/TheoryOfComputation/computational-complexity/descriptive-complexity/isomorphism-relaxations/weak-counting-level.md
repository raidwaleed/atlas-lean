# Real feasibility at level $k-1$ and weak bijective play

For every integer $k\ge 2$ and finite nonempty simple undirected graphs $G,H$,

$$
 \mathrm{ISO}(k-1)\text{ for }G,H\text{ has a real solution}
 \quad\Longleftrightarrow\quad G\equiv_C^{ < k} H.
$$

On the left all variables must be nonnegative. On the right player II must be able to play
forever from the empty position in the weak bijective $k$-pebble game, learning which pair
is marked for removal before choosing the bijection.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Sherali–Adams levels for graph isomorphism](real-levels.md)
- [Weak bijective $k$-pebble equivalence](../pebble-games/weak-bijective-game.md)

## Proof depends on

- [A marked-coordinate bijection preserving the pre-removal graph test](a-marked-coordinate-bijection-preserving-the-pre-removal-graph-test.md), for winning from a positive tuple position when $k\ge3$.
- [At two pebbles the enlarged-position test recovers full counting equivalence](../pebble-games/at-two-pebbles-the-enlarged-position-test-recovers-full-counting-equivalence.md)
- [Fractional isomorphism and two-variable counting logic](fractional-counting.md)
- [Extension counts in the weak bijective game](../pebble-games/extension-counts-in-the-weak-bijective-game.md), for the passage to smaller positions
- [A real solution of level $k-1$ from weak bijective play](../pebble-games/real-solution-from-weak-bijective-play.md), for the reverse implication

## Expansion

The reverse implication has two pages, listed above: the counts of extensions of equivalent tuples, with and without adjacency, and the
solution given by the sizes of the classes. They cover all $k\ge2$. For the other implication the case $k=2$ follows from the pages on two variables, and
the case $k\ge3$ from the page on positive entries, as a solution has a positive entry at some set that extends the empty one. No
further steps need pages here.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.1.2, Theorem 5.16 and proof, pp. 35–36, equations (10)–(12) on pp. 34–35; Observation 5.13, p. 32; §4.1, Theorem 4.3, p. 15.
