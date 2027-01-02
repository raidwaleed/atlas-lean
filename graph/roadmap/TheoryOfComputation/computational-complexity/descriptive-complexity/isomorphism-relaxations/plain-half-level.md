# Intermediate Boolean feasibility and plain equivalence

For every integer $k\ge 2$ and finite nonempty simple undirected graphs $G,H$,

$$
 \mathrm{B\text{-}ISO}(k-\tfrac12)\text{ for }G,H\text{ has a Boolean solution}
 \quad\Longleftrightarrow\quad G\equiv_L^k H.
$$

The right side is agreement on all first-order sentences without counting using at most
$k$ distinct variable names. The orders of the graphs need not agree.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Intermediate Boolean levels for graph isomorphism](boolean-half-levels.md)
- [Equivalence in $k$-variable first-order logic](../pebble-games/variable-equivalence.md)

## Proof depends on

- [Boolean solutions of the intermediate levels and the plain pebble game](boolean-half-levels-and-the-plain-game.md)
- [First-order logic and plain play](../pebble-games/logical-characterizations/plain-play.md)

## Expansion

The equivalence of feasibility with a win of player II in the plain $k$-pebble game has a page, listed first under Proof depends on, with the two-variable case and the higher levels separated. For $k\ge3$ the equations of level two make every index with $X_p=1$ a local isomorphism, so the solution itself is a winning strategy, and neither Definition 5.22 nor Lemma 5.23 of the source is needed. What is left is the characterization of $k$-variable equivalence by the plain game, on the page on [first-order logic and plain play](../pebble-games/logical-characterizations/plain-play.md), and the comparison with the proof of the source.

## Related results

- [Boolean isomorphism and two-variable first-order logic](boolean-plain.md): the case $k=2$ in terms of $\mathrm{B\text{-}ISO}$.
- [Good solutions of a compatibility equation](good-solutions.md): used by the proof of the source.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.3, Theorem 5.20, p. 48, with the Boolean lifting, Definition 5.22, Lemma 5.23 and proof on pp. 49–50; §4.2, Theorem 4.6, p. 17.
