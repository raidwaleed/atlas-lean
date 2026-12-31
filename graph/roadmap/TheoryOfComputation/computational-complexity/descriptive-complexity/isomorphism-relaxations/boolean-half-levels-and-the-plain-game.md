# Boolean solutions of the intermediate levels and the plain pebble game

Let $k\ge2$ be an integer and let $G,H$ be finite nonempty simple undirected graphs with vertex sets $U,V$, possibly of different orders. For a set $p\subseteq U\times V$ of at most $k$ pairs let $w_p=1$ if $p$ is contained in the set of pairs of some position of the [plain $k$-pebble game](../pebble-games/plain-game.md) on $G,H$ from which player II has a winning strategy, and $w_p=0$ otherwise.

1. If player II has a winning strategy from the empty board, then $(w_p)$ is a Boolean solution of $\mathrm{B\text{-}ISO}(k-\tfrac12)$.
2. Let $k\ge3$ and let $(X_p)$ be a Boolean solution of $\mathrm{B\text{-}ISO}(k-\tfrac12)$. Then every $p$ with $X_p=1$ is a local isomorphism, and player II has a winning strategy from every position whose set of pairs is such a $p$. So $X_p\le w_p$ for all $p$.
3. Let $k=2$ and let $(X_p)$ be a Boolean solution of $\mathrm{B\text{-}ISO}(\tfrac32)$. Then the matrix with the entries $X_{\{(a,b)\}}$ is a solution of [$\mathrm{B\text{-}ISO}$](boolean-isomorphism.md), and player II has a winning strategy from the empty board.

Hence, for every $k\ge2$, $\mathrm{B\text{-}ISO}(k-\tfrac12)$ has a Boolean solution if and only if player II has a winning strategy in the plain $k$-pebble game on $G,H$ from the empty board. For $k\ge3$ and feasible systems, $(w_p)$ is the greatest solution.

## Depends on

- [Intermediate Boolean levels for graph isomorphism](boolean-half-levels.md)
- [Continuity and compatibility equations](level-equations.md)
- [The plain $k$-pebble game](../pebble-games/plain-game.md)
- [Boolean isomorphism and the system B-ISO](boolean-isomorphism.md)

## Proof depends on

- [Boolean solutions of B-ISO are the indicator matrices of back-and-forth systems](two-pebble-correspondences/boolean-solutions-and-back-and-forth-systems.md), for item 3
- [Back-and-forth systems for the plain two-pebble game on graphs](two-pebble-correspondences/back-and-forth-systems-for-the-plain-two-pebble-game.md), for item 3

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
