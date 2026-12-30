# Existential ladders after an atomic flip

Use graphs with $m$ colours and $k$-ladders as on the page [Long existential ladders have close subladders](long-existential-ladders-have-close-subladders.md). Let $H$ be a graph with $m$ colours that has a $k$-ladder of length $n$ with the vertices $a_1,\dots,a_n,b_1,\dots,b_n$, and let $F=(A,B)$ be an [atomic flip](../flipper-game-stability/atomic-flips.md) with $A,B\subseteq V(H)$. Then $H\oplus F$, with the $m$ colours and the two additional colours $A$ and $B$, has a $k$-ladder of length $n$ with the same vertices.

The new formula arises from the old one when each atom $E(u,w)$ is replaced by a quantifier-free formula in $u$ and $w$. So the number of quantifiers does not change, and the vocabulary grows by two unary predicates.

## Depends on

- [Long existential ladders have close subladders](long-existential-ladders-have-close-subladders.md), for the definition of a $k$-ladder
- [Atomic flips](../flipper-game-stability/atomic-flips.md)

## Proof depends on

- [Recovering adjacency from a colored flip](../flip-breakability-dependence/recovering-adjacency.md), for the partition into $A\cap B$, $A\setminus B$, $B\setminus A$ and the rest

## Expansion

Compare the statement with the translation of formulas under flips in Lemma 4.8 of the full version cited below.

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, *Flipper games for monadically stable graph classes*, ICALP 2023, LIPIcs 261, 128:1–128:16, <https://doi.org/10.4230/LIPIcs.ICALP.2023.128>; in the full version arXiv:2301.13735v2, §4.2, Lemmas 4.8 and 4.9, pp. 20–22 (not read; unverified): background, for ladders after a move of Flipper.
- The statement in this form and its proof are derived here.
