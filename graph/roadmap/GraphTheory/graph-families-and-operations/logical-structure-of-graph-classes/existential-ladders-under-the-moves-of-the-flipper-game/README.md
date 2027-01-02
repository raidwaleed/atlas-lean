# Existential ladders under the moves of the Flipper game

In a simple undirected graph with $m$ unary predicates, a $k$-ladder of length $n$ is a formula with at most $k$ existential quantifiers in front of a quantifier-free part, together with vertices $a_1,\dots,a_n,b_1,\dots,b_n$, such that the formula holds for $(a_i,b_j)$ exactly when $i<j$. For all $k$, $m$ and $n$, every sufficiently long $k$-ladder contains $n$ pairs $(a_i,b_i)$ whose vertices all lie within one bounded distance of a single vertex. The bound depends only on $k$, not on $m$ or $n$.

## Idea

In a round of the Flipper game Localizer restricts the graph to a ball and Flipper applies a flip. A ladder can survive both moves. A long ladder has a long part near one vertex, so Localizer can choose a ball around that vertex which still carries a ladder, and a flip only replaces each adjacency atom by a quantifier-free formula. Both moves add unary predicates but no quantifiers, so the same radius serves in every round.

## Statements

- [Long existential ladders have close subladders](long-existential-ladders-have-close-subladders.md)
- [Existential ladders restricted to a ball of bounded radius](existential-ladders-restricted-to-a-ball.md)
- [Existential ladders after an atomic flip](existential-ladders-after-an-atomic-flip.md)

## Background

- [The Flipper game and monadic stability](../flipper-game-stability/README.md)
