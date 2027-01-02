# Kaplansky's theorem on completely mixed matrix games

Let $m, n \ge 1$ and let $A$ be a real $m \times n$ matrix, the payoff matrix of a zero-sum game: the row player chooses a probability vector $p \in \mathbb{R}^m$, the column player chooses a probability vector $q \in \mathbb{R}^n$, and the column player pays $p^{\mathsf T} A q$ to the row player. The optimal strategies of the row player are its [maximin strategies](../../von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/is-maximin-strategy.md), and those of the column player are its [minimax strategies](../../von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/is-minimax-strategy.md). The game is *completely mixed* if every optimal strategy of each player has only positive entries.

If the game is completely mixed, then $m = n$, and each player has exactly one optimal strategy.

## Expansion

Let $v$ be the value of the game and let $B$ be the matrix $A$ with $v$ subtracted from every entry. A strategy $p$ of the row player is optimal if and only if $p^{\mathsf T} B \ge 0$, and a strategy $q$ of the column player is optimal if and only if $Bq \le 0$, entry by entry. Let $p$ and $q$ be optimal. Then $p^{\mathsf T} B q = 0$, and since all entries of $p$ and $q$ are positive, $p^{\mathsf T} B = 0$ and $Bq = 0$. Suppose that the kernel of $B$ contains a vector that is not a multiple of $q$. Then it contains a vector $y \ne 0$ whose entries have the sum $0$, and $y$ has a negative entry. For a suitable $t > 0$ the vector $q + ty$ has no negative entry and at least one entry $0$. It is an optimal strategy, because $B(q + ty) = 0$, and this contradicts the hypothesis. So the kernel of $B$ is the line through $q$, the column player has only one optimal strategy, and the rank of $B$ is $n - 1$. The same argument for the transposed matrix, with $p$ in place of $q$, shows that the row player has only one optimal strategy and that the rank of $B$ is $m - 1$. Hence $m = n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kaplansky's article for the theorem on completely mixed games, compare the definition and the statement with it, in particular the assumption on the value, and give the place.

## Depends on

- [Maximin strategy of a zero-sum matrix game](../../von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/is-maximin-strategy.md)
- [Minimax strategy of a zero-sum matrix game](../../von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/is-minimax-strategy.md)
- [Nonnegative coordinates with unit sum](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md), for probability vectors

## Proof depends on

- [Von Neumann's minimax theorem](../../von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Saddle point of a matrix game](../../von-neumann-s-minimax-theorem/matrix-game-exists-is-saddle-point-on.md), for the existence of optimal strategies
- [Maximin strategies are those guaranteeing the value](../../von-neumann-s-minimax-theorem/is-maximin-strategy-iff.md)
- [Minimax strategies are those conceding at most the value](../../von-neumann-s-minimax-theorem/is-minimax-strategy-iff.md)
- [Cardinal ranks of the image and kernel](../../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md)
- [Rank from the row span](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank-from-the-row-span.md), for the rank of the transposed matrix

## Related topics

- [Cyclic comparisons certify complete mixing](../../von-neumann-s-minimax-theorem/completely-mixed-of-cyclic-comparisons.md)

## Sources

- I. Kaplansky, "A contribution to von Neumann's theory of games", *Annals of Mathematics* (2) 46 (1945), 474–479 (not read; unverified).
