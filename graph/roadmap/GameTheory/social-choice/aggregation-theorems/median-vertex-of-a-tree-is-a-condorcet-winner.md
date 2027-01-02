# On a finite tree with an odd number of voters at vertices who prefer nearer vertices, the median vertex is a Condorcet winner

Let $T$ be a finite tree with nonempty vertex set $V$, and let $d(u, v)$ be the number of edges of the path in $T$ from $u$ to $v$. Let $n$ be an odd positive integer, and let voters $1, \dots, n$ be located at vertices $v_1, \dots, v_n$ of $T$, which need not be distinct. The alternatives are the vertices of $T$, and voter $i$ strictly prefers an alternative $a$ to an alternative $b$ whenever $d(v_i, a) < d(v_i, b)$.

Then exactly one vertex $m$ minimises the sum of the distances $\sum_{i=1}^n d(v_i, m)$ over $V$. This vertex, the *median* of the locations, is a [Condorcet winner](../voting-rules-and-majority-relations/black-s-median-voter-theorem/is-condorcet-winner.md): for every vertex $b \neq m$, more than half of the voters strictly prefer $m$ to $b$.

## Remarks

The [median voter theorem](../voting-rules-and-majority-relations/black-s-median-voter-theorem/is-condorcet-winner-of-median.md) concerns strictly single-peaked preferences.

## Expansion

Let $m$ minimise the sum of the distances. If more than half of the voters were in one connected component of the graph $T - m$, then the neighbour of $m$ in this component would have a smaller sum. As $n$ is odd, every component of $T - m$ therefore contains fewer than half of the voters. For $b \neq m$, the path from a voter outside the component of $b$ to $b$ passes through $m$, so more than half of the voters are strictly nearer to $m$ than to $b$. Comparing the sums at $m$ and at $b$ in the same way gives uniqueness. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hansen and Thisse for the result that a median of a tree network is a Condorcet point, compare the statement with it and give the place.

## Depends on

- [Is Condorcet Winner](../voting-rules-and-majority-relations/black-s-median-voter-theorem/is-condorcet-winner.md)

## Proof depends on

None.

## Sources

- P. Hansen and J.-F. Thisse, "Outcomes of voting and planning: Condorcet, Weber and Rawls locations", *Journal of Public Economics* 16(1), 1981, 1–15 (not read; unverified).
