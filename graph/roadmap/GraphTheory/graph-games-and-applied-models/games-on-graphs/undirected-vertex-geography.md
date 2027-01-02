# Undirected vertex geography and maximum matchings

Let $G$ be a finite simple graph and let $s$ be a vertex of $G$. A token is placed on $s$. Two players move in turn; a move takes the token from its vertex to an adjacent vertex on which it has not been before, where $s$ counts as visited. A player who cannot move loses. A matching of $G$ is a set of edges no two of which have a common vertex. It is a maximum matching if no matching has more edges, and it covers $s$ if one of its edges contains $s$.

Then the player who moves first has a winning strategy if and only if every maximum matching of $G$ covers $s$. Otherwise the other player has a winning strategy.

## Expansion

The game ends, because no vertex is visited twice. Suppose that every maximum matching covers $s$, and let $M$ be one of them. The first player always moves the token along the edge of $M$ at its vertex. Then, whenever it is this player's turn, the visited vertices other than the present one are joined in pairs by edges of $M$. If the present vertex were not covered by $M$, the path of the token would have as many edges in $M$ as not in $M$, and the exchange of these edges would give a maximum matching that does not cover $s$. So there is an edge of $M$ at the present vertex, and its other end is not yet visited. Now suppose that a maximum matching $M$ does not cover $s$. The second player always answers along the edge of $M$ at the present vertex. If the first player could move to a vertex that is not covered by $M$, the path of the token would be an augmenting path for $M$, which is impossible by Berge's lemma. So the second player always has an answer. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Fraenkel, Scheinerman and Ullman for the version of the game in which no vertex is visited twice, compare the rules and the statement with it and give the place.

## Depends on

- [Berge's lemma](../../matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/berge.md), for matchings as sets of edges

## Proof depends on

- [Berge's lemma](../../matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/berge.md)
- [Augmenting path](../../matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/is-augmenting-walk.md)

## Related topics

- [Winner of balanced bipartite vertex naming](../../../GameTheory/not-yet-classified/part-02/vertex-naming/winner-iff.md), where the first player chooses the start
- [Winning positions in Geography](../../../TheoryOfComputation/completeness-other-classes/generalized-geography/geo-wins.md), for directed graphs

## Sources

- A. S. Fraenkel, E. R. Scheinerman and D. Ullman, "Undirected edge geography", *Theoretical Computer Science* 112 (1993), 371–381 (not read; unverified).
