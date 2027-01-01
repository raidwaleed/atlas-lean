# Cop number and minimum degree in graphs of girth at least five

Let $G$ be a finite simple graph with at least one vertex, and let $k \ge 0$ be an integer. In the game of cops and robber with $k$ cops, the first player places $k$ cops on vertices of $G$, where several cops may share a vertex. Then the second player places the robber on a vertex. After that the players take turns, and the cops begin: in a turn of the cops each cop stays where it is or moves to an adjacent vertex, and in a turn of the robber the robber stays or moves to an adjacent vertex. Both players always see all positions. The cops win if at some time a cop and the robber are on the same vertex, and otherwise the robber wins. The *cop number* $c(G)$ is the least $k$ for which the cops have a winning strategy; it exists, since one cop on every vertex wins.

Suppose that $G$ has no cycle with three or four vertices, and that every vertex of $G$ has degree at least $\delta$. Then $c(G) \ge \delta$.

## Expansion

Let there be fewer than $\delta$ cops. Suppose that no cop is on the vertex $v$. A cop on a vertex $w \ne v$ is on a neighbour of $v$ or adjacent to a neighbour of $v$ for at most one neighbour of $v$, because $G$ has no cycle with three or four vertices. As $v$ has at least $\delta$ neighbours, there is a neighbour $u$ of $v$ such that no cop is on $u$ or adjacent to $u$. There are fewer cops than vertices, so at the start some vertex $v$ has no cop, and the robber begins at such a neighbour $u$ of $v$. No cop can reach the robber in the next turn of the cops. After each turn of the cops let $v$ now be the present vertex of the robber. No cop is on it, so the robber can again move to a neighbour that no cop occupies or can reach in one move. In this way the robber is never caught. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Aigner and Fromme for the lower bound of the number of cops in graphs without short cycles, compare the statement and the rules of the game with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [One cop can force capture exactly on dismantlable finite boards](../../../GameTheory/not-yet-classified/part-02/cop-win-dismantling/cop-win-iff-dismantlable.md)

## Sources

- M. Aigner and M. Fromme, "A game of cops and robbers", *Discrete Applied Mathematics* 8 (1984), 1–12 (not read; unverified).
- A. Bonato and R. J. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical Library 61, American Mathematical Society, 2011 (not read; unverified).
