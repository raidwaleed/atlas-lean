# Dirac's theorem on subdivisions of $K_4$

Let $G$ be a finite simple graph with at least one vertex in which every vertex has degree at least $3$. Then $G$ contains a subdivision of the complete graph $K_4$: there are four different vertices of $G$ and, for each two of them, a path in $G$ that joins them, such that no inner vertex of one of these six paths is one of the four vertices or lies on another of the six paths.

## Expansion

Suppose that the theorem is false, and let $G$ be a counterexample with as few vertices as possible. If an edge $xy$ is contracted and parallel edges are identified, a subdivision of $K_4$ in the new graph gives one in $G$, because each vertex of such a subdivision lies on at most three of its edges. So, by the choice of $G$, the new graph has a vertex of degree at most $2$. It follows that $x$ and $y$ have a common neighbour, and that $G$ has a vertex of degree exactly $3$. Therefore every edge of $G$ lies in a triangle, and there is a vertex $v$ with exactly three neighbours. Each of them is adjacent to another one of them, and they are not pairwise adjacent, since $G$ does not contain $K_4$. So they can be named $a, b, c$ such that $ab$ and $bc$ are edges and $ac$ is not. If $b$ has degree at least $4$, remove $v$ and add the edge $ac$. If $b$ has degree $3$, its neighbours are $v$, $a$ and $c$; in this case $a$ and $c$ have degree at least $4$, because every edge lies in a triangle, and one removes $v$ and $b$ and adds the edge $ac$. In both cases the new graph has minimum degree at least $3$ and fewer vertices than $G$, so it contains a subdivision of $K_4$. If this uses the edge $ac$, replace the edge by the path $a, v, c$. So $G$ contains a subdivision of $K_4$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Dirac for the theorem on graphs in which every vertex has degree at least three, compare the statement with it and give the place.

## Depends on

- [Finite simple graph](fin-graph.md)
- [Complete graph as a finite graph](clique-fin-graph.md)

## Proof depends on

None.

## Related topics

- [One-step graph minor](minor-step.md)

## Sources

- G. A. Dirac, "A property of 4-chromatic graphs and some remarks on critical graphs", *Journal of the London Mathematical Society* 27 (1952), 85–92 (not read; unverified).
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025 (not read; unverified).
