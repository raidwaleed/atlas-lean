# The fractional Tutte theorem

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$. A *fractional perfect matching* of $G$ is a function $x \colon E \to [0, \infty)$ such that, for every vertex $v$, the sum of $x_e$ over the edges $e$ that contain $v$ is equal to $1$. For a set $S \subseteq V$ let $i(G - S)$ be the number of isolated vertices of the graph $G - S$, that is, of the vertices $v \in V \setminus S$ all of whose neighbours lie in $S$.

Then $G$ has a fractional perfect matching if and only if

$$i(G - S) \le |S| \qquad \text{for every } S \subseteq V.$$

## Expansion

Suppose that $x$ is a fractional perfect matching, and let $I$ be the set of the isolated vertices of $G - S$. Every edge that contains a vertex of $I$ has its other end in $S$. So the sum of $x$ over these edges is $|I|$, and it is at most $|S|$. Conversely, suppose that the inequalities hold. For a set $A \subseteq V$ let $N(A)$ be the set of the vertices that have a neighbour in $A$, and put $S = N(A) \setminus A$. The vertices of $A$ without a neighbour in $A$ are isolated in $G - S$, so $|A \setminus N(A)| \le |N(A) \setminus A|$, that is, $|A| \le |N(A)|$. By Hall's theorem there is an injective map $f \colon V \to V$ such that $f(v)$ is a neighbour of $v$ for every $v$; it is a bijection, because $V$ is finite. For an edge $e = uv$ let $x_e$ be half the number of the true statements among $f(u) = v$ and $f(v) = u$. Then the sum of $x$ at a vertex $v$ is $\frac12 + \frac12$, one half for $f(v)$ and one half for $f^{-1}(v)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Scheinerman and Ullman for the condition for a fractional perfect matching in terms of isolated vertices, compare the statement with it and give the place.

## Depends on

- [Fractional matchings and the fractional matching number](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/dynamic-matching-against-adaptive-adversaries/fractional-matching-number.md)

## Proof depends on

- [Distinct representatives of a family of finite sets](../../matchings-and-flows/hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md)

## Sources

- W. T. Tutte, "The 1-factors of oriented graphs", *Proceedings of the American Mathematical Society* 4 (1953), 922–931 (not read; unverified).
- E. R. Scheinerman and D. H. Ullman, *Fractional Graph Theory: A Rational Approach to the Theory of Graphs*, Wiley, 1997 (not read; unverified).
