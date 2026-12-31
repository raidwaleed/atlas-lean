# The fractional chromatic number of a finite vertex-transitive graph

Let $G$ be a finite simple graph with a nonempty vertex set $V$, and suppose that $G$ is *vertex-transitive*: for any two vertices $u$ and $v$ there is an automorphism of $G$ that maps $u$ to $v$. Let $\alpha(G)$ be the independence number of $G$, the largest number of pairwise nonadjacent vertices, and let $\chi^*(G)$ be the [fractional chromatic number](../part-01/fractional-coloring/frac-chromatic-number.md) of $G$. Then

$$\chi^*(G) = \frac{|V|}{\alpha(G)}.$$

## Expansion

Let $f$ be a fractional colouring of $G$ of weight $w$. Adding its covering conditions over all vertices gives $|V| \le \sum_S f(S) \, |S| \le \alpha(G) \, w$; this holds for every finite graph with a vertex. For the other inequality let $S_0$ be a set of $\alpha(G)$ pairwise nonadjacent vertices, and let $\Gamma$ be the group of all automorphisms of $G$. Because $\Gamma$ acts transitively on $V$, the number of $g \in \Gamma$ with $v \in g(S_0)$ is $|\Gamma| \, \alpha(G) / |V|$ for every vertex $v$. So the function that gives to each set $S$ the weight $\frac{|V|}{|\Gamma| \, \alpha(G)}$ times the number of $g \in \Gamma$ with $g(S_0) = S$ is a fractional colouring, and its weight is $|V| / \alpha(G)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Scheinerman and Ullman for the fractional chromatic number of a vertex-transitive graph, compare the statement with it and give the place.

## Depends on

- [Fractional chromatic number](../part-01/fractional-coloring/frac-chromatic-number.md)
- [Vertex-transitive graph](../../algebraic-graph-theory/part-02/is-vertex-transitive.md)

## Proof depends on

None.

## Sources

- E. R. Scheinerman and D. H. Ullman, *Fractional Graph Theory: A Rational Approach to the Theory of Graphs*, Wiley, 1997 (not read; unverified).
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer, 2001 (not read; unverified).
