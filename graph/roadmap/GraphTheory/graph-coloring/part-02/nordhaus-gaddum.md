# The Nordhaus–Gaddum inequalities

Let $G$ be a finite simple graph with $n \ge 1$ vertices, and let $\overline{G}$ be its complement: the graph on the same vertices in which two different vertices are adjacent if and only if they are not adjacent in $G$. Let $\chi$ denote the chromatic number, the least number of colours in a proper vertex colouring. Then

$$2 \sqrt{n} \le \chi(G) + \chi(\overline{G}) \le n + 1 \qquad \text{and} \qquad n \le \chi(G) \, \chi(\overline{G}) \le \Bigl( \frac{n + 1}{2} \Bigr)^2.$$

## Expansion

Take a proper colouring of $G$ and one of $\overline{G}$, each with the least number of colours. Two different vertices are adjacent in $G$ or in $\overline{G}$, so they do not have the same pair of colours. This gives $n \le \chi(G) \, \chi(\overline{G})$, and the lower bound for the sum follows from the inequality between the arithmetic and the geometric mean. The upper bound for the sum is proved by induction on $n$, and for $n = 1$ the sum is $2$. Let $n \ge 2$, remove a vertex $v$, and let $G'$ be the remaining graph. Adding $v$ again increases each of the two chromatic numbers by at most $1$. If $v$ has fewer than $\chi(G')$ neighbours in $G$, then $\chi(G) = \chi(G')$. Similarly, if $v$ has fewer than $\chi(\overline{G'})$ neighbours in $\overline{G}$, then $\chi(\overline{G}) = \chi(\overline{G'})$. So if both numbers increase, $v$ has at least $\chi(G')$ neighbours in $G$ and at least $\chi(\overline{G'})$ neighbours in $\overline{G}$, which gives $\chi(G') + \chi(\overline{G'}) \le n - 1$ and the sum for $G$ is at most $n + 1$. If at most one of them increases, the sum for $G$ is at most $n + 1$ by the induction hypothesis. The upper bound for the product follows from that for the sum, again by the inequality between the two means. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Nordhaus and Gaddum for the bounds on the sum and the product, compare the four inequalities with it and give the place.

## Depends on

- [A coloring as a homomorphism to a complete graph](../proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md)

## Proof depends on

None.

## Sources

- E. A. Nordhaus and J. W. Gaddum, "On complementary graphs", *The American Mathematical Monthly* 63 (1956), 175–177 (not read; unverified).
