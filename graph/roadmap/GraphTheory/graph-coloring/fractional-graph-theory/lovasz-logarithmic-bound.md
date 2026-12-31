# Lovász's bound of the chromatic number by the fractional chromatic number

Let $G$ be a finite simple graph with at least one vertex. Let $\chi(G)$ be its chromatic number, the least number of colours in a proper vertex colouring, let $\chi^*(G)$ be its [fractional chromatic number](../part-01/fractional-coloring/frac-chromatic-number.md), and let $\alpha(G) \ge 1$ be the largest number of pairwise nonadjacent vertices of $G$. Then, with the natural logarithm,

$$\chi(G) \le \bigl( 1 + \ln \alpha(G) \bigr) \, \chi^*(G).$$

## Expansion

Colour $G$ greedily: as long as there are uncoloured vertices, choose a largest set of pairwise nonadjacent uncoloured vertices, and give all its vertices a new colour. Assign to each vertex $v$ the price $p(v) = 1 / m$, where $m$ is the number of the vertices that get their colour in the same step as $v$. Then the sum of all prices is the number of colours used. Let $S$ be a nonempty set of $s$ pairwise nonadjacent vertices, listed in the order in which they are coloured. When the $j$-th of them is coloured, at least $s - j + 1$ vertices of $S$ are still uncoloured before the step, so its price is at most $1 / (s - j + 1)$. Therefore the sum of the prices in $S$ is at most $1 + \frac12 + \dots + \frac1s \le 1 + \ln s \le 1 + \ln \alpha(G)$. For a fractional colouring $f$ of weight $w$ it follows that $\sum_v p(v) \le \sum_S f(S) \sum_{v \in S} p(v) \le (1 + \ln \alpha(G)) \, w$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lovász for the bound on the ratio of integral and fractional covers, compare the statement for the cover of the vertices by independent sets with it and give the place.

## Depends on

- [Fractional chromatic number](../part-01/fractional-coloring/frac-chromatic-number.md)
- [A coloring as a homomorphism to a complete graph](../proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md), for proper vertex colourings

## Proof depends on

None.

## Sources

- L. Lovász, "On the ratio of optimal integral and fractional covers", *Discrete Mathematics* 13 (1975), 383–390 (not read; unverified).
- E. R. Scheinerman and D. H. Ullman, *Fractional Graph Theory: A Rational Approach to the Theory of Graphs*, Wiley, 1997 (not read; unverified).
