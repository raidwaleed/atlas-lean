# Freuder's theorem on backtrack-free orderings

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md) with finitely many variables, and give each variable $x$ a finite domain $\mathrm{dom}(x)$ of values. Let $d$ be an ordering of the variables, and let $w$ be its [width](constraint-graphs-and-orderings/order-width.md): the maximum, over all variables, of the number of their neighbours in the [constraint graph](constraint-graphs-and-orderings/simple-constraint-graph.md) that precede them in $d$ ($0$ if there are no variables). Let $k > w$ be an integer.

If $P$ is [strongly $k$-consistent](strongly-kconsistent.md) within these domains, then $d$ is [backtrack-free](backtrack-free.md) within them: for every variable $y$, every [partial solution](is-partial-solution.md) that assigns exactly the variables placed before $y$ extends to a partial solution that also assigns $y$ a value of $\mathrm{dom}(y)$.

In other words, a search that assigns the variables in the order $d$, giving each variable a value of its domain that satisfies every constraint on the variables assigned so far, also a constraint of a variable with itself, never reaches a variable without such a value.

For the extension of a partial solution along $d$ to a [solution](../ac-3-algorithm/is-solution.md) of $P$, see [Extending partial solutions along a backtrack-free ordering](extending-partial-solutions-along-a-backtrack-free-ordering.md).

## Sources

- V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992) 32–44, Theorem 1 and the argument after it (pp. 36–37), attributed there to E. C. Freuder, *A sufficient condition for backtrack-free search*, J. ACM 29 (1982) 24–32 (not read; unverified). Kumar states the existence of a backtrack-free order when $k$ exceeds the width of the graph; the argument shows that every ordering of width $w < k$ is one. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
