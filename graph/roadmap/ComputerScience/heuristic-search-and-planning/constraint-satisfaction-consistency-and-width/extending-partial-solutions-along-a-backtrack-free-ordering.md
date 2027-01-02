# Extending partial solutions along a backtrack-free ordering

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md) with finitely many variables, give each variable $x$ a finite domain $\mathrm{dom}(x)$ of values, and let $d$ be a [backtrack-free](backtrack-free.md) ordering of the variables within these domains. Let $m \ge 0$ be an integer. Every [partial solution](is-partial-solution.md) of $P$ within the domains that assigns exactly the variables in the first $m$ positions of $d$ (all variables, if there are at most $m$) extends to a [solution](../ac-3-algorithm/is-solution.md) of $P$ within the domains: some solution gives every assigned variable the value that it already has.

In particular, for $m = 0$, $P$ has a solution within the domains. A search along $d$ that extends a partial solution by one variable at a time finds one without backtracking.

## Proof sketch

If some variable is not yet assigned, take the first one in the order $d$. Since $d$ is backtrack-free, the partial solution extends to a partial solution that also assigns this variable. After finitely many such steps all variables are assigned, and a partial solution that assigns all variables is a solution.

## Related topics

- [Freuder's theorem on backtrack-free orderings](freuder-strong-consistency-gives-backtrack-free-search.md): strong consistency above the width of an ordering makes it backtrack-free.

## Sources

- V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992) 32–44, Theorem 1 and the argument after it (pp. 36–37), attributed there to E. C. Freuder, *A sufficient condition for backtrack-free search*, J. ACM 29 (1982) 24–32 (not read; unverified), for the search without backtracking. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
