# Important vertex separators and their number

Let $G$ be a finite simple graph with vertex set $V$, and let $X$ and $Y$ be disjoint subsets of $V$. An *$X$-$Y$ separator* is a set $S \subseteq V \setminus (X \cup Y)$ such that the graph $G - S$ has no path from a vertex of $X$ to a vertex of $Y$. For such a set let $R(S)$ be the set of the vertices that can be reached from $X$ in $G - S$, the vertices of $X$ included.

An $X$-$Y$ separator $S$ is *important* if no proper subset of $S$ is an $X$-$Y$ separator and there is no $X$-$Y$ separator $S'$ with

$$|S'| \le |S| \qquad \text{and} \qquad R(S) \subsetneq R(S').$$

Then for every integer $k \ge 0$ there are at most $4^k$ important $X$-$Y$ separators with at most $k$ elements.

## Expansion

If there is no $X$-$Y$ separator with at most $k$ elements, there is nothing to count. Otherwise let $\lambda \le k$ be the smallest size of an $X$-$Y$ separator. One shows by induction on $2 k - \lambda$ that there are at most $2^{2 k - \lambda}$ important separators with at most $k$ elements. Among the separators of size $\lambda$ choose one, $S^*$, for which $R(S^*)$ is as large as possible. The number of neighbours of a vertex set outside the set is a submodular function, and this gives $R(S^*) \subseteq R(S)$ for every important separator $S$. If $\lambda = 0$, it follows that the empty set is the only important separator. If $\lambda \ge 1$, take a vertex $v \in S^*$. The important separators that contain $v$ come, by removing $v$, from important separators of $G - v$ with at most $k - 1$ elements. Those that do not contain $v$ are important separators for the larger set $R(S^*) \cup \{v\}$ in place of $X$, and for this set there is no separator with at most $\lambda$ elements. So in both cases either nothing is left to count or the number $2 k - \lambda$ becomes smaller. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chen, Liu and Lu, and in the book of Cygan and others, for the bound on the number of important separators, compare the definition, for vertices or for edges, with the statement and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Vertex cuts separating two vertices](../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stvertex-cut.md)
- [Minimum vertex separators by vertex splitting](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/flow-decompositions-separators-and-chain-covers/minimum-vertex-separators.md)

## Sources

- D. Marx, "Parameterized graph separation problems", *Theoretical Computer Science* 351 (2006), 394–406 (not read; unverified).
- J. Chen, Y. Liu and S. Lu, "An improved parameterized algorithm for the minimum node multiway cut problem", *Algorithmica* 55 (2009), 1–13 (not read; unverified).
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015 (not read; unverified).
