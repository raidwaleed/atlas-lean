# The Moore bound for finite connected graphs

Let $G$ be a finite connected simple graph with $n \ge 1$ vertices. Let $\Delta$ be the largest [degree](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md) of a vertex, and let $D$ be the diameter, that is, the largest [distance](../extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md) of two vertices, where the distance is the number of edges of a shortest path. For $n = 1$ both numbers are $0$. Then

$$n \le 1 + \Delta \sum_{j=0}^{D-1} (\Delta - 1)^j.$$

Here the sum is $0$ if $D = 0$, and $(\Delta - 1)^0 = 1$ also for $\Delta = 1$.

## Expansion

Fix a vertex $v$, and let $N_j$ be the set of vertices at distance $j$ from $v$. Then $N_0 = \{v\}$, and $N_1$ has at most $\Delta$ elements. For $j \ge 1$ each vertex in $N_j$ has a neighbour in $N_{j-1}$, so it has at most $\Delta - 1$ neighbours in $N_{j+1}$; and each vertex in $N_{j+1}$ has a neighbour in $N_j$. By induction $N_{j+1}$ has at most $\Delta (\Delta - 1)^j$ elements for $0 \le j < D$. All vertices lie in $N_0, \dots, N_D$, and adding the bounds gives the claim. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hoffman and Singleton and in the book of Biggs for the bound on the number of vertices of a graph with given maximum degree and diameter, compare the statement with it, in particular whether the graph is assumed to be regular, and give the place.

## Depends on

- [Degree at a vertex with finitely many neighbors](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)
- [The infimum of the lengths of connecting walks](../extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md)

## Proof depends on

None.

## Related topics

- [Moore graph](../../algebraic-graph-theory/part-01/is-moore-graph.md)
- [Moore bound for finite regular Cayley graphs](../../../GroupTheory/generation/finite-cayley-and-schreier-graphs/moore-bound-for-finite-cayley-graphs.md)

## Sources

- A. J. Hoffman and R. R. Singleton, "On Moore graphs with diameters 2 and 3", *IBM Journal of Research and Development* 4 (1960), 497–504 (not read; unverified).
- N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993 (not read; unverified).
