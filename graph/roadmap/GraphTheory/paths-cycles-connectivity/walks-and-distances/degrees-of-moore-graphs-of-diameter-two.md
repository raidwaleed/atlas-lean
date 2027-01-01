# Degrees of Moore graphs of diameter two

Let $G$ be a finite simple graph of diameter $2$ and girth $5$, that is, a [Moore graph](../../algebraic-graph-theory/part-01/is-moore-graph.md) of diameter $2$. So $G$ is connected, the largest distance of two vertices is $2$, and a shortest cycle has $5$ edges. Then all vertices of $G$ have the same [degree](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md) $k$, the graph has $k^2 + 1$ vertices, and

$$k \in \{2, 3, 7, 57\}.$$

## Expansion

Let $u$ and $v$ be distinct vertices that are not adjacent. Map each neighbour of $u$ to itself if it is a neighbour of $v$, and otherwise to its common neighbour with $v$. As there are no cycles with three or four edges, this map into the set of neighbours of $v$ is well defined and injective, so the degree of $u$ is at most the degree of $v$, and by exchanging $u$ and $v$ the degrees are equal. The complement of $G$ is connected, because otherwise $G$ would be a star or contain a cycle with three or four edges. So all degrees are equal to one number $k$, and counting from a vertex gives $1 + k + k(k-1)$ vertices. The adjacency matrix $A$ satisfies $A^2 + A - (k-1) I = J$, where $I$ is the identity matrix and $J$ is the matrix in which all entries are $1$. So the vector in which all entries are $1$ is an eigenvector of $A$ with eigenvalue $k$, and the other $k^2$ eigenvalues are roots of $x^2 + x - (k-1)$. As the trace of $A$ is $0$, the numbers $a$ and $b$ of these $k^2$ eigenvalues that are equal to the larger and to the smaller root satisfy $(a - b) \sqrt{4k - 3} = k^2 - 2k$. Either $k = 2$, or $\sqrt{4k-3}$ is an integer; in the second case it divides $15$, and as $k \ge 2$, this leaves $k = 3$, $7$ and $57$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hoffman and Singleton for the theorem on Moore graphs of diameter two, compare the statement with it, in particular the definition of these graphs, and in the article of Singleton for the proof that they are regular, and give the places.

## Depends on

- [Moore graph](../../algebraic-graph-theory/part-01/is-moore-graph.md)
- [Degree at a vertex with finitely many neighbors](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)

## Proof depends on

None.

## Related topics

- [Petersen graph](../../algebraic-graph-theory/part-01/petersen-graph.md)
- [The Moore bound for finite connected graphs](moore-bound.md)

## Sources

- A. J. Hoffman and R. R. Singleton, "On Moore graphs with diameters 2 and 3", *IBM Journal of Research and Development* 4 (1960), 497–504 (not read; unverified).
- R. Singleton, "There is no irregular Moore graph", *American Mathematical Monthly* 75 (1968), 42–43 (not read; unverified).
