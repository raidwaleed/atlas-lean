# Bases of the transportation problem and spanning trees of the complete bipartite graph

Let $m, n \ge 1$ be integers. The transportation problem with $m$ sources and $n$ destinations has one real variable $x_{ij}$ for each cell $(i, j)$, $1 \le i \le m$, $1 \le j \le n$, and the equality constraints

$$\sum_{j=1}^n x_{ij} = a_i \quad (1 \le i \le m), \qquad \sum_{i=1}^m x_{ij} = b_j \quad (1 \le j \le n).$$

Let $A \in \mathbb{R}^{(m+n) \times mn}$ be the matrix of these constraints. Its column for the cell $(i, j)$ is $A_{ij} = (e_i, f_j) \in \mathbb{R}^m \times \mathbb{R}^n$, where $e_1, \dots, e_m$ and $f_1, \dots, f_n$ are the standard unit vectors.

Let $K_{m,n}$ be the complete bipartite graph with vertices $s_1, \dots, s_m$ and $t_1, \dots, t_n$ and with an edge $s_i t_j$ for each cell $(i, j)$. For a set $B$ of cells, let $G_B$ be the graph that has all these $m + n$ vertices and the edges $s_i t_j$ with $(i, j) \in B$. Then the following are equivalent.

1. The columns $A_{ij}$, $(i, j) \in B$, form a [basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md) of the column space of $A$.
2. $G_B$ is a [spanning tree](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md) of $K_{m,n}$.

## Expansion

Multiply the rows of the destinations by $-1$. This changes neither the rank of $A$ nor the rank of a set of its columns, and it turns $A$ into the oriented incidence matrix of $K_{m,n}$, with each edge directed from its source to its destination. So the columns of $B$ have rank $m + n - c$, where $c$ is the number of connected components of $G_B$, and $A$ has rank $m + n - 1$, because $K_{m,n}$ is connected. The columns of $B$ are a basis of the column space if and only if their number and their rank are both $m + n - 1$, that is, if and only if $G_B$ is connected and has $m + n - 1$ edges. For a graph with $m + n$ vertices this means that it is a tree. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dantzig's book for the theorem on the bases of the transportation problem, compare the statement with it and give the place.

## Depends on

- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Spanning tree](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Proof depends on

- [Oriented incidence matrix of a multigraph](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/oriented-incidence.md)
- [Rank of the oriented incidence matrix](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/rank-oriented-incidence.md)
- [Complete bipartite graphs with nonempty parts are connected](../../../../GraphTheory/graph-families-and-operations/bipartite-graphs/connected-complete-bipartite-graph.md)
- [Tree (undirected simple graph)](../../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)

## Sources

- G. B. Dantzig, *Linear Programming and Extensions*, Princeton University Press, 1963 (not read; unverified).
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (not read; unverified).
