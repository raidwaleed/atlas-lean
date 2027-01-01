# Ramanujan graphs

A finite simple graph $G$ is *Ramanujan of degree $d$*, for a natural number $d$, if it is connected and $d$-regular and every eigenvalue $\lambda$ of its real adjacency matrix, counted with multiplicity, other than $d$ and $-d$ satisfies $|\lambda| \le 2\sqrt{d-1}$ (with $\sqrt{d - 1}$ read as $0$ when $d = 0$).

## Remarks

A $d$-regular bipartite graph is *bipartite Ramanujan* when every eigenvalue except the largest and the smallest, in decreasing order with multiplicity, has absolute value at most $2\sqrt{d-1}$: [Is Bipartite Ramanujan](../../../graph-families-and-operations/expansion-and-mixing/expander-graphs/is-bipartite-ramanujan.md). The [Alon-Boppana bound](../../../graph-families-and-operations/expansion-and-mixing/expander-graphs/alon-boppana.md) states that the spectral parameter of large $d$-regular graphs is at least $2\sqrt{d-1}/d - o(1)$. So for fixed $d \ge 3$ the threshold $2\sqrt{d-1}$ cannot be lowered for an infinite family of connected non-bipartite $d$-regular graphs whose number of vertices tends to infinity. For a bipartite graph this bound gives nothing here: the eigenvalue $-d$ already makes the spectral parameter $1$, and the definitions on this page leave that eigenvalue out. But the test vector in its proof is orthogonal to the constant vectors, so the same argument bounds the second largest eigenvalue $\lambda_2$ itself: for fixed $d \ge 2$ and $d$-regular graphs whose number of vertices tends to infinity, $\liminf \lambda_2 \ge 2\sqrt{d-1}$. If the graphs are connected and have at least three vertices, $\lambda_2$ is neither $d$ nor $-d$. So for every fixed $d \ge 2$ the threshold $2\sqrt{d-1}$ cannot be lowered for infinite families of connected $d$-regular graphs, bipartite or not.

For $d \ge 3$ this bound is attained: there is an infinite family of $d$-regular bipartite Ramanujan graphs, [by a theorem of Marcus, Spielman and Srivastava](every-bipartite-graph-has-a-ramanujan-two-lift.md), and these graphs have $\lambda_2 \le 2\sqrt{d-1}$. So $2\sqrt{d-1}$ is the smallest possible asymptotic bound for $\lambda_2$ in any infinite family of $d$-regular graphs. The spectrum of a $d$-regular bipartite graph is symmetric and, if the graph has at least one vertex, its smallest eigenvalue is $-d$.

## Sources

- Alexander Lubotzky, Ralph Phillips, Peter Sarnak, "Ramanujan graphs", Combinatorica 8(3) (1988).
- Adam W. Marcus, Daniel A. Spielman, Nikhil Srivastava, "Interlacing families I: bipartite Ramanujan graphs of all degrees", Annals of Mathematics 182(1) (2015); arXiv:1304.4132.
