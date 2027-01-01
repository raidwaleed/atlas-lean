# Signs of Cayley–Menger determinants

Let $n \ge 1$, and for $0 \le i, j \le n$ let $d_{ij} \ge 0$ be real numbers with $d_{ij} = d_{ji}$ and $d_{ii} = 0$. For indices $1 \le i_1 < \dots < i_k \le n$ with $k \ge 1$ put $i_0 = 0$, and let $D(i_1, \dots, i_k)$ be the determinant of the symmetric matrix with $k + 2$ rows

$$
\begin{pmatrix}
0 & 1 & 1 & \cdots & 1 \\
1 & 0 & d_{i_0 i_1}^2 & \cdots & d_{i_0 i_k}^2 \\
1 & d_{i_1 i_0}^2 & 0 & \cdots & d_{i_1 i_k}^2 \\
\vdots & \vdots & \vdots & \ddots & \vdots \\
1 & d_{i_k i_0}^2 & d_{i_k i_1}^2 & \cdots & 0
\end{pmatrix}.
$$

Then:

1. There are points $p_0, \dots, p_n$ in $\mathbb{R}^n$ with $|p_i - p_j| = d_{ij}$ for all $i, j$ if and only if $(-1)^{k+1} D(i_1, \dots, i_k) \ge 0$ for all $k \ge 1$ and all $1 \le i_1 < \dots < i_k \le n$.
2. There are affinely independent points $p_0, \dots, p_n$ in $\mathbb{R}^n$ with $|p_i - p_j| = d_{ij}$ for all $i, j$ if and only if $(-1)^{k+1} D(1, 2, \dots, k) > 0$ for $k = 1, \dots, n$.

## Expansion

Let $G$ be the symmetric matrix with the entries $g_{ij} = \frac12 (d_{0i}^2 + d_{0j}^2 - d_{ij}^2)$ for $1 \le i, j \le n$. Points with the given distances exist if and only if $G$ is the Gram matrix of $n$ vectors, namely of the vectors $p_i - p_0$; this means that $G$ is positive semidefinite, and the points can be chosen affinely independent if and only if $G$ is positive definite. Row and column operations show that $(-1)^{k+1} D(i_1, \dots, i_k)$ is $2^k$ times the principal minor of $G$ for the indices $i_1, \dots, i_k$. A real symmetric matrix is positive semidefinite if and only if all its principal minors are at least $0$, and by Sylvester's criterion it is positive definite if and only if its leading principal minors are positive. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Blumenthal's book for the conditions on the signs of these determinants, compare the statement with it, in particular which sets of points are tested, and give the place.

## Depends on

None.

## Proof depends on

- [Sylvester's criterion](../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/pos-def-iff-leading-principal-minors-pos.md)
- [Positive definiteness of a Gram matrix and linear independence](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/positive-definiteness-of-a-gram-matrix-and-linear-independence.md)

## Related topics

- [Cayley–Menger formula for the volume of a simplex](../../euclidean-geometry/area-and-volume/simplex-volumes-and-cayley-menger/cayley-menger-volume-formula.md)
- [Schoenberg's Euclidean distance matrix theorem](../metric-embeddings/schoenberg-euclidean-distance-matrix-theorem.md)

## Sources

- L. M. Blumenthal, *Theory and Applications of Distance Geometry*, Oxford University Press, 1953 (not read; unverified).
- K. Menger, “Untersuchungen über allgemeine Metrik”, *Mathematische Annalen* 100 (1928), 75–163 (not read; unverified).
