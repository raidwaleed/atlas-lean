# Maximum likelihood estimate of a Gaussian graphical model on a decomposable graph

Let $G$ be a simple graph on a nonempty finite set $\iota$. Suppose that $G$ is decomposable, in the following form: its maximal cliques can be listed as $C_1, \dots, C_m$ such that for each $j = 2, \dots, m$ the set $D_j = C_j \cap (C_1 \cup \dots \cup C_{j-1})$ is contained in $C_i$ for some $i < j$. Fix such a list. The sets $D_j$ may be empty.

Let $S$ be a real symmetric $\iota \times \iota$ matrix, for example the second-moment matrix of a sample. For $A \subseteq \iota$ let $S_A$ be the submatrix of $S$ with rows and columns in $A$, and for a matrix $B$ with rows and columns in $A$ let $[B]^{\iota}$ be the $\iota \times \iota$ matrix that agrees with $B$ on $A \times A$ and is zero elsewhere. Suppose that $S_{C_j}$ is [positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md) for every $j$. Then the matrix

$$\hat{K} = \sum_{j=1}^{m} \bigl[ (S_{C_j})^{-1} \bigr]^{\iota} - \sum_{j=2}^{m} \bigl[ (S_{D_j})^{-1} \bigr]^{\iota}$$

is positive definite and [supported on](is-supported-on.md) $G$, and it is the unique maximizer of the [Gaussian log-likelihood](gauss-log-lik.md) $\log \det K - \operatorname{tr}(S K)$ over the real symmetric positive definite matrices $K$ supported on $G$. Moreover

$$\det \hat{K} = \frac{\prod_{j=2}^{m} \det S_{D_j}}{\prod_{j=1}^{m} \det S_{C_j}} .$$

Terms with $D_j = \emptyset$ are read as the zero matrix in the first formula and as $1$ in the second.

## Expansion

Add the cliques one at a time. Let $A = C_1 \cup \dots \cup C_{j-1}$, and let $K_A$ be the matrix built from the first $j - 1$ cliques. By induction it is positive definite, and its inverse agrees with $S$ on each of these cliques, so in particular on $D_j$. Put $R = C_j \setminus D_j$. The block formula for the inverse of $S_{C_j}$ shows that the quadratic form of the next matrix is that of $K_A$ plus $(x_R - M x_{D_j})^{\mathsf T} N (x_R - M x_{D_j})$, where $M = S_{R D_j} (S_{D_j})^{-1}$ and $N$ is the inverse of the Schur complement $S_R - M S_{D_j R}$. So the next matrix is positive definite, its inverse extends the inverse of $K_A$ and agrees with $S$ on $C_j$, and its determinant is $\det K_A \cdot \det S_{D_j} / \det S_{C_j}$. At the end the inverse of $\hat{K}$ agrees with $S$ on the diagonal and on the edges, and Dempster's criterion shows that $\hat{K}$ is the unique maximizer. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chapter 5 of Lauritzen's book for the maximum likelihood estimate in decomposable models, compare the statement with it and give the place.

## Depends on

- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Matrix supported on the edges of a graph](is-supported-on.md)
- [Gaussian log-likelihood of a precision matrix](gauss-log-lik.md)

## Proof depends on

- [Dempster's covariance-selection MLE](gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Uniqueness of Dempster's MLE](eq-of-gauss-log-lik-eq.md)

## Sources

- S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, Chapter 5 (not read; unverified).
