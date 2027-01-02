# Spectral decomposition of a square matrix

Let $A$ be an $n \times n$ complex matrix, and let $\lambda_1, \dots, \lambda_p$ be the distinct roots of its characteristic polynomial, that is, its eigenvalues listed without repetition. Let $P_i$ be the [spectral projector](spectral-projectors.md) of $A$ associated with $\lambda_i$: the projector onto the maximal generalized eigenspace of $\lambda_i$ along the sum of the others. Put $D_i = (A - \lambda_i I)P_i$, and let $l_i$ be the index of $\lambda_i$, the least $l$ such that $\operatorname{Null}(A - \lambda_i I)^l$ contains $\operatorname{Null}(A - \lambda_i I)^k$ for every $k$.

Then $D_i$ is nilpotent of index $l_i$: $l_i$ is the least positive integer $k$ with $D_i^k = 0$. Moreover

$$A = \sum_{i=1}^p (\lambda_i P_i + D_i),$$

and for all $i, j$ and all integers $k \ge 0$,

$$P_i D_j = D_j P_i = \delta_{ij} D_i, \qquad A P_i = P_i A = \lambda_i P_i + D_i, \qquad A^k P_i = P_i A^k = (\lambda_i I + D_i)^k P_i .$$

Here $\delta_{ij}$ is $1$ for $i = j$ and $0$ otherwise. The matrix $A$ need not be diagonalizable.

## Sources

- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011, Section 1.8.2, Theorem 1.3 and equations (1.21)–(1.23). The book prints (1.21) as $P_i D_j = D_j P_i = \delta_{ij} P_i$; the correct right-hand side is $\delta_{ij} D_i$, since $P_i D_i = (A - \lambda_i I)P_i^2 = D_i$. <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
