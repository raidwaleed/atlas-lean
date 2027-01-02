# Gram factors with a common extremal direction

Let $d\ge1$ be an integer. For each $j$ in a nonempty finite set, let $M_j$ be a real symmetric positive semidefinite matrix of size $m_j\ge1$ and rank at most $d$. Choose a unit eigenvector $v_j\in\mathbb R^{m_j}$ for its largest eigenvalue $\lambda_j$. Write $e_1$ for the first coordinate vector in $\mathbb R^d$.

There are real $d\times m_j$ matrices $P_j$ satisfying, simultaneously for every $j$,

$$
P_j^\top P_j=M_j,\qquad P_j^\top e_1=\sqrt{\lambda_j}\,v_j.
$$

Thus $\|P_j^\top e_1\|^2=\lambda_j$ for all the factors at the same unit vector. The choice of $v_j$ is arbitrary even when the largest eigenvalue is repeated. No condition is placed on products $P_i^\top P_j$ for $i\ne j$.

## Depends on

- [Recording pairwise inner products](../../../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md)
- [Rank of a matrix](../../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Positive definite matrices are positive semidefinite](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md): for the definition of positive semidefiniteness only.
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvalues of a symmetric matrix in decreasing order](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Rank-constrained Gram-matrix realization](../../../../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/performance-estimation-semidefinite-framework/rank-constrained-gram-matrix-realization.md): use the existence assertion for each matrix separately.
- [Eigenvalues of a positive semidefinite matrix are nonnegative](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues-nonneg.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): the real case.
- [Equality with a real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt-eq-iff-eq-sq.md)
- [A Householder reflection maps a vector to a multiple of the first unit vector](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/householder-reflection-maps-a-vector-to-a-multiple-of-e1.md): take the positive multiple of $e_1$ when the vector is nonzero and not already that multiple.

## Expansion

For an initial factor $Q_j$, compare $Q_jv_j$ with $\sqrt{\lambda_j}e_1$. When $\lambda_j>0$, align these vectors by left multiplication and recover the first row from the Gram identity. When $\lambda_j=0$, show that the whole matrix vanishes.

## Sources

Derived here from Gram realization and reflection in a hyperplane.
