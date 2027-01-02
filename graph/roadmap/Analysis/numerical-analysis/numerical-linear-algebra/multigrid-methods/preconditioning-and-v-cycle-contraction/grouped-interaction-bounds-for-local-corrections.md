# Sharp bounds for local corrections with grouped interactions

Let $I$ be a nonempty finite set with a partition $\mathcal G$ into nonempty groups. For each $G\in\mathcal G$, let $M_G=(m_{ij})_{i,j\in G}$ be a real symmetric matrix with nonnegative entries. Write $\rho(M_G)$ for the largest absolute value of its eigenvalues.

Let $V$ and the spaces $X_i$ for $i\in I$ be finite-dimensional real inner product spaces. For each $i$ let $R_i:X_i\to V$ be linear with adjoint $R_i^*$. Use the norms induced by the respective inner products. Suppose that for every $G\in\mathcal G$, all $i,j\in G$ and all $x\in X_i$, $y\in X_j$,

$$
|\langle R_i x,R_j y\rangle_V|\le m_{ij}\|x\|\,\|y\|.
$$

No bound is required between different groups. The sum of local corrections $T=\sum_{i\in I} R_iR_i^*$ satisfies

$$
\langle Tu,u\rangle_V\le \left(\sum_{G\in\mathcal G}\rho(M_G)\right)\|u\|^2
\qquad (u\in V).
$$

If each $M_G$ is also positive semidefinite, meaning $v^\top M_G v\ge 0$ for all $v\in\mathbb R^G$, the bound is sharp for these prescribed matrices. With $d=\max_{G\in\mathcal G}|G|$, there are maps satisfying the hypotheses with $X_i=\mathbb R$ and $V=\mathbb R^d$ in the Euclidean norms for which equality holds at a unit vector.

## Depends on

- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Matrix Spectral Radius](../../../../../Biology/systems-biology/gene-regulatory-network-dynamics/decomposable-multilayer-network-centralities/matrix-spectral-radius.md): the spectral radius of a real matrix is taken over its complexification.
- [Positive definite matrices are positive semidefinite](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md): for the definition of positive semidefiniteness only.
- [Column of a matrix as a Euclidean vector](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/col-vec.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Adjoint preserves the operator norm](../../../../operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md): an alternative way to pass from a group sum map to its adjoint.
- [Eigenbasis expansion of the quadratic form of a self-adjoint operator](../../../../operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/inner-self-apply-eq-expansion.md)
- [Rank-constrained Gram-matrix realization](../../../../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/performance-estimation-semidefinite-framework/rank-constrained-gram-matrix-realization.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): the real case.
- [Hotelling's characterization of the principal axes](../../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md): use $k=0$ on the nonzero vector of norms, after numbering the indices of the group.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Eigenvalues of a positive semidefinite matrix are nonnegative](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues-nonneg.md)
- [Rank of a product of matrices](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-matrix-product/rank-of-a-product.md): write $M_G=M_G I$ to bound its rank by $|G|$.
- [Gram factors with a common extremal direction](gram-factors-with-a-common-extremal-direction.md): choose the same first coordinate vector in $\mathbb R^d$ for every group.

## Expansion

For the upper bound take $x_i=R_i^*u$ in one group and estimate the squared norm of $\sum_{i\in G}R_i x_i$ using the vector of lengths $\|x_i\|$. For sharpness use the columns of the aligned factors as the images of $1$ under the local maps. Check why entrywise nonnegativity is needed even when the matrices are positive semidefinite.

## Sources

- Mathlib, [adjoints](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L108-L116) and [positive semidefinite matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L60-L63), for definitions only. The grouped bound and its sharpness are derived here.
