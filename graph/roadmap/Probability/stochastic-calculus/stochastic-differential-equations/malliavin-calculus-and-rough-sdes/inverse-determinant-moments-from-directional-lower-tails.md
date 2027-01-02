# Inverse determinant moments from directional lower tails

Let $C$ be a random real symmetric positive semidefinite $n\times n$ matrix, $n\ge1$, and $J$ an almost surely invertible random real matrix of the same size. Assume $\|C\|$ and $\|(J^{\mathsf T})^{-1}\|$ have moments of all positive orders for the Euclidean operator norm. Suppose for every $q>0$ there is $A_q$ such that

$$
\sup_{|v|=1}P(v^{\mathsf T}Cv\le r)\le A_q r^q\qquad (0<r<1).
$$

Then $P(\lambda_{\min}(JCJ^{\mathsf T})\le r)\le B_q r^q$ for every $q>0$ and $0<r<1$. In particular $JCJ^{\mathsf T}$ is almost surely invertible and its reciprocal determinant has finite moments of all positive orders. No independence is assumed.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [The operator norm as the infimum of uniform bounds](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)
- [Smallest eigenvalue](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-min.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)
- [Markov's inequality](../../realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Determinant of a matrix product](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-mul.md)
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)

## Expansion

Truncate the norm of $C$ at $r^{-1}$ and take a deterministic sphere net of radius $r^2$ before using the directional estimate. Use the inverse transpose norm to pass to the congruence. Bound the determinant below by the smallest eigenvalue to the power $n$, then integrate the tail.

## Sources

- The statement and argument are derived here.
