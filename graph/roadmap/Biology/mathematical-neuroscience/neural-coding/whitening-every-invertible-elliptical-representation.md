# Whitening every invertible elliptical representation

Let $d\ge 1$ and let the random stimulus $S\in\mathbb R^d$ have an elliptically symmetric law about zero. Write $S=AZ$, where $A$ is an invertible real $d\times d$ matrix and $Z$ has the same law as $OZ$ for every orthogonal matrix $O$. Suppose $E\|S\|^2 < \infty$ and the uncentered second-moment matrix $\Sigma=E[SS^{\mathsf T}]$ is positive definite.

There exists an invertible real $d\times d$ matrix $W$ with

$$W\Sigma W^{\mathsf T}=I_d.$$

For every such whitening matrix, $X=WS$ is spherically symmetric about zero and $E[XX^{\mathsf T}]=I_d$. More precisely, for $a=E\|Z\|^2/d$ one has $0 < a < \infty$, and $X$ has the same law as $Z/\sqrt a$.

For every filter $w\in\mathbb R^d$, the transformed filter $u=(W^{-1})^{\mathsf T}w$ satisfies

$$u\cdot X=w\cdot S,\qquad \|u\|^2=w^{\mathsf T}\Sigma w,\qquad W^{-1}u=\Sigma w.$$

Neither Gaussianity of the stimulus nor symmetry of $W$ is required.

## Depends on

- [Elliptical symmetry of a law](../consistency-of-the-spike-triggered-average/is-elliptical.md): the representation by an invertible linear map.
- [Spherical symmetry of a law](../consistency-of-the-spike-triggered-average/is-spherical.md): invariance under all orthogonal transformations.
- [Uncentered second-moment matrix](../consistency-of-the-spike-triggered-average/cov-matrix.md): the matrix used for whitening.
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md): strict positivity of the quadratic form on nonzero vectors.

## Proof depends on

- [Positive-definite matrices are congruent to the identity](../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/exists-is-unit-transpose-mul-mul-eq-one.md): existence of a whitening matrix.
- [Criteria for an orthogonal matrix](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/plane-symmetry-groups/criteria-for-a-real-orthogonal-matrix.md): orthogonality of $\sqrt a\,WA$.
- [Change of variables for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): second moments under transformations preserving the law.

## Expansion

Separate the scalar second moment of a spherical law from the common distribution and filter identities for all whitenings.

## Sources

- L. Paninski, *Convergence properties of three spike-triggered analysis techniques*, Network: Comput. Neural Syst. 14 (2003), 437–464, Theorem 1 (not read; unverified), for the elliptical stimulus setting. The formulation for every whitening matrix and the transformed filter identities are derived here.
