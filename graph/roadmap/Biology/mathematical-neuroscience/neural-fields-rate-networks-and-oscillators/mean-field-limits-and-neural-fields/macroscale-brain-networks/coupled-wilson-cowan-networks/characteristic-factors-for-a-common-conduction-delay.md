# Characteristic factors for a common conduction delay

Consider the $N$-region delayed Wilson–Cowan connectome at the
[uniform equilibrium](linearization-and-characteristic-determinant-at-a-uniform-delayed-equilibrium.md)
with constant uniform drives and coupling matrix $C$ of common row sum $c_0$. Let $a,b,c,d,g$ be the
coefficients of the linearization there and $\chi$ its characteristic determinant. Suppose every
conduction delay equals the same $\tau>0$.

Let $\mu_1,\ldots,\mu_N$ be the eigenvalues of $C$ over $\mathbb C$, repeated according to their
multiplicities as roots of $\det(zI_N-C)$, where $I_N$ is the identity matrix on the $N$ regions.
For every $\lambda\in\mathbb C$,

$$
\chi(\lambda)=\prod_{m=1}^N f_{\mu_m}(\lambda),\qquad
f_\mu(\lambda)=(\lambda-a)(\lambda-d)-bc-g\mu e^{-\lambda\tau}(\lambda-d).
$$

This includes $\lambda=d$ and does not require $C$ to be symmetric or diagonalizable.
One of the eigenvalues is $c_0$. The factor $f_{c_0}$ is the characteristic determinant of the
linearization restricted to perturbations equal in all regions. Thus a nonzero spatially uniform
exponential mode with exponent $\lambda$ exists exactly when $f_{c_0}(\lambda)=0$.

## Depends on

- [Linearization and characteristic determinant at a uniform delayed equilibrium](linearization-and-characteristic-determinant-at-a-uniform-delayed-equilibrium.md): the equilibrium, coefficients, exponential modes and $\chi$.
- [Eigenvalues of a linear map](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Characteristic polynomial of an operator](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md): multiplicity over $\mathbb C$.

## Proof depends on

- [Schur decomposition of a complex square matrix](../../../../../../LinearAlgebra/matrix-decompositions/schur-decomposition/exists-unitary-group-is-upper-triangular.md): one triangularizing basis for both populations.
- [The determinant of a linear map is the determinant of its matrix in any basis](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)
- [Eigenvalues are the roots of the characteristic polynomial](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Leibniz formula for the determinant](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the product of diagonal block determinants for a block upper triangular matrix.
- [Determinant of a two-by-two matrix](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-fin-two.md)
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md): the two uniform amplitudes.

## Informally uses

- [Eigenmode block-diagonalization of a diffusively coupled Wilson–Cowan network](wilson-cowan-network-eigenmode-block-diagonalization.md): the analogous reduction for symmetric diffusive coupling without delay.

## Sources

The factorization is derived here from the characteristic determinant of the delayed connectome.
