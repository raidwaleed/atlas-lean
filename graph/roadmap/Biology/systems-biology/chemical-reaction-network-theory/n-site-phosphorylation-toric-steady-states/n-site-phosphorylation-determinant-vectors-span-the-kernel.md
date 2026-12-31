# The determinant vectors and the two singleton vectors form a kernel basis

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive rates, its [determinant data](n-site-phosphorylation-determinants.md) $D$ and $D_{\ell(j)}$, its [determinant vectors](n-site-phosphorylation-determinant-vectors.md) $b^1,\dots,b^n$, and the vectors $w^1,\dots,w^n$ of the page on the [kernel of $\Sigma_n$](kernel-of-the-n-site-phosphorylation-rate-matrix.md), each positive on its block and $0$ elsewhere.

1. $D\ne0$.
2. $b^j=D\,w^j$ for $1\le j\le n$.

So $D,D_j,D_{n+j+1},D_{2n+j+2}$ are nonzero and have the sign of $D$ for $1\le j\le n$, the support of $b^j$ is exactly the block $I_j$, and $b^1,\dots,b^n,e_{n+1},e_{2n+2}$ form a basis of $\ker\Sigma_n$.

## Depends on

- [Determinant data for the n-site phosphorylation system](n-site-phosphorylation-determinants.md)
- [Determinant vectors for the n-site phosphorylation system](n-site-phosphorylation-determinant-vectors.md)
- [The kernel of the complex-to-species rate matrix of the n-site phosphorylation system](kernel-of-the-n-site-phosphorylation-rate-matrix.md)

## Proof depends on

- [The kernel of the complex-to-species rate matrix of the n-site phosphorylation system](kernel-of-the-n-site-phosphorylation-rate-matrix.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the linearity of the determinant in one column and its vanishing for two equal columns
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md), for item 1

## Expansion

Compare the statement with the proof steps in Section 4.3 of the article cited below.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, <https://doi.org/10.1007/s11538-011-9685-x>, Section 4 (not read; unverified): background, for the signs of these determinants.
- The statement in this form and its proof are derived here.
