# An injective holomorphic map between open sets of equal dimension has nonzero complex Jacobian

Let $n\ge1$, let $U\subseteq\mathbb C^n$ be open, and let $F=(F_1,\ldots,F_n):U\to\mathbb C^n$ be holomorphic and one-to-one. At every $a\in U$,

$$J_F(a)=\det\!\left(\frac{\partial F_i}{\partial z_j}(a)\right)_{1\le i,j\le n}\ne0.$$

This is the determinant of the complex-linear derivative, not the determinant of its $2n$-dimensional real matrix. Source and target have the same complex dimension; surjectivity is not assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity is needed here.

## Proof depends on

- [An injective holomorphic map between open sets of equal finite complex dimension has injective derivative](injective-derivative-in-equal-dimensions.md): the complex-linear derivative of $F$ at $a$ is one-to-one. Its matrix in the standard basis is $(\partial F_i/\partial z_j(a))$.
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md): if $J_F(a)$ were zero, some nonzero vector would be sent to zero by this matrix.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=43), version 4.5 (December 9, 2026), §1.6, Theorem 1.6.6, pp. 43–45.
