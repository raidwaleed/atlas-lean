# Nonscalar traces from squares and cubes

Put $u=\sqrt{-2}$, $A=\mathbb Z[u]$ and $G=\mathrm{GL}_2(\mathbb F_3)$. Let $\Psi:G\to\mathrm{GL}_2(A)$ be any group homomorphism whose reduction under $u\mapsto-1$ is the identity on $G$. Let $g$ be nonscalar, write $d\in\{1,-1\}$ for the sign lifting $\det g$ and $t\in\{0,1,-1\}$ for the representative of $\operatorname{tr}g$. Then

$$\operatorname{tr}\Psi(g)=\begin{cases}0 & t=0,\\ t & t\ne0,\ d=1,\\ -t u & t\ne0,\ d=-1.\end{cases}$$

In particular no choice of a complex embedding enters the sign of the last case.

## Depends on

- [A section of reduction for two-by-two matrices over the field of three elements](explicit-section-of-reduction-modulo-three.md), for the reduction convention only; no condition on the image in a particular matrix monoid is needed.
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md), here the field of three elements.
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), here the two terms of a two-by-two determinant.

## Proof depends on

- [Determinant and scalars of a mod-three section](determinant-and-scalars-of-a-mod-three-section.md)
- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- Multiplicativity of the determinant (Mathlib, `Matrix.det_mul`), in particular for a matrix and its inverse.

## Expansion

Check the reduction convention in the last case. With trace zero, lift the scalar square. With determinant one and nonzero trace, lift the scalar cube and compare the coefficients of the identity and of the matrix. With determinant minus one and nonzero trace, first apply the trace-zero case to the square, then determine the square root by reduction.

## Sources

- The statement and argument are derived here.
