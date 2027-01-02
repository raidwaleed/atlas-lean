# Determinant and scalars of a mod-three section

Put $u=\sqrt{-2}$, $A=\mathbb Z[u]$ and $G=\mathrm{GL}_2(\mathbb F_3)$. Let $\Psi:G\to\mathrm{GL}_2(A)$ be any group homomorphism whose reduction under $u\mapsto-1$ is the identity on $G$. For every $g\in G$ the determinant of $\Psi(g)$ is the sign in $\{1,-1\}$ lifting $\det g$. Moreover $\Psi(-I)=-I$ and the only elements with scalar image are $I$ and $-I$.

## Depends on

- [A section of reduction for two-by-two matrices over the field of three elements](explicit-section-of-reduction-modulo-three.md), for the reduction convention only; no condition on the image in a particular matrix monoid is needed.
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md), here the field of three elements.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), here the two terms of a two-by-two determinant.
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [Every unit of the quadratic ring is a sign](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/the-ring-2/unit-val-complete.md)
- Multiplicativity of the determinant (Mathlib, `Matrix.det_mul`), in particular for a matrix and its inverse.
- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)

## Expansion

Check both signs under the specified reduction. For $Z=\Psi(-I)$ use $Z^2=I$ and determinant one to obtain $(\operatorname{tr} Z)Z=2I$. Work over the fraction field before reducing the resulting scalar matrix. In the converse direction reduction preserves scalar matrices.

## Sources

- The statement and argument are derived here.
