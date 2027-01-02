# Invertibility and positivity of the deviatoric compliance operator

Let $D$ be the real vector space of symmetric trace-free $3\times 3$ matrices
with Frobenius inner product $\langle a,b\rangle_F=\sum_{i,j=1}^3 a_{ij}b_{ij}$.
Let $C\colon D\to D$ be linear, self-adjoint, and positive definite for
$\langle\cdot,\cdot\rangle_F$: $\langle Ca,b\rangle_F=\langle a,Cb\rangle_F$
for all $a,b\in D$, and $\langle a,Ca\rangle_F>0$ for every nonzero $a\in D$.

Then $C$ is invertible on $D$, and its inverse $C^{-1}\colon D\to D$ is linear,
self-adjoint, and positive definite for $\langle\cdot,\cdot\rangle_F$.

## Depends on

- [Deviatoric stresses](deviatoric-return-map-in-the-frobenius-metric/deviatoric-stresses.md)
- [Frobenius inner product as a double contraction](deviatoric-return-map-in-the-frobenius-metric/frobenius-inner-eq-sum-mul.md)
- [Moving an operator across the inner product](../../../Analysis/operator-theory/symmetric-operators-on-inner-product-spaces/moving-an-operator-across-the-inner-product.md)

## Proof depends on

- [Rank-nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md),
  to turn injectivity of $C$ on the finite-dimensional space $D$ into bijectivity.

## Sources

- [Return mapping](README.md#sources) for the constitutive convention to be checked.
  Invertibility, self-adjointness, and positivity of $C^{-1}$ are derived here.
