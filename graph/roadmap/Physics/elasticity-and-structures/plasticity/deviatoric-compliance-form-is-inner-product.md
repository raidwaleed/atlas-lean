# Compliance form on deviatoric stresses is a real inner product

Let $D$ be the real vector space of symmetric trace-free $3\times 3$ matrices
with Frobenius inner product $\langle a,b\rangle_F=\sum_{i,j=1}^3 a_{ij}b_{ij}$.
Let $C\colon D\to D$ be linear, self-adjoint, and positive definite for
$\langle\cdot,\cdot\rangle_F$.

Then the compliance form

$$
\langle a,b\rangle_{C^{-1}}=\langle a,C^{-1}b\rangle_F
\qquad (a,b\in D)
$$

is a real inner product on $D$: it is bilinear, symmetric, and strictly positive
on every nonzero $a\in D$.

## Depends on

- [Deviatoric stresses](deviatoric-return-map-in-the-frobenius-metric/deviatoric-stresses.md)
- [Frobenius inner product as a double contraction](deviatoric-return-map-in-the-frobenius-metric/frobenius-inner-eq-sum-mul.md)
- [Positive-definite real or complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Moving an operator across the inner product](../../../Analysis/operator-theory/symmetric-operators-on-inner-product-spaces/moving-an-operator-across-the-inner-product.md)

## Proof depends on

- [Invertibility and positivity of the deviatoric compliance operator](deviatoric-elastic-operator-invertible.md)

## Sources

- [Return mapping](README.md#sources) for the constitutive convention to be checked.
  The inner-product assertion is derived here.
