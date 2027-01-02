# Partial derivatives and Wronskians on lines of positive direction

Let $m\ge 1$ be an integer and $h,g\in\mathbb R[z_1,\ldots,z_m]$. Write $\partial_j$ for
formal differentiation in $z_j$ and put $A_j=g\,\partial_j h-h\,\partial_j g$ for
$1\le j\le m$. For $x\in\mathbb R^m$ and $v\in\mathbb R^m$ with $v_j>0$ for all $j$,
set $H(t)=h(x+tv)$ and $G(t)=g(x+tv)$. Their univariate Wronskian satisfies

$$
G(t)H'(t)-H(t)G'(t)=\sum_{j=1}^m v_j A_j(x+tv).
$$

The left side is nonnegative for every such $x,v$ and every real $t$ if and only if
$A_j(x)\ge 0$ for every $x\in\mathbb R^m$ and every $1\le j\le m$.
Zero polynomials and identically zero restrictions are allowed.

## Depends on

- [Multivariate polynomials](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Polynomial Wronskian](../../../polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md), with $G$ first and $H$ second.
- Formal partial differentiation of multivariate polynomials and substitution along an affine line.

## Proof depends on

- [The product rule for Hasse differentiation](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md) and its [order-one identification with ordinary differentiation](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md).
- The partial derivative of a monomial and linearity of differentiation.

## Sources

The identity and the equivalence of signs are derived here.
