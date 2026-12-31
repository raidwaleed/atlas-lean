# Computing a division-polynomial value at a known index

Fix an elliptic curve $E$ in Weierstrass form over $\mathbb F_q$, and let $R\in E(\mathbb F_q)$ be an affine point of order at least $4$. For a positive integer $t$, write $W_{E,R}(t)=\psi_t(R)$ for the value at $R$ of the $t$-th [division polynomial](division-polynomials-of-a-weierstrass-curve.md) of $E$. Given $t$ in binary, one can compute $W_{E,R}(t)$ in time $O\bigl((\log t)(\log q)^2\bigr)$.

The bound counts $O(\log t)$ basic operations in $\mathbb F_q$, each of cost $O((\log q)^2)$, with curve coefficients and the affine coordinates of $R$ given as field elements.

## Depends on

- [Division polynomials of a Weierstrass curve](division-polynomials-of-a-weierstrass-curve.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

None.

## Sources

- K. E. Lauter and K. E. Stange, *The Elliptic Curve Discrete Logarithm Problem and Equivalent Hard Problems for Elliptic Divisibility Sequences*, SAC 2008, LNCS 5381 (2009), doi:10.1007/978-3-642-04159-4_20, §4, arithmetic costs and Theorem 7 (after Shipsey), p. 316.
