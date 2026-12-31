# Fibers of a composition iterate

For a nonconstant polynomial $\varphi\in K[X]$ over a field $K$, start with $\varphi^{\circ0}(X)=X$ and form the composition iterates $\varphi^{\circ(n+1)}=\varphi\circ\varphi^{\circ n}$. With an indeterminate $t$, write

$$\Phi_n(X,t)=\varphi^{\circ n}(X)-t.$$

At a specified value $t_0$, the roots in $X$ are the solutions of $\varphi^{\circ n}(X)=t_0$. The superscript denotes repeated substitution, not an ordinary power of a polynomial.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Field](../../../rings-and-fields/field.md)
- [Composition of regular functions](../../../polynomials/polynomial-maps-between-affine-spaces/comp.md), for substitution in one variable.
- [Substitution of one univariate polynomial into another](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md), for $\varphi\circ\varphi^{\circ n}$.
- [Root of a polynomial](../../../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/root-of-a-polynomial.md), for the roots in $X$ at a specified value of $t$.

## Proof depends on

None; this is a definition.

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), (1.1) and the preceding definition of composition iterates, p. 856.
