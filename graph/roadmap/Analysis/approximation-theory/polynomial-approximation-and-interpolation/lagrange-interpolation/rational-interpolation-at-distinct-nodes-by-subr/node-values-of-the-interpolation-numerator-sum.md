# Node values of the interpolation numerator sum

Let $\ell\ge0$ and $0\le j\le\ell$ be integers. Let $X$ be a set of $\ell+1$ distinct
elements of a field $K$ with prescribed values $y_x\in K$. For the numerator and
denominator sums $A_j,B_j$ at this same order, every $x\in X$ satisfies

$$
A_j(x)=y_x B_j(x).
$$

This is an equality of values, not a quotient formula. It requires neither $y_x\ne0$
nor $B_j(x)\ne0$.

## Depends on

- [The numerator sum over node subsets](interpolation-numerator-sum.md)
- [The denominator sum over node subsets](interpolation-denominator-sum.md)

## Proof depends on

- [Polynomial substitution as an algebra homomorphism](../../../../../Algebra/polynomials/polynomial-automorphisms-of-the-plane/recognizing-plane-polynomial-retracts/substitution-as-an-algebra-map.md), for evaluation in one variable.
- [Reindexing a finite sum by a bijection](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md), using complementation in $X\setminus\{x\}$ after dropping the terms indexed by subsets containing $x$.
- [Field](../../../../../Algebra/rings-and-fields/field.md), for cancellation of the nonzero differences $x-u$ and $v-x$ with $u,v\ne x$.

## Expansion

Track the sign of each canceled factor with the convention $v-t$ in the denominator sum. Include the empty subset on either side.

## Sources

The node identity is derived here from the two subset sums.
