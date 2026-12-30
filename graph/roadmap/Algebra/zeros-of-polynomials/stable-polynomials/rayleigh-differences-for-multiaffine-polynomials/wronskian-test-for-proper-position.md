# A Wronskian test for proper position in a real pencil

Write $\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}$ and let $i$ be the imaginary unit.
Let $h,g\in\mathbb R[t]$ be not both zero. Assume that for every $a,b\in\mathbb R$ the
polynomial $ah+bg$ is identically zero or has no zero in $\mathbb H$.

The following are equivalent:

1. The pair is in proper position in the order $g\ll h$, meaning that $h+ig$ has no zero in $\mathbb H$.
2. The Wronskian $W(g,h)=gh'-hg'$ is nonnegative at every real point, where primes denote formal derivatives.
3. For all $t,w\in\mathbb H$, one has $h(t)+w g(t)\ne 0$.

If $W(g,h)$ vanishes identically, both $g\ll h$ and $h\ll g$ hold. This includes the case
when exactly one polynomial is zero. If both were zero, every pencil member would be zero
but neither order would hold.

## Depends on

- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Stable polynomials](../is-stable.md)
- [Polynomial Wronskian](../../../polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md), in the order $(g,h)$.

## Proof depends on

- [The Wronskian of a stable combination in terms of its roots](wronskian-from-roots.md)
- [The ordinary Wronskian criterion in characteristic zero](../../../polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/vanishing-orders-of-shifted-power-sums/ordinary-wronskian-test.md), for linear dependence when $W(g,h)=0$.
- [The number of roots is at most the degree](../../card-roots-le-degree.md), for a nonzero Wronskian.
- [Coefficients of the formal derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md), for the linear term after translation.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), along segments in $\mathbb H$.

## Related results

- [The one-variable Hermite–Kakeya–Obreschkoff test](../one-variable-real-pencil-test.md) tests the pencil without specifying which order holds.

## Sources

The sign test is derived here. The order convention is that of
[real-linear maps preserving real stability](../algebraic-symbols-for-stability-preservers/proper-position-in-several-variables.md).
