# The numerator sum over node subsets

Let $X$ consist of $\ell+1$ distinct elements of a field $K$, with $\ell\ge0$, and
assign $y_x\in K$ to every $x\in X$. For each integer $0\le j\le\ell$, the numerator
sum is the polynomial

$$
A_j(t)=\sum_{\substack{U\subseteq X\\|U|=j}}
\left(\prod_{u\in U}(t-u)\right)
\prod_{v\in X\setminus U}\frac{y_v}{\prod_{u\in U}(v-u)}\quad\text{in }K[t].
$$

All factors in the divisors are nonzero. No value $y_v$ is inverted. Empty products
are one, so $A_0$ is the product of the data.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Subsets of prescribed finite cardinality](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/subsets-of-prescribed-finite-cardinality/subsets-of-prescribed-finite-cardinality.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

None.

## Related results

- [The denominator sum over node subsets](interpolation-denominator-sum.md), indexed by subsets of size $\ell-j$ rather than $j$.

## Sources

The selected-order convention is that of [the node test](subset-sum-node-test.md). For its use at all orders see [the single-sum identity](subresultant-single-sum.md) and the credits there.
