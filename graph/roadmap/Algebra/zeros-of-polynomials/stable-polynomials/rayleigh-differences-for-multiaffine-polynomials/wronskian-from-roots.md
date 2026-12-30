# The Wronskian of a stable combination in terms of its roots

Let $h,g\in\mathbb R[t]$ and let $i$ be the imaginary unit. Suppose $P=h+ig$ has no zero in the
open upper half-plane. Write $c$ for its leading coefficient and $\alpha_1,\ldots,\alpha_d$
for its complex roots, repeated according to multiplicity, where $d=\deg P$.
With primes denoting formal derivatives, put $W(g,h)=gh'-hg'$. For every real $x$,

$$
W(g,h)(x)=|c|^2\sum_{k=1}^d(-\operatorname{Im}\alpha_k)
\prod_{\substack{1\le r\le d\\r\ne k}}|x-\alpha_r|^2\ge 0.
$$

Here $|\cdot|$ denotes complex modulus and $\operatorname{Im}$ the imaginary part.
The identity includes points where $h$ and $g$ both vanish. The Wronskian is identically
zero if and only if all roots of $P$ are real. A nonzero constant has no roots and gives
the empty sum $0$. An empty product is $1$.

## Depends on

- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Stable polynomials](../is-stable.md)
- [Polynomial Wronskian](../../../polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md), with $g$ first and $h$ second.
- [Root multiplicity](../../subspace-polynomials-over-finite-fields/root-multiplicity.md)
- [Real-rooted polynomials](../../real-rooted-polynomials/is-real-rooted.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [The fundamental theorem of algebra](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for factorization over $\mathbb C$.
- [The product rule for Hasse differentiation](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md) and its [order-one identification with ordinary differentiation](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md).
- [The number of roots is at most the degree](../../card-roots-le-degree.md), to choose a real point that is not a root.

## Sources

The root formula and the equality criterion are derived here.
