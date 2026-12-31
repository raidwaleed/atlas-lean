# Returns of powers in a finite torus

Let $d\ge1$ be an integer and $g=(g_1,\ldots,g_d)$ a tuple of complex numbers of
modulus one. For $\varepsilon>0$ put

$$
R_\varepsilon(g)=\{n\in\mathbb Z_{\ge0}: |g_j^n-1|<\varepsilon\text{ for every }1\le j\le d\}.
$$

If $q$ is a positive integer with $q\varepsilon>4$, then for every integer $N\ge1$,

$$
\#\bigl(R_\varepsilon(g)\cap\{0,\ldots,N-1\}\bigr)\ge \frac{N}{q^{2d}}.
$$

In particular the lower natural density of the return times is at least $q^{-2d}$.
The coordinates may have finite order or satisfy relations with one another.

## Depends on

- [Complex numbers of absolute value one](../../../../../Topology/topological-groups/circle-group/complex-numbers-of-absolute-value-one.md)
- [Lower density](../../../../../NumberTheory/additive-number-theory/natural-and-logarithmic-density/lower-density.md), with ambient set $\mathbb Z_{\ge0}$.

## Proof depends on

- [Positive integer multiples in the real line](../../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md), to choose $q$ for any tolerance.
- [A multiplicative norm inducing the metric](../../../../normed-groups-and-fields/normed-division-rings/a-multiplicative-norm-inducing-the-metric.md), for invariance of distances under multiplication by a complex number of modulus one.
- For $z=a+ib$ with $a,b$ real, $\max(|a|,|b|)\le |z|=\sqrt{a^2+b^2}\le |a|+|b|$.
- [Number of default-padded finite tuples](../../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-pi-finset-on.md), with all $2d$ positions active and $q$ possible labels per position.
- [Counting a finite set by its fibers](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/card-eq-sum-card-fiberwise.md), for the number of time indices in a most populated box.
- [Counting finite types by a bijection](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md), for subtracting the least time in that box.
- [Limit superior and limit inferior of a bounded real sequence](../../../../sequences-and-series/limits-of-real-sequences/limsup-liminf.md), for the lower bound inherited by the limit inferior of the proportions.

## Expansion

Compare the bound from partitioning the real and imaginary coordinates with a count using arcs on each circle.

## Sources

The finite counting bound is derived here.
