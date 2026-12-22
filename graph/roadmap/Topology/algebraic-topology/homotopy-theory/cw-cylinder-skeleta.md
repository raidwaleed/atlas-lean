# The skeleta of a CW cylinder

Let $X$ be a CW complex with skeleta $X^n$, where $X^{-1}=\varnothing$.
Give $I=[0,1]$ the two vertices $0,1$ and the open edge $(0,1)$, and write
$\partial I=\{0,1\}$.

With the ordinary product topology, $X\times I$ has a CW structure in which
each open $n$-cell $e$ of $X$ gives two $n$-cells $e\times\{0\}$ and
$e\times\{1\}$ and one $(n+1)$-cell $e\times(0,1)$. These are all the
cells. The two ends $X\times\partial I$ form a subcomplex, and for $n\geq 0$
the $n$-skeleton is

$$
(X\times I)^n=(X^n\times\partial I)\cup(X^{n-1}\times I).
$$

## Depends on

- [CW complexes](cw-complex.md)
- [CW subcomplexes](cw-subcomplex.md)
- [The product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Radial rescaling of convex neighbourhoods](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/radial-homeomorphisms-of-convex-sets/a-homeomorphism-obtained-by-radial-rescaling.md)
- [The quotient map from the disjoint union of characteristic disks](../../not-yet-classified/circle-product/is-quotient-map-sigma-closed-ball.md)
- [Product of a quotient map with the identity on a locally compact space](../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, Chapter 10, §2, p. 75 (cylinder cells and ends), and Chapter 13, §4, pp. 101–102 (product skeleta and characteristic disks). For the ordinary product topology with a locally compact factor, see Chapter 5, §1, p. 39.
