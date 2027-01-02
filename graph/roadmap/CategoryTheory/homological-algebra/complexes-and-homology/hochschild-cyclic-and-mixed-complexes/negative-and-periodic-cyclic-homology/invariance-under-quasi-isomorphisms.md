# Cyclic theories are invariant under quasi-isomorphisms of mixed complexes

Let $f:C\to C'$ be a morphism of mixed complexes over a commutative ring, graded over $\mathbb Z$ and without any bound on the degrees. If the maps $HH_n(C)\to HH_n(C')$ of the homology for $b$ are isomorphisms for all $n$, then $f$ induces isomorphisms

$$
HC_n(C)\cong HC_n(C'),\qquad HC^-_n(C)\cong HC^-_n(C'),\qquad HP_n(C)\cong HP_n(C')
$$

for all $n\in\mathbb Z$. In particular the [cyclic, the negative cyclic and the periodic cyclic complex](cyclic-negative-and-periodic-complexes.md) of a mixed complex are acyclic if $(C,b)$ is acyclic.

## Depends on

- [Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex](cyclic-negative-and-periodic-complexes.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../homology-sequences-and-functoriality/long-exact-homology-sequence.md), for the mapping cone

## Related results

- [An isomorphism on homology induces isomorphisms on cyclic homology](../functorial-comparison-for-cyclic-homology-of-mix/is-iso-hc-map-of-is-iso-homology-map.md): the case of cyclic homology and mixed complexes over $\mathbb N$
- [Laurent series and the product total of a mixed complex](laurent-series-and-the-product-total.md): the product over all integers does not have this property

## Expansion

The mapping cone of a morphism of mixed complexes is a mixed complex, and its three complexes are the mapping cones of the maps between the three complexes. So it is enough to treat an acyclic $(C,b)$, where a cycle is bounded coefficient by coefficient, from the lowest power of $u$ upwards.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5), for the negative and the periodic theory, as background (not read; unverified).

The statement without bounds on the degrees and its proof are derived here.
