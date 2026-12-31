# Serre fibrations and lifts relative to a subcomplex

Let $q:E\to B$ be a [Serre fibration](../serre-fibration.md) and $(X,A)$ a [CW pair](../cw-subcomplex.md).

1. Let $H:I\times X\to B$ be continuous and let $l:\{0\}\times X\cup I\times A\to E$ be continuous with $q\circ l=H$ on its domain. Then $l$ extends to a continuous map $L:I\times X\to E$ with $q\circ L=H$.
2. Let $g:X\to B$ be continuous and let $h:A\to E$ be a continuous lift of $g|_A$. Then $h$ extends to a continuous lift $X\to E$ of $g$ in each of the following cases:
   - the inclusion $A\to X$ is a [weak homotopy equivalence](../higher-homotopy-groups/weak-homotopy-equivalence.md);
   - for every fibre $F$ of $q$ the map from $F$ to a point is a weak homotopy equivalence.

In particular, for $X=B$ and $g=\mathrm{id}_B$, every section of $q$ over the subcomplex $A$ extends to a section over $B$ in these two cases.

## Depends on

- [Serre fibrations](../serre-fibration.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cw-subcomplex.md)
- [Weak homotopy equivalence](../higher-homotopy-groups/weak-homotopy-equivalence.md)

## Proof depends on

- [Whitehead’s theorem](../higher-homotopy-groups/whitehead-theorem.md), for the deformation retraction onto a subcomplex whose inclusion is a weak homotopy equivalence
- [CW complexes](../cw-complex.md)
- [Prod Map right](../../../not-yet-classified/quotient-product/prod-map-right.md): the product of the identity of a locally compact space with a quotient map is a quotient map, for the continuity of the lifts on $I\times X$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
