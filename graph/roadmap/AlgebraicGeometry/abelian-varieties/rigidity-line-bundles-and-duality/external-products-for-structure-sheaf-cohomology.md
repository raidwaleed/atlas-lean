# External products for structure sheaf cohomology

Let $X,Y$ be separated schemes of finite type over a field $k$. Write $H^i(X)=H^i(X,\mathcal O_X)$ and similarly for $Y$ and $X\times_k Y$. For each $n\ge0$ external product gives a natural isomorphism

$$\bigoplus_{i+j=n} H^i(X)\otimes_k H^j(Y)\xrightarrow{\sim} H^n(X\times_k Y),\qquad
u\otimes v\longmapsto \operatorname{pr}_1^*u\smile\operatorname{pr}_2^*v.$$

Together these maps identify the cohomology ring of the product with the graded tensor product. The sign in $(u\otimes v)(u'\otimes v')$ is $(-1)^{\deg(v)\deg(u')}$ for homogeneous classes.

## Depends on

- [Ordered affine cover](../../grothendieck-topologies/ech-cochains-of-ordered-affine-covers/ordered-affine-cover.md)
- [Alternating Čech cochains](../../grothendieck-topologies/ech-cochains-of-ordered-affine-covers/cochain.md)
- [Čech cup product](../../grothendieck-topologies/ech-cochains-of-ordered-affine-covers/cup/cup.md)

## Proof depends on

- [Čech comparison for an acyclic covering](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-comparison-for-acyclic-coverings.md), with higher quasi-coherent cohomology vanishing on the affine finite intersections of a separated scheme; the alternating subcomplex computes the same cohomology.
- [Bi Cech](../../grothendieck-topologies/ech-double-complexes/bi-cech.md), on the [preimage families](../../grothendieck-topologies/ech-double-complexes/preimage-family.md) of the two covers.
- [Prod Cover](../../grothendieck-topologies/ech-double-complexes/prod-cover.md), for the rectangles.
- [Differential on a tensor product of cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/cochain-tensor-differential/tensor-obj-d.md), for the sign in the total complex.
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md), applied to split the sequences of cycles, boundaries and cohomology over the field.
- The cup product on structure sheaf cohomology is natural and graded commutative.

## Expansion

Check the external product convention in the application. Use the two covers pulled back to the product, resolving first in one direction and then the other. Intersections of the resulting rectangles are affine. The double complex of sections is the tensor product of the two Čech complexes. Split the complexes over $k$ into cohomology and contractible pairs, and identify the surviving map by pullback and cup product. Compare [the augmentation maps in degree zero](../../grothendieck-topologies/ech-double-complexes/aug-tot-single-eq-aug-cech-cup-zero.md).

## Sources

- G. van der Geer and B. Moonen, *Abelian Varieties*, Chapter VI, for the application to the Picard scheme. This version uses separated schemes over a field.
