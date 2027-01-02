# A cohomology cutoff by hyperplane complements

Let $X$ be a nonempty projective scheme of dimension $g$ over an infinite field $k$. There are $g+1$ nonzero linear forms on the ambient homogeneous coordinates with no common zero on $X$. Their nonvanishing loci on $X$ are hyperplane complements (the whole of $X$ for an ambient projective space of dimension zero). The resulting affine cover gives

$$H^i(X,\mathcal F)=0\qquad (i>g)$$

for every quasi-coherent sheaf $\mathcal F$ on $X$.

## Depends on

- [Ordered affine cover](../../grothendieck-topologies/ech-cochains-of-ordered-affine-covers/ordered-affine-cover.md)
- [Alternating Čech cochains](../../grothendieck-topologies/ech-cochains-of-ordered-affine-covers/cochain.md)
- [Projective space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)

## Proof depends on

- [Fewer subspaces than field elements](../../../LinearAlgebra/linear-maps-and-duality/a-small-union-of-proper-subspaces-cannot-cover/fewer-subspaces-than-field-elements.md), applied to linear forms vanishing identically on individual components.
- [Affine open cover of projective space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/the-structure-morphism-of-projective-space-over/affine-open-cover.md), after changing coordinates.
- [Čech comparison for an acyclic covering](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-comparison-for-acyclic-coverings.md), with higher quasi-coherent cohomology vanishing on the affine finite intersections of a separated scheme; the alternating subcomplex computes the same cohomology.

## Expansion

Check field extension in the application to the source. At each step avoid containing any irreducible component of the remaining intersection. Its dimension drops by at least one by extending chains of irreducible closed sets. After the intersection becomes empty, repeat forms if needed. The alternating Čech complex on the complements stops in degree $g$.

## Sources

- G. van der Geer and B. Moonen, *Abelian Varieties*, Chapter VI, for the application to the Picard scheme. The infinite-field hypothesis is for the choice of linear forms.
