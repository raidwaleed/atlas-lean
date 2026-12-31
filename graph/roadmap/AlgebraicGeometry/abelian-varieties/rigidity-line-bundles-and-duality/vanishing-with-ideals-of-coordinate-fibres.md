# Vanishing with ideals of coordinate fibres

Let $A$ be a complex abelian variety and $H$ an ample line bundle on $A^m$, $m\ge1$. Let $J\subseteq\{1,\ldots,m\}$ and let $L_j$ be ample on $A$ for $j\in J$. Write $p_j$ for the projections and $I_0$ for the ideal sheaf of the origin in $A$. Then

$$H^i\left(A^m,H\otimes\bigotimes_{j\in J}p_j^*(L_j\otimes I_0)\right)=0\qquad(i>0).$$

The pulled-back ideals multiply as a tensor product since they involve separate coordinates.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness of a line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Dual abelian variety](dual-abelian-variety.md), for the variety of twists and the normalized Poincaré bundle.

## Proof depends on

- [Fibre spanning by twists in an open set](fibre-spanning-by-twists-in-an-open-set.md)
- [Line bundles on abelian varieties](line-bundles-on-abelian-varieties.md), items 1 and 3, for translates, existence of nonzero sections and higher vanishing for ample bundles.
- [Theorem of the cube, theorem of the square and the seesaw principle](theorem-of-the-cube.md), for the translation homomorphism.
- [Isogenies of abelian schemes](../isogenies-of-abelian-schemes.md), item 1, and [universal openness of flat morphisms locally of finite presentation](../../schemes-and-morphisms/flat-morphisms-and-descent/universal-openness-of-flat-morphisms-locally-of-finite-presentation.md), for the open image under the negative polarization map.
- [The Riemann form of an invertible sheaf](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), with addition under tensor products and pullback along the differential of a homomorphism.
- [The Riemann form is positive definite exactly for ample sheaves](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md)
- [Standard results of coherent cohomology](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 1, for the projection formula and Leray.
- Cohomology and base change for a projective family with a coherent sheaf flat over the base: if higher cohomology vanishes on every closed fibre over a complex variety, higher direct images vanish and the direct image is locally free with formation commuting with passage to fibres.
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Free modules are flat](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/module-flat-of-free.md) and [tensoring with a flat module preserves exactness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), applied over the ground field.

## Expansion

Check the twisting convention. Induct on the number of marked coordinates. Omit one factor and push forward along its projection. Use induction on the fibres and on all twists from the base. On the omitted copy of $A$, multiply sections of the direct image twisted by $\alpha$ by sections of $L_j\otimes\alpha^{-1}$ nonzero at the origin. This gives the missing evaluation surjection. Use the ideal sequence to finish.

## Sources

- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Chapter 7, for the application to projective equations. The argument here uses twists and coordinate fibres.
