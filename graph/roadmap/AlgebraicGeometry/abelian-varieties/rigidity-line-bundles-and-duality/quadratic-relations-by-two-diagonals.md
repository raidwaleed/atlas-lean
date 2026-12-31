# Quadratic relations by two diagonals

Let $B=L^n$ for an ample line bundle $L$ on a complex abelian variety $A$, with $n\ge4$. Put $V=H^0(A,B)$, $S_j=H^0(A,B^j)$ for $j\ge0$ and $R_j=\ker(V\otimes S_j\to S_{j+1})$ for $j\ge1$. Then

$$R_j\otimes V\longrightarrow R_{j+1},\qquad (v\otimes s)\otimes w\longmapsto v\otimes(sw)$$

is surjective, where the formula denotes restriction of the map on the ambient tensor product. Consequently the kernel of $\operatorname{Sym}V\to\bigoplus_{j\ge0}S_j$ is the ideal spanned by products of degree-two relations with arbitrary polynomials.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness of a line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Symmetric algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md)

## Proof depends on

- [Multiplication and very ampleness by one diagonal](multiplication-and-very-ampleness-by-one-diagonal.md)
- [Vanishing with ideals of coordinate fibres](vanishing-with-ideals-of-coordinate-fibres.md)
- [The Riemann form of an invertible sheaf](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), with addition under tensor products and pullback along the differential of a homomorphism.
- [The Riemann form is positive definite exactly for ample sheaves](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md)
- Global sections of an external product on two projective varieties over $\mathbb C$ are the tensor product of the section spaces, by flat base change and the projection formula.
- [Standard results of coherent cohomology](../../birational-geometry/standard-results-of-coherent-cohomology.md), items 1 and 2, for the projection formula and flat base change.
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Free modules are flat](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/module-flat-of-free.md) and [tensoring with a flat module preserves exactness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), applied over the ground field.

## Expansion

Check ideal generation rather than only the zero set in the source. On $A^3$ with coordinates $(x,y,z)$ require vanishing along $x=z$ and restrict to $y=z$. In the coordinates $(x-z,y-z,z)$ the kernel involves two separate coordinate ideals. Apply vanishing after removing one copy of $L$ on each difference. Lift the resulting recurrence through the tensor powers of $V$ and then pass to commuting variables.

## Sources

- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Chapter 7, for the application to projective equations. The argument here uses twists and coordinate fibres.
