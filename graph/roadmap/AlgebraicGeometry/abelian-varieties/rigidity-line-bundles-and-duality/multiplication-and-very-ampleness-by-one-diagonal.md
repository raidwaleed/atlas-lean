# Multiplication and very ampleness by one diagonal

Let $L$ be ample on a complex abelian variety $A$. For integers $a,b\ge 3$ the multiplication map

$$H^0(A,L^a)\otimes H^0(A,L^b)\longrightarrow H^0(A,L^{a+b})$$

is surjective. In particular for $n\ge3$ the complete linear system of $L^n$ defines a closed immersion. Powers of line bundles here mean tensor powers.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness of a line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Projective space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)
- [Global generation](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/curve-vector-bundles/globally-generated.md)

## Proof depends on

- [Vanishing with ideals of coordinate fibres](vanishing-with-ideals-of-coordinate-fibres.md)
- [The Riemann form of an invertible sheaf](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), with addition under tensor products and pullback along the differential of a homomorphism.
- [The Riemann form is positive definite exactly for ample sheaves](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md)
- Global sections of an external product on two projective varieties over $\mathbb C$ are the tensor product of the section spaces, by flat base change and the projection formula.
- [Abelian varieties are projective](abelian-varieties-are-projective.md), for an auxiliary very ample bundle.
- [Standard results of coherent cohomology](../../birational-geometry/standard-results-of-coherent-cohomology.md), items 1, 2 and 7, for the projection formula, flat base change, generation of high twists and the embedding criterion.

## Expansion

Check the range against the source. For the difference $d(x,z)=x-z$ remove $d^*L$ from $L^a\boxtimes L^b$. The residual bundle is ample since $\|x-z\|^2\le2(\|x\|^2+\|z\|^2)$ in the tangent norm of $L$. Apply coordinate vanishing in the variables $(x-z,z)$ to restrict sections to the diagonal. Iterate multiplication to transfer separation from a high power to $L^n$.

## Sources

- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Chapter 7, for the application to projective equations. The argument here uses twists and coordinate fibres.
