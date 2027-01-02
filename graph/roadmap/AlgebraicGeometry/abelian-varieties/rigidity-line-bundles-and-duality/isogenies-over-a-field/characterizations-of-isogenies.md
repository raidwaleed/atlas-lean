# Characterizations of isogenies of abelian varieties

Let $\alpha \colon A \to B$ be a homomorphism of abelian varieties over a field $k$. Write
$0_B$ for the identity of $B$ and $\operatorname{Ker}(\alpha) = \alpha^{-1}(0_B)$ for the
scheme-theoretic kernel. The following are equivalent:

1. $\alpha$ is surjective and $\operatorname{Ker}(\alpha)$ is finite;
2. $\dim A = \dim B$ and $\alpha$ is surjective;
3. $\dim A = \dim B$ and $\operatorname{Ker}(\alpha)$ is finite;
4. $\alpha$ is finite, flat and surjective.

Condition 4 is the definition of an isogeny used here. Milne takes condition 1 as the definition.

## Proof sketch

Milne's proof (version 2.00 (2008), Chapter I, Proposition 7.1, p. 32): by the
[equidimensionality of the fibres](characterizations-of-isogenies-proof/equidimensional-fibres-of-a-homomorphism.md),
$\dim \alpha^{-1}(b) = \dim A - \dim \alpha(A)$ for every point $b$ of $\alpha(A)$, the kernel
included (the linked page treats closed points); as $\alpha(A)$ is a
[closed subvariety](characterizations-of-isogenies-proof/homomorphism-is-proper-with-closed-image.md)
of $B$, $\alpha$ is surjective exactly when $\dim \alpha(A) = \dim B$, which gives the equivalence of
1, 2 and 3. Condition 4 implies 1. Conversely, under 1 every fibre has dimension $0$, so $\alpha$ is
quasi-finite; it is proper, so it is finite. Then $\alpha_* \mathcal{O}_A$ is a
[coherent](characterizations-of-isogenies-proof/direct-image-of-a-coherent-sheaf-under-a-proper-map.md)
$\mathcal{O}_B$-module, and it is
[locally free](characterizations-of-isogenies-proof/coherent-sheaf-with-constant-fibre-dimension-is-locally-free.md),
so $\alpha$ is flat. The local freeness needs the fibre $(\alpha_* \mathcal{O}_A)(b)$ to have the same
dimension at every point $b$ of $B$. Milne's proof of 2008 uses this step without a citation; it is the
step under Expansion.

## Expansion

The step still to state and link is the constancy of the fibre dimension of the direct image
in the implication from 1 to 4. Under 1, once $\alpha$ is known to be finite, compare

$$
\dim_{\kappa(b)}\bigl((\alpha_*\mathcal O_A)_b
  \otimes_{\mathcal O_{B,b}} \kappa(b)\bigr)
\quad\text{and}\quad
\dim_k \Gamma(\operatorname{Ker}(\alpha),\mathcal O_{\operatorname{Ker}(\alpha)})
$$

for every point $b$ of $B$ with residue field $\kappa(b)$. A good expansion gives a source or
formal proof of their equality over an arbitrary ground field, including the comparison with
regular functions on the scheme-theoretic fibre. The local freeness criterion below needs only
closed points. The linked translation result also concerns closed points.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties
- [Isogeny of abelian schemes](../../gaudron-r-mond-isogeny-estimate/is-isogeny.md), for isogenies
- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md),
  for flatness in condition 4

## Proof depends on

- [Equidimensional fibres of a homomorphism of abelian varieties](characterizations-of-isogenies-proof/equidimensional-fibres-of-a-homomorphism.md),
  for the dimension formula over closed points of the image
- [A homomorphism of abelian varieties is proper with closed image](characterizations-of-isogenies-proof/homomorphism-is-proper-with-closed-image.md),
  for the closed image and the properness of $\alpha$
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md),
  for the finiteness of a proper quasi-finite $\alpha$
- [Direct image of a coherent sheaf under a proper map is coherent](characterizations-of-isogenies-proof/direct-image-of-a-coherent-sheaf-under-a-proper-map.md),
  for the coherence of $\alpha_* \mathcal{O}_A$
- [A coherent sheaf with constant fibre dimension is locally free](characterizations-of-isogenies-proof/coherent-sheaf-with-constant-fibre-dimension-is-locally-free.md),
  for the local freeness of $\alpha_* \mathcal{O}_A$
- [Fibres of a homomorphism of abelian varieties over its image are translates of the kernel](characterizations-of-isogenies-proof/fibres-are-translates-of-the-kernel.md),
  for the scheme fibres over closed points after extending scalars
- [Base change of the direct image of a quasi-coherent sheaf along an affine morphism](../../../schemes-and-morphisms/sheaves-of-modules-on-schemes/base-change-and-coherent-cohomology/affine-base-change-of-direct-images.md),
  for base change to residue fields and their extensions
- [The residue field of a scheme at a point](../../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/the-residue-field-of-a-scheme-at-a-point/statement.md),
  for $\kappa(b)$ in the fibre comparison
- [Lifting compatible points to a fibre product](../../../schemes-and-morphisms/covers-gluing-and-limits/lifting-compatible-points-to-a-fibre-product/statement.md),
  for a point of the scheme-theoretic fibre under condition 1
- [Coordinates after extending the scalar algebra](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/extending-a-basis-by-scalar-extension/coordinates-after-extending-the-scalar-algebra.md),
  for the dimension comparison after extending scalars

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §7, the definition of an isogeny and
  Proposition 7.1 with its proof, p. 32.
- J. S. Milne, *Abelian Varieties*, revision of 2 January 2022,
  §8, Proposition 8.1, p. 12. Its proof states the
  fibre-dimension comparison with the identity after reducing to an algebraically closed field.
- The Stacks project authors, *The Stacks Project*, revision c304430,
  Tag 01WH (not read; unverified), for finite morphisms; Tag 01SD (not read; unverified), for
  base change of affine morphisms; and Tag 02KG (not read; unverified), for affine base change
  of direct images.
