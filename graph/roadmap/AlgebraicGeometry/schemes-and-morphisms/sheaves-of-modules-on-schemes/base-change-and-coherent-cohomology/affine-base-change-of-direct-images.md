# Base change of the direct image of a quasi-coherent sheaf along an affine morphism

Suppose $f \colon X \to S$ is a morphism of schemes for which $f^{-1}(U)$ is affine whenever
$U \subseteq S$ is affine and open. Take a quasi-coherent module $\mathcal F$ over $\mathcal O_X$.
For any morphism of schemes $g \colon S' \to S$, write $X' = S' \times_S X$ and denote the
projections to $S'$ and $X$ by $f'$ and $g'$, respectively.

The Stacks project ([Lemma 30.5.1](https://stacks.math.columbia.edu/tag/02KG), Tag 02KG
(not read; unverified)) states that the direct image $f_*\mathcal F$ is quasi-coherent on $S$
and that pullback along $g$ gives an isomorphism of $\mathcal O_{S'}$-modules

$$
g^*(f_*\mathcal F) \cong f'_*((g')^*\mathcal F).
$$

According to the proof of the same lemma (not read; unverified), in affine coordinates, with
$S = \operatorname{Spec} R$, $S' = \operatorname{Spec} R'$ and $X = \operatorname{Spec} A$, ring
maps $R \to R'$ and $R \to A$ corresponding to $g$ and $f$, and $\mathcal F$ the sheaf associated
to an $A$-module $M$, both sides correspond to the $R'$-module $R' \otimes_R M$, where $M$ is
viewed as an $R$-module via $R \to A$.

## Depends on

- [Schemes and their affine charts](../../schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md),
  for the affine opens in the hypothesis
- [Morphisms between affine schemes](../../schemes-affine-schemes-and-stalks/morphisms-between-affine-schemes/statement.md),
  for the ring maps in the affine description
- [Quasi-coherent module sheaves — definition](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/quasi-coherent-module-sheaves/statement.md),
  for quasi-coherence on the Zariski site
- [Base-change morphism for sheaves of modules](base-change-morphisms-for-sheaves-of-modules-ove/base-change-hom.md),
  for the comparison between pullback and direct image
- [Linear maps out of an extension of scalars](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md),
  for the scalar extension in the affine description

## Proof depends on

- [Pullback Tilde Iso](affine-coefficient-modules/pullback-tilde-iso.md), for pullback of an
  associated sheaf along a map of affine schemes
- [Gamma Pushforward Iso](affine-coefficient-modules/gamma-pushforward-iso.md), for restriction of
  scalars on global sections of a direct image between affine schemes
- The description of quasi-coherent sheaves on affine schemes by their modules of global sections,
  the direct image of an associated sheaf and the fibre product of affine schemes
  (Tag 01IA (not read; unverified), Tag 01I9 (not read; unverified) and
  Tag 01JQ (not read; unverified), respectively).

## Sources

- The Stacks project authors, *The Stacks Project*, revision c304430,
  [Definition 29.11.1](https://stacks.math.columbia.edu/tag/01S6), Tag 01S6
  (not read; unverified), for affineness; diagram
  [30.5.0.1](https://stacks.math.columbia.edu/tag/02KF), Tag 02KF (not read; unverified); and
  [Lemma 30.5.1](https://stacks.math.columbia.edu/tag/02KG), Tag 02KG (not read; unverified),
  for the degree-zero assertion, including the affine description in its proof. For the affine
  inputs: Tag 01IA (not read; unverified), Tag 01I9 (not read; unverified) and
  Tag 01JQ (not read; unverified).
