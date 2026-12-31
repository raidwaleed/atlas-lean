# Étale cohomology is computed on the pro-étale site

Let $X$ be a scheme and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the
[projection](projection-from-the-pro-etale-to-the-etale-site.md) from its small pro-étale site to its small étale
site, with exact inverse image $\nu^*$ and right adjoint direct image $\nu_*$ on abelian sheaves. For every bounded below complex $K$ of abelian sheaves on $X_{\mathrm{et}}$, the unit map

$$K \to R\nu_*\nu^*K$$

is an isomorphism in $D^+(\mathrm{Ab}(X_{\mathrm{et}}))$. Consequently the pullback map

$$R\Gamma(X_{\mathrm{et}}, K) \to R\Gamma(X_{\text{proét}}, \nu^*K)$$

is an isomorphism. It is natural in $K$. For an inverse system $(F_n)_{n \ge 1}$ of abelian sheaves on
$X_{\mathrm{et}}$, the maps for the $F_n$ are the terms of one morphism, in the derived category
$D^+(\mathrm{Ab}(\mathbb{N}))$ of inverse systems of abelian groups, between the derived global sections of the
systems $(F_n)$ and $(\nu^*F_n)$, and this morphism is an isomorphism.

## Depends on

- [The projection from the pro-étale site to the étale site](projection-from-the-pro-etale-to-the-etale-site.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md),
  for the derived global sections of an abelian sheaf
- [Abelian sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-internal-ext-models/abelian-sheaves.md)
- [Adjunction between functors](../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Bounded-below cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/embeddings-truncations-and-shapes/bounded-below-cochain-complexes/statement.md)
- [Derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [The total bounded-below right derived functor](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/the-total-bounded-below-right-derived-functor/statement.md)
- [Global sections as a right adjoint](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/global-sections-as-a-right-adjoint/statement.md)
- [Functor categories](../../../CategoryTheory/categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md)

## Proof depends on

- [Testing the pro-étale unit on injectives over étale affines](testing-the-pro-etale-unit-on-injectives-over-etale-affines.md)
- [A bounded-below derived unit from its values on injectives](a-bounded-below-derived-unit-from-its-values-on-injectives.md)
- [One derived comparison for a tower of coefficients](one-derived-comparison-for-a-tower-of-coefficients.md)
- Open geometric input: for each injective abelian sheaf $I$ on the small étale site and each affine étale $U$ over $X$, the section map $I(U)\to(\nu^*I)(U)$ is bijective and the positive right derived functors of pro-étale evaluation at $U$ vanish on $\nu^*I$.
- Abelian sheaves on a small site form a Grothendieck abelian category (Mathlib, `CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall`, in a universe containing the site).
- [Grothendieck abelian categories have enough injectives](../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories-have-enough-inje/statement.md)
- [Bounded-below replacements by injectives](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/bounded-below-replacements-by-injectives/statement.md)
- A right adjoint to an exact functor preserves injectives (Mathlib, `CategoryTheory.Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms`).

## Expansion

Apply the affine test to injectives and then the bounded-below unit criterion. Global sections after direct image are pro-étale global sections. For a tower use a single resolution of the entire diagram, not a list of unrelated quasi-isomorphisms.

The geometric input remains open. The stronger affine comparison and basis questions below would supply a route to it. For the comparison on ordinary étale affines, take the constant presentation and use that higher evaluation cohomology vanishes on injectives on the étale site. The [truncation argument for the bounded-below derived unit](a-bounded-below-derived-unit-from-its-values-on-injectives.md) replaces the spectral sequence step.

Further work includes comparison with the source below and the following geometric steps:

- the value of $\nu^*F$, for an abelian sheaf $F$ on $X_{\mathrm{et}}$, on an affine scheme
  $U = \varprojlim_i U_i$ that is a cofiltered limit of affine schemes $U_i$ étale over $X$, namely
  $\varinjlim_i F(U_i)$, and the same formula
  $H^p(U, \nu^*F) = \varinjlim_i H^p(U_i, F)$ for the cohomology groups;
- that such affine schemes $U$ form a basis of $X_{\text{proét}}$.

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>, Corollary 5.1.6, p. 35 of the arXiv
  version, for the statement on bounded below complexes (not read; unverified).
- The last statement, on inverse systems, is derived here from the first one.
