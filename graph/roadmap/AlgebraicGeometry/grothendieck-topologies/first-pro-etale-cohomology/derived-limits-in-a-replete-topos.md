# Derived limits of surjective systems in a replete topos

Let $\mathcal{X}$ be a [replete topos](replete-topos.md) and $(F_n)_{n \ge 1}$ an inverse system of
abelian group objects of $\mathcal{X}$ whose transition maps $F_{n+1} \to F_n$ are all epimorphisms.
Then $R^p\varprojlim_n F_n = 0$ for every $p \ge 1$. In other words, the canonical map

$$\varprojlim_n F_n \to R\varprojlim_n F_n$$

is an isomorphism in the derived category of abelian group objects of $\mathcal{X}$, where
$R\varprojlim$ is the right derived functor of the limit functor on inverse systems of such objects.

## Depends on

- [Replete topos](replete-topos.md)
- [Abelian sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-internal-ext-models/abelian-sheaves.md)
- [Abelian categories](../../../CategoryTheory/additive-and-abelian-categories/abelian-categories/statement.md)
- [Functor categories](../../../CategoryTheory/categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md), for inverse sequences indexed by the positive integers in reverse order.
- [Limit of a diagram](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)
- [Right derived functors from injective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)

## Proof depends on

- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md), for a site presenting the topos.
- [The abelian structure on a category of sheaves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- Functor categories with an abelian target are abelian (Mathlib, `CategoryTheory.Abelian.functorCategoryAbelian`).
- [Grothendieck abelian categories](../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories/statement.md)
- Abelian sheaves on a small site form a Grothendieck abelian category (Mathlib, `CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall`, with abelian group coefficients).
- [Grothendieck abelian categories have enough injectives](../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories-have-enough-inje/statement.md)
- [Enough injectives for inverse sequences](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/enough-injectives-sequential.md)
- [Sequential Injective Transition Split Epi](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/split-transitions-of-injective-inverse-sequences/sequential-injective-transition-split-ep.md),
  for the transition maps of an injective system
- Epimorphisms of abelian sheaves are precisely the locally surjective morphisms (Mathlib, `CategoryTheory.Sheaf.isLocallySurjective_iff_epi'`).
- [The refinement test for epimorphisms](../../../CategoryTheory/additive-and-abelian-categories/subobjects-images-and-serre-subcategories/the-refinement-test-for-epimorphisms/statement.md)
- [Acyclicity by exactness on kernels in a quotient-closed class](acyclicity-by-exactness-on-kernels-in-a-quotient-closed-class.md)
- [Epimorphic projections and exactness on towers](epimorphic-projections-and-exactness-on-towers.md)
- [Quasi-isomorphisms](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)

## Expansion

Pass to a site presenting the topos. Limits of abelian sheaves are computed on sections, but epimorphisms need only be locally surjective. Forget the group structure to transfer repleteness to towers of abelian sheaves. Apply the tower criterion, then take as the quotient-closed class the systems with epimorphic transitions. Use the splitting of transitions only for injective systems, not for the given system.

## Sources

- The result is derived here from the definition of a replete topos, which is that of B. Bhatt and
  P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>, Definition 3.1.1, p. 16 of the arXiv
  version (not read; unverified).
