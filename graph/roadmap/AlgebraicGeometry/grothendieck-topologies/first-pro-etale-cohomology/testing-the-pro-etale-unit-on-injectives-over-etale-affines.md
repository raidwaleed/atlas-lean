# Testing the pro-étale unit on injectives over étale affines

Let $X$ be a scheme, $\nu$ the projection from the small pro-étale to the small étale site and $I$ an injective abelian sheaf on the latter. Suppose that for every affine scheme $U$ étale over $X$ the canonical map and higher groups satisfy

$$
I(U)\xrightarrow{\sim}(\nu^*I)(U),\qquad H^p(U_{\mathrm{pro\acute et}/X},\nu^*I)=0\quad(p>0).
$$

Here the cohomology means the right derived functors of evaluation at the object $U$ of the small pro-étale site of $X$. Then $I[0]\to R\nu_*\nu^*I$ is an isomorphism. It suffices to impose these tests on affine objects of the ordinary étale site, not on every affine pro-étale object.

## Depends on

- [The projection from the pro-étale site to the étale site](projection-from-the-pro-etale-to-the-etale-site.md)
- [Abelian sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-internal-ext-models/abelian-sheaves.md)
- [Schemes and their affine charts](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [Injective objects by extension](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)
- [Derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [The total bounded-below right derived functor](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/the-total-bounded-below-right-derived-functor/statement.md)

## Proof depends on

- [The abelian structure on a category of sheaves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- Abelian sheaves on a small site form a Grothendieck abelian category (Mathlib, `CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall`, in a universe containing the site).
- [Grothendieck abelian categories have enough injectives](../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories-have-enough-inje/statement.md)
- [Injective resolutions as augmented complexes](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- [Quasi-isomorphisms of complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)
- [Zariski coverings of schemes](../zariski-flat-and-quasi-compact-topologies/the-big-zariski-pretopology/zariski-coverings-of-schemes.md)
- [Unique gluing over covering sieves](../../../CategoryTheory/sites-and-sheaves/unique-gluing-over-covering-sieves/statement.md)
- Local surjectivity detects epimorphisms of abelian sheaves (Mathlib, `CategoryTheory.Sheaf.isLocallySurjective_iff_epi'`).

## Expansion

Take an injective resolution on the pro-étale site and apply restriction to the étale site. On each ordinary étale affine the augmented section complex is exact. Use affine open covers to turn this into exactness of sheaves, including injectivity in degree zero. Do not assume that evaluation on an affine is exact for arbitrary sheaves.

## Sources

- The statement and argument are derived here.
