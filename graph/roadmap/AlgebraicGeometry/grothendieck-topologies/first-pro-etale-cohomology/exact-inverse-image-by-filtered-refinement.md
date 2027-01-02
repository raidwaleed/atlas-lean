# Exact inverse image by filtered refinement

Let $u:C\to D$ be a continuous functor of small sites, so restriction takes sheaves to sheaves. For each $V\in D$ assume the category $I_V$ is filtered, where its objects are pairs $(U,a:V\to u(U))$ and an arrow to $(U',a')$ is a map $b:U'\to U$ with $u(b)a'=a$. Use a coefficient universe containing both sites.

For an abelian sheaf $F$ on $C$ set

$$
P_F(V)=\varinjlim_{(U,a)\in I_V} F(U),
$$

with transitions given by restriction along $b$. Then $F\mapsto P_F$ preserves finite limits as a functor to presheaves on $D$. Its sheafification $F\mapsto a_D P_F$ is an exact left adjoint to restriction on abelian sheaves. In particular this applies to the inclusion of the small étale site of a scheme into its small pro-étale site, with the size convention that the sites are small in the coefficient universe.

## Depends on

- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [Continuous functors of sites](../../../CategoryTheory/sites-and-sheaves/functors-of-sites-and-pullback/continuous-functors-of-sites/statement.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Abelian Sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-internal-ext-models/abelian-sheaves.md)
- [Structured arrows from a fixed object: definition](../../../CategoryTheory/constructions-of-categories/comma-slice-and-arrow-categories/structured-arrows-from-a-fixed-object/statement.md), with the arrows reversed for refinements.
- [The filtered category condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-and-cofiltered-categories/the-filtered-category-condition.md)
- [Categories with finite limits](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [The category of left exact functors](../../../CategoryTheory/limits-and-colimits/preservation-and-creation/left-and-right-exact-functors/the-category-of-left-exact-functors.md)
- [The category of right exact functors](../../../CategoryTheory/limits-and-colimits/preservation-and-creation/left-and-right-exact-functors/the-category-of-right-exact-functors.md)
- [Adjunction between functors](../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Pointwise left Kan extensions](../../../CategoryTheory/adjunctions-and-kan-extensions/kan-extensions-and-dense-functors/pointwise-left-kan-extensions/statement.md)
- [Schemes and their affine charts](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [The small étale site](../etale-site-and-fundamental-group/the-tale-topologies-are-subcanonical/small-etale-site-subcanonical.md), for the category of schemes étale over the base.
- [Flatness of a map and its diagonal](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/weakly-tale-morphisms/flatness-of-a-map-and-its-diagonal.md)

## Proof depends on

- [Pointwise colimit formula for left Kan extension](../l-adic-cohomology/pro-etale-cohomology-functoriality/lan-evaluation.md)
- [Sheafified left Kan extension is left adjoint to restriction](../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/sheafified-left-kan-extension-adjunction.md)
- [Preservation of finite limits by left Kan extension along a representably flat functor](../l-adic-cohomology/pro-etale-cohomology-functoriality/flat-lan-exact.md)
- [Equality in a filtered colimit of sets: statement](../../../CategoryTheory/examples-of-categories/the-category-of-sets/equality-in-a-filtered-colimit-of-sets/statement.md)
- [Finite limits survive filtered colimits of types](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-colimits-of-types-commute-with-finite-l/finite-limits-survive-filtered-colimits-of-types.md)
- [Evaluation functors jointly detect a limit](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/pointwise-detection-of-limits-in-a-functor-categ/evaluation-functors-jointly-detect-a-limit.md)
- [Unique gluing over covering sieves](../../../CategoryTheory/sites-and-sheaves/unique-gluing-over-covering-sieves/statement.md)
- [The plus construction for a presheaf](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-plus-construction-for-a-presheaf/statement.md)
- Two applications of the plus construction give a left exact sheafification for abelian groups on a small site (Mathlib, `CategoryTheory.plusPlusAdjunction` and `CategoryTheory.preservesFiniteLimits_presheafToSheaf`).
- [The abelian structure on a category of sheaves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- [Abelian categories: definition](../../../CategoryTheory/additive-and-abelian-categories/abelian-categories/statement.md)
- [Right adjoints preserve limits](../../../CategoryTheory/adjunctions-and-kan-extensions/right-adjoints-preserve-limits.md), applied in the opposite categories for colimits.
- [Étale factorizations of a scheme over the base](etale-factorizations-of-a-scheme-over-the-base.md)
- Étale morphisms are weakly étale (Mathlib, `AlgebraicGeometry.etale_le_weaklyEtale`).
- Étale covering families are pro-étale covering families (Mathlib, `AlgebraicGeometry.Scheme.etalePrecoverage_le_proetalePrecoverage`).
- [Gluing along a family of arrows](../../../CategoryTheory/sites-and-sheaves/gluing-along-a-family-of-arrows/statement.md)
- [The pullback condition for a commutative square](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)
- The category of schemes étale over $X$ has finite limits, preserved by its inclusion into schemes over $X$ (Mathlib, `AlgebraicGeometry.Scheme.Etale` and the finite-limit preservation instance for `AlgebraicGeometry.Scheme.Etale.forget`).

## Expansion

Take the pointwise left Kan extension along $u^{\mathrm{op}}$. Filteredness lets a finite list of sections and equalities be handled at a single stage. Sheafification preserves the resulting finite limits. Use the adjunction for cokernels: surjectivity on sections over each object is not part of short exactness. For the stated application, restrictions satisfy the sheaf condition because étale covers remain covers with the same pairwise fiber products.

## Related results

- [The exact inverse image on small étale sites](../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/exact-inverse-image-on-small-etale-sites.md), for base change between two small étale sites.

## Sources

- The statement and argument are derived here.
