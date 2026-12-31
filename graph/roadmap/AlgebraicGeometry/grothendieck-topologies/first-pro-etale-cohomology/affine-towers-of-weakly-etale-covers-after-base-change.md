# Affine towers of weakly étale covers after base change

Let $V_1\leftarrow V_2\leftarrow\cdots$ be a tower of affine schemes with faithfully flat weakly étale transitions. Here faithfully flat means flat and surjective. Its limit $V$ in schemes exists, is affine and has faithfully flat weakly étale projections to every stage.

More generally, for any $k\ge1$ and any affine scheme $T$ over $V_k$, the natural map

$$
V\times_{V_k}T\longrightarrow\varprojlim_{j\ge k}(V_j\times_{V_k}T)
$$

is an isomorphism. This common affine scheme is faithfully flat and weakly étale over every term on the right, in particular over $T$. There is no flatness requirement on $T\to V_k$.

## Depends on

- [Schemes and their affine charts](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [Morphisms between affine schemes](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/morphisms-between-affine-schemes/statement.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Flatness of a map and its diagonal](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/weakly-tale-morphisms/flatness-of-a-map-and-its-diagonal.md)
- [Limit of a diagram](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)
- [The pullback condition for a commutative square](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)

## Proof depends on

- [The projection from the pro-étale site to the étale site](projection-from-the-pro-etale-to-the-etale-site.md), for the small pro-étale site only.
- [The cofiltered category condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-and-cofiltered-categories/the-cofiltered-category-condition.md)
- [Flatness under small filtered colimits over a fixed base](../../../RingTheory/valuation-rings/henselization-of-a-ring-along-an-ideal/flatness-under-small-filtered-colimits-over-a-fixed-base.md)
- Affine limits computed also in schemes, weak étaleness of the projections and surjectivity for surjective systems (ATLAS, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.exists_isLimit`, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.weaklyEtale_of_isLimit`, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.surjective_π`).
- Composition and base change of weakly étale morphisms (Mathlib, `AlgebraicGeometry.WeaklyEtale`, composition and base change instances).
- Affineness of pullbacks of affine schemes over an affine base and preservation of surjectivity by base change (Mathlib, `AlgebraicGeometry/Pullbacks.lean` and `AlgebraicGeometry/PullbackCarrier.lean`).

## Expansion

View the terms as affine objects over the first one. Use the affine limit theorem for the diagonal condition and surjectivity, not just existence of a compatible cone. Flatness can also be seen on rings by passing to the filtered colimit on each tail. Compare cones after base change: in a compatible family the maps to $T$ must all coincide.

## Sources

- The statement and argument are derived here.
