# Relative lifting of sections along a pro-étale tower

Let $X$ be a scheme. In sheaves of sets on its small pro-étale site let $F_1\leftarrow F_2\leftarrow\cdots$ and $G_1\leftarrow G_2\leftarrow\cdots$ be towers with a morphism $u:F\to G$. Fix $n\ge1$. Suppose that for every $j\ge n$ the map

$$
F_{j+1}\longrightarrow F_j\times_{G_j}G_{j+1}
$$

is locally surjective: each target section lifts on a covering sieve. Assume the universe contains the limit of every countable tower of affine objects of the site with faithfully flat weakly étale transitions.

For an affine object $U$, a compatible family $g_j\in G_j(U)$ and $s\in F_n(U)$ with $u_n(s)=g_n$, there exist a tower of faithfully flat weakly étale maps of affines starting at $U$ and a compatible family $s_j\in F_j(V)$ on its limit $V$ such that $s_n=s|_V$ and $u_j(s_j)=g_j|_V$ for every $j$. The single map $V\to U$ is a faithfully flat weakly étale cover. In particular

$$
\varprojlim F_j\longrightarrow F_n\times_{G_n}\varprojlim G_j
$$

is locally surjective.

## Depends on

- [The projection from the pro-étale site to the étale site](projection-from-the-pro-etale-to-the-etale-site.md), for the small pro-étale site only.
- [Schemes and their affine charts](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Flatness of a map and its diagonal](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/weakly-tale-morphisms/flatness-of-a-map-and-its-diagonal.md)
- [Quasi-compactness of a family](../zariski-flat-and-quasi-compact-topologies/quasi-compact-covering-families-of-schemes/quasi-compactness-of-a-family.md)
- [The covering-family criterion](../zariski-flat-and-quasi-compact-topologies/scheme-covers-defined-by-a-morphism-property/the-covering-family-criterion.md)
- [Sieves on an object](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/sieves-on-an-object/statement.md)
- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [Unique gluing over covering sieves](../../../CategoryTheory/sites-and-sheaves/unique-gluing-over-covering-sieves/statement.md)
- [Functor categories](../../../CategoryTheory/categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md), for towers and morphisms between them.
- [Limit of a diagram](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)
- [The pullback condition for a commutative square](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)

## Proof depends on

- [Affine towers of weakly étale covers after base change](affine-towers-of-weakly-etale-covers-after-base-change.md)
- [Zariski coverings of schemes](../zariski-flat-and-quasi-compact-topologies/the-big-zariski-pretopology/zariski-coverings-of-schemes.md)
- Affine opens cover and a surjection between affine objects is covering (ATLAS, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.affineOpens_mem_topology`, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.isCover_of_surjective`).
- Refinement of a covering sieve on an affine by the components of one finite affine disjoint union (ATLAS, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.exists_affine_cover`, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.sigmaι_mem_topology`).
- Morphisms of objects are weakly étale (ATLAS, `MathlibExt.AlgebraicGeometry.ProEtaleVanishing.weaklyEtale_left`).

## Expansion

At step $j$ lift the pair consisting of the current section and the restriction of $g_{j+1}$. The finite affine pieces in the lifting sieve need not give lifts agreeing over their original base. Glue on their disjoint union instead. At the limit restrict the chosen sections; no commutation of sheaf evaluation with inverse limits of schemes is needed.

## Sources

- The statement and argument are derived here.
