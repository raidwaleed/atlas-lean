# Quotient by the kernel in finite powers of an isogeny

Let $S$ be a scheme, $f:A\to B$ an isogeny of abelian schemes over $S$ and
$K=\ker f$ its scheme-theoretic kernel. Let $X$ be an $S$-scheme and $r\ge 0$
an integer. All products below are over $S$. Let $K^r$ act on $X\times A^r$
by translation in the last $r$ coordinates, leaving $X$ fixed.

The map $1_X\times f^r$ induces an isomorphism of fppf sheaves

$$
(X\times A^r)/K^r \;\xrightarrow{\;\sim\;}\; X\times B^r.
$$

The quotient here is a sheaf quotient. For a test scheme $T$, this does not
assert that each tuple in $B(T)^r$ lifts to a tuple in $A(T)^r$.

## Depends on

- [Abelian scheme](abelian-scheme.md) and [isogeny of abelian schemes](../gaudron-r-mond-isogeny-estimate/is-isogeny.md)
- [Group schemes over a base](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md), for the translation action.
- [Kernel of a group homomorphism](../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/hom-kernel.md), the fibre over the zero section.
- [Existence of an indexed product](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/products-coproducts-and-cofans/products-of-a-family-of-objects/existence-of-an-indexed-product.md), for finite powers in the category of $S$-schemes, including $A^0=S$.
- [Represented fppf sheaves](../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/etale-space-presentations/represented.md)
- [Quotient sheaf of a pre-relation](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/quotient-sheaf-of-a-pre-relation.md), for the action and projection maps.

## Proof depends on

- [Isogenies of abelian schemes](../isogenies-of-abelian-schemes.md), item 1, for finite presentation of $f$.
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md), since $f$ is flat, surjective and of finite presentation.
- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md), axioms 1–3, for pulling back covering sieves and taking their finite intersections.
- [Unique gluing over covering sieves](../../../CategoryTheory/sites-and-sheaves/unique-gluing-over-covering-sieves/statement.md), for testing equality of sections locally.
- [Generalized elements of a pullback](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/generalized-elements-with-a-prescribed-restricti/hom-pullback-equiv.md), for pairs with equal image.
- [Kernel pair isomorphism](../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/kernel-pair-iso.md), with its [first](../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/kernel-pair-iso-hom-fst.md) and [second](../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/kernel-pair-iso-hom-snd.md) projections, in each coordinate.
- [A scheme representing a quotient sheaf](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/representing-a-quotient-sheaf.md), conditions 1–3 for $1_X\times f^r$.

## Expansion

Separate simultaneous local lifting of a finite tuple from the identification
of the relation on pairs of lifts. Only the lifting step requires a cover.

## Related results

- [An isogeny is the quotient by its kernel](../gaudron-r-mond-isogeny-estimate/complete-reducibility/isogeny-is-the-quotient-by-its-kernel.md) is the case of a field with $X=S$ and $r=1$.

## Sources

The argument is derived here.
