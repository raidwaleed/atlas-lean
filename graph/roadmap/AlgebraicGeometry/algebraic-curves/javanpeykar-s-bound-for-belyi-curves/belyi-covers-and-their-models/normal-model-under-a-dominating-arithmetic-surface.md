# The normal model under a dominating arithmetic surface

Let $S=\operatorname{Spec}\mathcal O_K$ for a number field $K$. Let $X$ be an integral normal flat projective $S$-scheme with geometrically connected one-dimensional fibres. For any finite extension $L/K$ put $T=\operatorname{Spec}\mathcal O_L$ and $W=X\times_S T$. Then $W$ is integral and its normalization $N$ is finite over $W$, flat and projective over $T$, with the same smooth geometrically connected generic curve as $W$.

Every map $Z\to W$ over $T$ from a regular integral proper flat surface over $T$ that induces an isomorphism on generic fibres factors uniquely through a proper birational morphism $Z\to N$.

## Depends on

- [Ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Normal scheme](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md)
- [Flat morphism of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Birational morphism](../../../not-yet-classified/birational-resolution/is-birational-morphism.md)

## Proof depends on

- [The ring of integers of a number field is a Dedekind domain](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [Normal Noetherian local domains of dimension at most one are regular](../../../../RingTheory/local-rings/depth-and-regular-sequences/is-regular-local-ring-of-is-integrally-c.md).
- [Finite-type normal domains of dimension at most one over a perfect field are smooth](../../../../RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/of-is-integrally-closed-of-krull-dim-le.md), on affine opens of the normal generic curve over the number field.
- [Integral closure commutes with localization](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/integral-closure-commutes-with-localization.md). Normalization is finite for integral schemes of finite type over a ring of integers, by excellence.
- [Regular local rings of dimension at most two are UFDs](../../../../RingTheory/local-rings/regular-local-rings/unique-factorization-monoid-of-ring-krul.md), hence integrally closed by clearing a reduced denominator in a monic equation.
- [Finitely generated torsion-free modules over a Dedekind domain are projective](../../../../RingTheory/modules/projective-of-is-dedekind-domain-of-is-t.md), applied to finite submodules.
- [Flatness under small filtered colimits over a fixed base](../../../../RingTheory/valuation-rings/henselization-of-a-ring-along-an-ideal/flatness-under-small-filtered-colimits-over-a-fixed-base.md), applied over the Dedekind domain to the directed set of finitely generated submodules of a torsion-free module. The sum of any two gives a common upper bound, each is projective and hence flat, and their union is the whole module.

## Expansion

Check the model convention against the source. Use normality on the generic curve, then smoothness and geometric connectedness to obtain geometric integrality. On each nonempty affine of $W$, flatness embeds the ring in its generic localization. Lift the map by pulling integral functions into the integrally closed local rings of $Z$. Use the graph of the lift for properness.

## Sources

- Q. Liu, *Stable reduction of finite covers of curves*, for the semistable domination problem.
