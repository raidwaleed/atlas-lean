# Regularizing the total space at thick nodes

Let $T$ be the spectrum of the ring of integers of a number field. Let $Z$ be an integral proper flat $T$-scheme with smooth geometrically connected generic curve and reduced geometric fibres with at worst nodes. There is a finite sequence of blow-ups at singular closed points of the total space, unchanged on the generic fibre, giving a regular proper flat model with reduced geometric fibres having at worst nodes.

## Depends on

- [Ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Flat morphism of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Nodal curves](../../stable-curves-and-their-moduli/marked-curve-stabilization/is-nodal.md), applied to geometric fibres.
- [Discrete valuation rings](../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/discrete-valuation-ring.md), for the base uniformizer.
- [Blow-ups and their exceptional divisors](../../../birational-geometry/simple-normal-crossing-divisor.md), in the definition of a blow-up.

## Proof depends on

- [The ring of integers of a number field is a Dedekind domain](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [Blow-ups commute with flat base change](../../../birational-geometry/resolution-of-singularities/blow-ups-along-smooth-centres.md), item 4.
- The completed local equation after strict henselization at a geometric node is $xy=\pi^e$, with $\pi$ a uniformizer and $e\ge1$ the [thickness](../../../nonarchimedean-geometry/formal-models-and-semistable-skeletons/skeletons-and-semistable-models/dual-intersection-graph-and-edge-lengths.md) for the normalized valuation. This uses the local structure theorem for a nodal family and smoothness of its generic fibre.
- [Stalks of smooth schemes over a regular ring are regular](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md).
- [Finitely generated torsion-free modules over a Dedekind domain are projective](../../../../RingTheory/modules/projective-of-is-dedekind-domain-of-is-t.md), applied to finite submodules.
- [Flatness under small filtered colimits over a fixed base](../../../../RingTheory/valuation-rings/henselization-of-a-ring-along-an-ideal/flatness-under-small-filtered-colimits-over-a-fixed-base.md), applied over the Dedekind domain to the directed set of finitely generated submodules of a torsion-free module. The sum of any two gives a common upper bound, each is projective and hence flat, and their union is the whole module.

## Expansion

Check the thickness convention and nonsplit nodes against the source. The total space is regular for $e=1$. For $e\ge2$ blow up the closed point. In the $x$-chart put $\pi=xt$ and $y=xw$, and cancel $x^2$ to obtain $w=x^{e-2}t^e$. The $y$-chart is symmetric. The $\pi$-chart has equation $uv=\pi^{e-2}$. Check regularity and the fibre in each chart and induct on the thickness.

## Sources

- Q. Liu, *Stable reduction of finite covers of curves*, for the semistable domination problem.
