# Semistable resolution of a model after extending the number field

Let $K$ be a number field and $\mathcal X$ an integral normal scheme with a flat projective map
$\mathcal X \to \operatorname{Spec} \mathcal O_K$ whose fibres are geometrically connected and
one-dimensional. There is a finite extension $L/K$ with the following property. Let $\mathcal N$
be the normalization of $\mathcal X \times_{\mathcal O_K} \mathcal O_L$. The minimal resolution
of singularities of $\mathcal N$ is semistable over $\mathcal O_L$: its geometric fibres are
reduced curves with at most ordinary double points as singularities.

## Depends on

- [Ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Normal scheme](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md)
- [Flat morphism of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)

## Proof depends on

- [Reduced schemes over a Dedekind domain with dominant components are flat](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/of-is-finite-of-is-reduced-of-is-dedekin.md), since the minimal resolution is integral and dominates the extended base.
- [The ring of integers of a number field is a Dedekind domain](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [The normal model under a dominating arithmetic surface](normal-model-under-a-dominating-arithmetic-surface.md)
- [Regularizing the total space at thick nodes](regularizing-the-total-space-at-thick-nodes.md)
- [Semistability descends to a regular birational target](semistability-descends-to-a-regular-birational-target.md)
- Semistable domination after a finite separable extension (Liu, Corollary 2.8): for a model of a smooth projective geometrically connected curve over a number field, one can find a proper flat semistable model over the extended ring of integers mapping to the base change by the given generic identification.
- A normal arithmetic surface admits a minimal resolution of singularities, dominated over that surface by every proper birational regular model. This is minimality over the given surface, not minimality among regular models of the generic curve.

## Expansion

Check Liu's hypotheses and terminology in Corollary 2.8 and Proposition 2.7. Regularize the dominating semistable model at its thick nodes. The map factors through the normalization and then through its minimal resolution. Apply descent to this last regular target: a contracted vertical component cannot lie above a nonsmooth point of its fibre. This proves the direction of the criterion needed here without a genus restriction.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Proposition 4.3.1, p. 118.
- Q. Liu, *Stable reduction of finite covers of curves*, Compos. Math. 142 (2006), 101–118,
  Definition 2.1, Proposition 2.7 and Corollary 2.8.
