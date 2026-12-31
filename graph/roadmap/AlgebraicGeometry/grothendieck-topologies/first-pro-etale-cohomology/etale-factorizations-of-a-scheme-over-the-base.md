# Étale factorizations of a scheme over the base

Fix a scheme $X$ and any $X$-scheme $V$. Consider factorizations $V\xrightarrow{a}U\to X$ with $U\to X$ étale. An arrow from $(U,a)$ to $(U',a')$ is an $X$-map $b:U'\to U$ with $ba'=a$. Thus the arrows point toward refinements.

This category is filtered. More precisely, every finite diagram of factorizations has a colimit in it: use the limit over $X$ of its diagram of étale targets with the arrows reversed. No weak étaleness assumption on $V\to X$ is needed. Work in a universe of schemes over $X$ closed under finite limits in that slice.

## Depends on

- [Schemes and their affine charts](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [Structured arrows from a fixed object: definition](../../../CategoryTheory/constructions-of-categories/comma-slice-and-arrow-categories/structured-arrows-from-a-fixed-object/statement.md), with the arrows reversed for refinements.
- [The filtered category condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-and-cofiltered-categories/the-filtered-category-condition.md)
- [Categories with finite limits](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Limit of a diagram: a cone with the universal property](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

- The category of schemes étale over $X$ has finite limits, preserved by its inclusion into schemes over $X$ (Mathlib, `AlgebraicGeometry.Scheme.Etale` and the finite-limit preservation instance for `AlgebraicGeometry.Scheme.Etale.forget`).
- [Choosing a terminal object as an empty limit](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/choosing-a-terminal-object-as-an-empty-limit/statement.md)
- [The pullback condition for a commutative square](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)
- [Existence of an equalizer](../../../CategoryTheory/limits-and-colimits/shapes-of-limits/equalizers-kernels-and-images/equalizers-of-parallel-arrows/existence-of-an-equalizer.md)

## Expansion

For two objects take the fiber product over $X$. For parallel arrows factor the common map from $V$ through the equalizer of the corresponding maps of targets. For an arbitrary finite diagram, the map out of $V$ exists because the limit of the étale targets remains a limit among all schemes over $X$, not just among étale test objects.

## Sources

- The statement and argument are derived here.
