# Coinducing a localization after restriction

Let $R$ be a $q$-cofibrant commutative sphere algebra, $E$ a cell
$R$-module and $A$ a $q$-cofibrant commutative $R$-algebra. Suppose
only that the unit $R\to A$ is an $E$-equivalence, not necessarily an
$E$-localization. Write $U:\mathcal D_A\to\mathcal D_R$ for derived
restriction. Put $F=A\wedge_R^{\mathbf L}E$.
Use the associative, unital derived smash product to test equivalences.

Assume given adjunctions $L\dashv U\dashv G$ with $L$ derived extension
of scalars. Suppose $U$ reflects isomorphisms and the following
identifications are natural in
$N\in\mathcal D_A$ and $M\in\mathcal D_R$:

$$
U(F\wedge_A^{\mathbf L}N)\cong E\wedge_R^{\mathbf L}UN,
\qquad ULM\cong (UA)\wedge_R^{\mathbf L}M
\quad\text{in }\mathcal D_R.
$$

Under the second identification require the adjunction unit on $M$
to be the smash of $R\to UA$ with $M$.

Then $N$ is $F$-local exactly when $UN$ is $E$-local. Given any
$E$-localization $u:UN\to X$, the adjoint $N\to GX$ is an
$F$-localization, and the counit $UGX\to X$ identifies its restriction
with $u$. In particular $U$ and $G$ give inverse equivalences between
the two full subcategories of local modules.

## Depends on

- [Equivalences, local objects and localization at a module](module-locality.md)
- [Topological models for algebras over a commutative sphere algebra](algebra-models.md)
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)
- [Functors reflecting isomorphisms: definition](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/functors-reflecting-isomorphisms/statement.md)
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Full subcategories cut out by a predicate: definition](../../../../CategoryTheory/constructions-of-categories/full-subcategories-cut-out-by-a-predicate/statement.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Proof depends on

- [Local objects for a functor with two adjoints](local-objects-for-a-functor-with-two-adjoints.md): items 1–3, with left adjoint extension of scalars.

## Expansion

The coinduced target uses the right adjoint. The unit for the left
adjoint is an $E$-equivalence on every module, but its target need not
be local. In an application, verify detection on underlying modules
and the balanced smash comparisons before using the criterion.

## Sources

The argument is derived here.
