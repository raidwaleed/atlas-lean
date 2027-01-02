# Three descriptions of the category of local modules

Let $R$ be a $q$-cofibrant commutative algebra over the sphere spectrum,
$E$ a cell $R$-module and $R_E$ a $q$-cofibrant commutative $R$-algebra
whose unit $\eta:R\to R_E$ is an $E$-localization. Put
$F=R_E\wedge_R^{\mathbf L} E$. Write $\mathcal D_B$ for the derived
category of modules over $B$ and $\eta^*$ for restriction of scalars.
The following three categories are equivalent:

1. $\mathcal D_R[E^{-1}]$, the category obtained by inverting the
   $E$-equivalences in $\mathcal D_R$, viewed as the category of
   $E$-local $R$-modules.
2. The full subcategory of $\mathcal D_{R_E}$ on the modules $N$ for
   which $\eta^*N$ is $E$-local over $R$.
3. $\mathcal D_{R_E}[F^{-1}]$, the category of $F$-local $R_E$-modules,
   with locality tested over $R_E$.

## Depends on

- [Full subcategories cut out by a predicate: definition](../../../../CategoryTheory/constructions-of-categories/full-subcategories-cut-out-by-a-predicate/statement.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)
- [Localization functors](../../../../CategoryTheory/localization-of-categories/localization-functors/statement.md)
- [Equivalences, local objects and localization at a module](module-locality.md)
- [Topological models for algebras over a commutative sphere algebra](algebra-models.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Proof depends on

- [The derived adjoint triple at an algebra unit](the-derived-adjoint-triple-at-an-algebra-unit.md)
- [Extension to the localized algebra on finite cell modules](finite-cell.md)
- [Derived mapping objects and stable invariants](../derived-mappings.md)
- [Local objects for a functor with two adjoints](local-objects-for-a-functor-with-two-adjoints.md): item 1 for the two subcategories of local objects and item 2 for the test by restriction.
- [Coinducing a localization after restriction](coinducing-a-localization-after-restriction.md): the explicit comparison on localized modules, with $A=R_E$.

## Expansion

Use restriction in the direction from $R_E$ to $R$ and coinduction
in the other direction on local objects. To apply the comparison,
verify that restriction reflects isomorphisms and that the derived
change of scalars identifies the two smash tests. To identify a formal
localization with its local objects one must also supply local
replacements. A choice over $R$ suffices: after restriction, coinduce
the resulting localization to obtain one over $R_E$.

Do not infer that extension of scalars takes every module to a local
one from the result for finite cell modules.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=176),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Theorem 3.3, p. 163; proof, pp. 164–165.
