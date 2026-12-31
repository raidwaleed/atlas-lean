# One derived comparison for a tower of coefficients

Let $L:\mathcal A\to\mathcal B$ be exact additive with right adjoint $R$, where $\mathcal A$ and $\mathcal B$ are abelian with enough injectives. Suppose the derived unit is an isomorphism on objects of $\mathcal A$ in degree zero. Let $P:\mathcal A\to\mathrm{Ab}$ be additive left exact. Write $T$ for the index category of the positive integers with one arrow $j\to i$ for $j\ge i$, and use a superscript $T$ for termwise functors on towers.

For every tower $F$ in $\mathcal A$ there is a natural isomorphism in $D^+(\mathrm{Ab}^T)$

$$
\mathbf R(P^T)(F)\longrightarrow\mathbf R((P\circ R)^T)(L^T F).
$$

Evaluation at $n$ gives the comparison induced by the derived unit of $F_n$, with $\mathbf R(P\circ R)$ identified with $(\mathbf R P)\circ(\mathbf R R)$. No epimorphism condition on the transitions is needed.

## Depends on

- [Abelian categories](../../../CategoryTheory/additive-and-abelian-categories/abelian-categories/statement.md)
- [Additive functors](../../../CategoryTheory/additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md)
- [Adjunction between functors](../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Functor categories](../../../CategoryTheory/categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md)
- [Derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [The total bounded-below right derived functor](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/the-total-bounded-below-right-derived-functor/statement.md)
- [Applying an exact functor on derived categories](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/the-derived-functor-induced-by-an-exact-functor/applying-an-exact-functor-on-derived-categories.md)
- [Left exact functors](../../../CategoryTheory/limits-and-colimits/preservation-and-creation/left-and-right-exact-functors/the-category-of-left-exact-functors.md)

## Proof depends on

- Functor categories with an abelian target are abelian (Mathlib, `CategoryTheory.Abelian.functorCategoryAbelian`).
- [Postcomposition by adjoint functors](../../../CategoryTheory/adjunctions-and-kan-extensions/postcomposition-by-adjoint-functors/statement.md)
- [Enough injectives for inverse sequences](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/enough-injectives-sequential.md)
- [Injective objects by extension](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md)
- [Injective resolutions as augmented complexes](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- A right adjoint to an exact functor preserves injectives (Mathlib, `CategoryTheory.Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms`).
- [Bounded-below complexes of injectives are K-injective](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/bounded-below-injectives.md)
- [Derived morphisms into a K-injective complex](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/maps-to-k-injectives.md)
- [Quasi-isomorphisms of complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)
- [The homology test for invertibility](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/homology-detects-derived-isomorphisms/the-homology-test-for-invertibility.md)

## Expansion

Resolve the pulled-back tower once in the tower category. To see that evaluation preserves injectives, construct its exact left adjoint supported in levels at most $n$. Identify the termwise adjoint of the augmentation as a quasi-isomorphism by evaluation. This produces the comparison before taking individual terms.

## Sources

- The statement and argument are derived here.
