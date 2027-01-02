# Morita equivalence of small categories

Fix a universe; small means that it lies in this universe, and $\mathrm{Set}$ is the [category of small sets](../../examples-of-categories/the-category-of-sets/sets-and-functions-as-a-category/statement.md). For a small category $C$ let $\widehat{C}$ be the [category of functors](../../categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md) from the [opposite category](../../categories-and-functors/functor-categories-and-multivariable-functors/opposite-categories/statement.md) $C^{\mathrm{op}}$ to $\mathrm{Set}$. Let $\overline{C}$ be the idempotent completion of $C$, that is, its [Karoubi envelope](../the-karoubi-envelope/statement.md): the objects are the pairs $(c, p)$ with an arrow $p \colon c \to c$ of $C$ such that $p \circ p = p$, and the arrows from $(c, p)$ to $(d, q)$ are the arrows $f \colon c \to d$ of $C$ with $q \circ f \circ p = f$.

Let $C$ and $D$ be small categories. The categories $\widehat{C}$ and $\widehat{D}$ are [equivalent](../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md) if and only if the categories $\overline{C}$ and $\overline{D}$ are equivalent.

## Expansion

Send an object $(c, p)$ of $\overline{C}$ to the presheaf whose value at $x$ is the set of the arrows $f \colon x \to c$ with $p \circ f = f$. This presheaf is a retract of $\operatorname{Hom}_C(-, c)$, and by the Yoneda lemma one gets an equivalence from $\overline{C}$ to the full subcategory of $\widehat{C}$ of all retracts of representable presheaves. A presheaf $P$ is a retract of a representable presheaf if and only if the functor $\operatorname{Hom}(P, -)$ from $\widehat{C}$ to $\mathrm{Set}$ preserves small colimits. For representable presheaves this functor is evaluation at an object, and the property passes to retracts. Conversely, $P$ is a small colimit of representable presheaves, and if $\operatorname{Hom}(P, -)$ preserves this colimit, then the identity of $P$ factors through one of them. An equivalence from $\widehat{C}$ to $\widehat{D}$ respects this property, so it restricts to an equivalence of the two full subcategories. Conversely, restriction along the functor $c \mapsto (c, 1_c)$ from $C$ to $\overline{C}$ is an equivalence from the presheaves on $\overline{C}$ to the presheaves on $C$, and equivalent small categories have equivalent categories of presheaves. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Borceux and Dejean for the characterisation of equivalent categories of presheaves by Cauchy completions, compare the statement with it and give the place.

## Depends on

- [The Karoubi envelope: definition](../the-karoubi-envelope/statement.md)
- [Functor categories: definition](../../categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md)
- [Opposite categories: definition](../../categories-and-functors/functor-categories-and-multivariable-functors/opposite-categories/statement.md)
- [Sets and functions as a category: definition](../../examples-of-categories/the-category-of-sets/sets-and-functions-as-a-category/statement.md)
- [Equivalence of categories](../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Proof depends on

- [Yoneda lemma, covariant form](../../categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md), for the opposite category
- [The Yoneda colimit isomorphism](../../limits-and-colimits/preservation-and-creation/maps-from-a-representable-into-a-presheaf-colimi/the-yoneda-colimit-isomorphism.md)
- [Retracts of objects: definition](../../categories-and-functors/arrows-squares-and-graded-objects/retracts-of-objects/statement.md)
- [Full subcategories cut out by a predicate: definition](../full-subcategories-cut-out-by-a-predicate/statement.md)
- [A full, faithful and essentially surjective functor is an equivalence](../../categories-and-functors/isomorphisms-equivalences-and-transport/functor-as-equivalence.md)

## Sources

- F. Borceux and D. Dejean, *Cauchy completion in category theory*, Cahiers de Topologie et Géométrie Différentielle Catégoriques 27 (1986), 133–146 (not read; unverified).
- B. Elkins and J. A. Zilber, *Categories of actions and Morita equivalence*, Rocky Mountain Journal of Mathematics 6 (1976), 199–225 (not read; unverified).
