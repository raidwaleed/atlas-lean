# Free cocompletion of a small category by presheaves

Fix a universe; small means that it lies in this universe, and $\mathrm{Set}$ is the [category of small sets](../../examples-of-categories/the-category-of-sets/sets-and-functions-as-a-category/statement.md). Let $C$ be a small category, let $\widehat{C}$ be the [category of functors](../../categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md) from the [opposite category](../../categories-and-functors/functor-categories-and-multivariable-functors/opposite-categories/statement.md) $C^{\mathrm{op}}$ to $\mathrm{Set}$, and let $y \colon C \to \widehat{C}$ be the Yoneda embedding, $y(c) = \operatorname{Hom}_C(-, c)$.

Let $E$ be a category whose objects form a set, which need not be small, whose hom-sets are small and in which every small diagram has a colimit. Let $\operatorname{Cocont}(\widehat{C}, E)$ be the category of the functors from $\widehat{C}$ to $E$ that preserve all small colimits, with all natural transformations between them as arrows. Let $\operatorname{Fun}(C, E)$ be the category of all functors from $C$ to $E$. Then the functor

$$\operatorname{Cocont}(\widehat{C}, E) \longrightarrow \operatorname{Fun}(C, E), \qquad G \longmapsto G \circ y,$$

which sends a natural transformation $t$ to the family of the $t_{y(c)}$, is an [equivalence of categories](../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md).

## Expansion

By the Yoneda lemma the arrows $y(c) \to P$ correspond to the elements of $P(c)$, and every presheaf $P$ is the colimit of the presheaves $y(c)$, indexed by all pairs of an object $c$ and an arrow $y(c) \to P$, where an arrow of the index category from such a pair to a pair $y(d) \to P$ is an arrow $c \to d$ of $C$ that is compatible with the two arrows to $P$. For a functor $F \colon C \to E$ let $F_!(P)$ be the colimit of the objects $F(c)$ over the same index category, which is small. The functor $F_!$ is left adjoint to the functor that sends an object $e$ of $E$ to the presheaf $c \mapsto \operatorname{Hom}_E(F(c), e)$, so it preserves small colimits. For $P = y(c)$ the index category has a terminal object, given by the identity of $y(c)$, and so $F_! \circ y$ is isomorphic to $F$. Hence the functor of the statement is essentially surjective. Let $G$ and $G'$ preserve small colimits, and let $t \colon G \circ y \Rightarrow G' \circ y$ be a natural transformation. Since $G(P)$ is the colimit of the objects $G(y(c))$, there is for each $P$ exactly one arrow $G(P) \to G'(P)$ that is compatible with the arrows $t_c$, and these arrows are natural in $P$. So the functor of the statement is full and faithful. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Kashiwara and Schapira for the extension of a functor to presheaves that commutes with small colimits, compare the statement with it and give the place.

## Depends on

- [Functor categories: definition](../../categories-and-functors/functor-categories-and-multivariable-functors/functor-categories/statement.md)
- [Opposite categories: definition](../../categories-and-functors/functor-categories-and-multivariable-functors/opposite-categories/statement.md)
- [Sets and functions as a category: definition](../../examples-of-categories/the-category-of-sets/sets-and-functions-as-a-category/statement.md)
- [Limit of a diagram: a cone with the universal property](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md), for the dual notion of a colimit
- [Equivalence of categories](../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Proof depends on

- [Yoneda lemma, covariant form](../../categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md), for the opposite category
- [The category of elements: definition](../categories-of-elements-and-composable-arrows/the-category-of-elements/statement.md)
- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md)
- [Right adjoints preserve limits](../../adjunctions-and-kan-extensions/right-adjoints-preserve-limits.md), for the opposite functors
- [A full, faithful and essentially surjective functor is an equivalence](../../categories-and-functors/isomorphisms-equivalences-and-transport/functor-as-equivalence.md)

## Sources

- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen Wissenschaften 332, Springer, 2006 (not read; unverified).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*, Springer, 1992 (not read; unverified).
