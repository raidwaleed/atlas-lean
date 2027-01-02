# Freyd's representability criterion for set-valued functors

Fix a universe of small sets, and let $\mathsf{Set}$ be the category of small sets. Let $\mathsf{C}$ be a category whose hom-sets are small and which has a limit for every diagram of small shape. Let $F \colon \mathsf{C} \to \mathsf{Set}$ be a functor. Then $F$ is representable, that is, naturally isomorphic to $\mathsf{C}(r, -)$ for some object $r$ of $\mathsf{C}$, if and only if both of the following hold:

- $F$ preserves all limits of small shape;
- there is a small family of pairs $(c_i, x_i)_{i \in I}$, with $c_i$ an object of $\mathsf{C}$ and $x_i \in F(c_i)$, such that for every object $c$ of $\mathsf{C}$ and every $x \in F(c)$ there are an $i \in I$ and a morphism $h \colon c_i \to c$ with $F(h)(x_i) = x$.

## Expansion

If $F$ is $\mathsf{C}(r, -)$, it preserves limits, and the single pair $(r, 1_r)$ is a family as required. For the converse consider the category of elements of $F$: its objects are the pairs $(c, x)$ with $x \in F(c)$, and its morphisms $(c, x) \to (d, y)$ are the morphisms $h \colon c \to d$ with $F(h)(x) = y$. Since $F$ preserves small limits, this category has all small limits. The product of the objects $(c_i, x_i)$ in it has a morphism to every object. The category of elements has small hom-sets and small wide equalizers, so it has an initial object $(r, u)$. That $(r, u)$ is initial says that for every $c$ the map $h \mapsto F(h)(u)$ from $\mathsf{C}(r, c)$ to $F(c)$ is bijective, and these maps are natural in $c$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Mac Lane's book for the representability theorem with a solution set condition, compare the statement and its size conditions with it and give the place.

## Depends on

- [Limit of a diagram: a cone with the universal property](../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md), for limits
- [Preserving a limit](../limits-and-colimits/preservation-and-creation/preservation-of-a-diagram-limit/preserving-a-limit.md), for the first condition
- [The category of elements: definition](../constructions-of-categories/categories-of-elements-and-composable-arrows/the-category-of-elements/statement.md), for the category of elements

## Proof depends on

- [Existence of limits in a category of elements](../limits-and-colimits/limits-of-diagrams/limits-in-a-category-of-elements/existence-of-limits-in-a-category-of-elements.md), for the small limits in the category of elements
- [From a weakly initial object to an initial object](../limits-and-colimits/shapes-of-limits/from-a-weakly-initial-object-to-an-initial-objec/statement.md), for the initial object
- [A representable presheaf preserves a diagram limit](../limits-and-colimits/preservation-and-creation/representable-presheaves-preserve-limits/a-representable-presheaf-preserves-a-diagram-lim.md), applied to $\mathsf{C}^{\mathrm{op}}$, for the limits that $\mathsf{C}(r, -)$ preserves

## Related topics

- [The solution set criterion for a right adjoint](the-solution-set-criterion-for-a-right-adjoint/statement.md)
- [Yoneda lemma, covariant form](../categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md)

## Sources

- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics 5, Springer, 1998 (not read; unverified).
- P. Freyd, *Abelian Categories*, Harper and Row, 1964 (not read; unverified).
