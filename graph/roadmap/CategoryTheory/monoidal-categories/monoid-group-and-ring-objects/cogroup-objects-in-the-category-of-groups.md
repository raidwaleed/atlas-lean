# Cogroup objects in the category of groups

For groups $A$, $B$ and $H$ let $A * B$ be the [free product](../../../GroupTheory/free-groups/free-products/free-product.md), which is their coproduct in the category of groups. For homomorphisms $f \colon A \to H$ and $g \colon B \to H$ let $[f, g] \colon A * B \to H$ be the homomorphism that is $f$ on $A$ and $g$ on $B$, and for homomorphisms $f \colon A \to A_1$ and $g \colon B \to B_1$ let $f * g \colon A * B \to A_1 * B_1$ be the homomorphism that they induce.

Let $G$ be a group, let $\mathrm{id}$ be its identity map and let $0 \colon G \to G$ be the trivial homomorphism. A *cogroup object structure* on $G$ in the category of groups consists of homomorphisms $m \colon G \to G * G$ and $i \colon G \to G$, together with the only homomorphism from $G$ to the trivial group, such that

$$[\mathrm{id}, 0] \circ m = \mathrm{id} = [0, \mathrm{id}] \circ m, \qquad [\mathrm{id}, i] \circ m = 0 = [i, \mathrm{id}] \circ m,$$

and such that $(m * \mathrm{id}) \circ m = (\mathrm{id} * m) \circ m$ as homomorphisms from $G$ to $G * G * G$.

A group $G$ has a cogroup object structure in the category of groups if and only if $G$ is a [free group](../../../GroupTheory/free-groups/free-group.md).

## Expansion

Write $g'$ and $g''$ for the images of $g \in G$ under the two canonical maps to $G * G$. If $G$ is free with basis $S$, then the homomorphisms with $m(s) = s' s''$ and $i(s) = s^{-1}$ for $s \in S$ satisfy the conditions, because it is enough to test them on $S$. Conversely, let $G$ have a cogroup object structure, and let $E$ be the subgroup of the elements of $G * G$ that have the same image under $[\mathrm{id}, 0]$ and under $[0, \mathrm{id}]$. The first pair of equations shows that $m$ is injective and has its values in $E$. The group $E$ is free, with the elements $d_g = g' g''$ for $g \in G$, $g \ne 1$, as a basis: a reduced word of length at least two whose value is in $E$ becomes shorter by a factor $d_g^{-1}$ or $d_{g^{-1}}$ on the left, words of length one are not in $E$, and in a reduced product of the $d_g^{\pm 1}$ neighbouring letters of one factor can merge but not cancel. So $G$ is isomorphic to a subgroup of a free group, and it is free by the Nielsen–Schreier theorem. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kan's article for the theorem on comultiplications on groups and free groups, compare the statement with it and give the place.

## Depends on

- [The category of groups — definition](../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/the-category-of-groups/statement.md)
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Free product of monoids and groups](../../../GroupTheory/free-groups/free-products/free-product.md)
- [Free group](../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- [Universal property of the free group on a set](../../../GroupTheory/free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [Normal form in a free product](../../../GroupTheory/free-groups/free-products/normal-form-in-a-free-product.md)
- [Nielsen–Schreier theorem](../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md)

## Sources

- D. M. Kan, *On monoids and their dual*, Boletín de la Sociedad Matemática Mexicana (2) 3 (1958), 52–61 (not read; unverified).
