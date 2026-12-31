# Projective objects in the category of groups

Let $P$ be a group. Then $P$ is a projective object of the category of groups and group homomorphisms if and only if $P$ is a free group.

Here $P$ is projective if for every epimorphism $e \colon A \to B$ of groups and every homomorphism $a \colon P \to B$ there is a homomorphism $b \colon P \to A$ with $e \circ b = a$. The free group on the empty set, which is trivial, counts as free.

## Expansion

Let $P$ be free with a free basis $S$. An epimorphism $e \colon A \to B$ of groups is surjective, so for each $s \in S$ one can choose an element of $A$ that $e$ sends to $a(s)$, and the homomorphism $b$ with these values on $S$ satisfies $e \circ b = a$. Conversely, let $P$ be projective, and let $e \colon F(P) \to P$ be the homomorphism from the free group on the underlying set of $P$ that extends the identity map of this set. It is surjective, hence an epimorphism, so the identity homomorphism of $P$ has a lift $b \colon P \to F(P)$ with $e \circ b = \mathrm{id}_P$. This $b$ is injective, so $P$ is isomorphic to a subgroup of a free group, and such a subgroup is free by the Nielsen–Schreier theorem. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Adámek, Herrlich and Strecker for the projective objects of the category of groups, compare the statement with it and give the place.

## Depends on

- [Group](../../../GroupTheory/group-basics/group.md)
- [The category of groups — definition](the-category-of-groups/statement.md)
- [Projective objects by lifting](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/projective-objects-by-lifting/statement.md)
- [Free group](../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- [Universal property of the free group on a set](../../../GroupTheory/free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [A homomorphism from a free group is onto exactly when the images of the generators generate](../../../GroupTheory/free-groups/reduced-words-and-normal-forms/every-group-is-a-quotient-of-a-free-group.md)
- [Nielsen–Schreier theorem](../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md)
- An epimorphism of groups is surjective (Mathlib, `GrpCat.epi_iff_surjective`).

## Related topics

- [Injective objects in the category of groups](injective-objects-in-the-category-of-groups.md)

## Sources

- J. Adámek, H. Herrlich and G. E. Strecker, *Abstract and Concrete Categories: The Joy of Cats*, John Wiley & Sons, 1990 (not read; unverified).
