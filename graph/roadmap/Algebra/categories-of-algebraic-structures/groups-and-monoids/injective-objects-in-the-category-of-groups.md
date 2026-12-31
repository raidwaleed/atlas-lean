# Injective objects in the category of groups

Let $I$ be a group. Then $I$ is an injective object of the category of groups and group homomorphisms if and only if $I$ is the trivial group, the group with one element.

Here $I$ is injective if for every monomorphism $m \colon A \to B$ of groups and every homomorphism $a \colon A \to I$ there is a homomorphism $b \colon B \to I$ with $b \circ m = a$.

## Expansion

Homomorphisms into the trivial group exist and are unique, so the trivial group is injective. Conversely, let $I$ be injective and $g \in I$. In the free group $F$ on two letters $c$ and $d$, the elements $d$ and $c^{-1} d c$ form a free basis of the subgroup $H$ that they generate. So there is a homomorphism $a \colon H \to I$ that sends $d$ to $g$ and $c^{-1} d c$ to $1$. The inclusion of $H$ in $F$ is injective, hence a monomorphism, and $a$ extends to a homomorphism $b \colon F \to I$. Then $1 = b(c^{-1} d c) = b(c)^{-1} g \, b(c)$, which gives $g = 1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the memoir of Eilenberg and Moore for the injective objects of the category of groups, compare the statement with it and give the place.

## Depends on

- [Group](../../../GroupTheory/group-basics/group.md)
- [The category of groups — definition](the-category-of-groups/statement.md)
- [Injective objects by extension](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md)

## Proof depends on

- [Free group](../../../GroupTheory/free-groups/free-group.md)
- [Universal property of the free group on a set](../../../GroupTheory/free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [Conjugates of a free generator by distinct powers of another freely generate](../../../GroupTheory/free-groups/conjugates-by-distinct-powers.md), for the exponents 0 and 1
- [Monomorphisms of groups are injections — statement](monomorphisms-of-groups-are-injections/statement.md)

## Related topics

- [Divisible abelian groups are injective](divisible-abelian-groups-are-injective/README.md)
- [Projective objects in the category of groups](projective-objects-in-the-category-of-groups.md)

## Sources

- S. Eilenberg and J. C. Moore, *Foundations of Relative Homological Algebra*, Memoirs of the American Mathematical Society 55, 1965 (not read; unverified).
