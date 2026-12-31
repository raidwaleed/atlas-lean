# Localisation of groups at the abelianisation of a free group on two generators

Let $F$ be the free group on two letters $x$ and $y$, and let $p \colon F \to F^{\mathrm{ab}}$ be the quotient homomorphism onto its abelianization. Call a group $Z$ *$p$-local* if the map

$$\operatorname{Hom}(F^{\mathrm{ab}}, Z) \longrightarrow \operatorname{Hom}(F, Z), \qquad h \longmapsto h \circ p,$$

is bijective.

1. A group is $p$-local if and only if it is abelian.
2. For every group $G$, the quotient homomorphism $q \colon G \to G^{\mathrm{ab}}$ onto the abelianization is the universal homomorphism from $G$ to a $p$-local group: $G^{\mathrm{ab}}$ is $p$-local, and for every $p$-local group $Z$ and every homomorphism $f \colon G \to Z$ there is exactly one homomorphism $h \colon G^{\mathrm{ab}} \to Z$ with $h \circ q = f$.

## Expansion

Since $p$ is surjective, the map in the definition is injective for every group $Z$. A homomorphism $f \colon F \to Z$ is of the form $h \circ p$ exactly when it is trivial on the commutator subgroup of $F$, and this holds when $Z$ is abelian. Conversely, if $Z$ is $p$-local and $a, b \in Z$, then the homomorphism $F \to Z$ with $x \mapsto a$ and $y \mapsto b$ factors through the abelian group $F^{\mathrm{ab}}$, so $a$ and $b$ commute. This gives the first item. The second one follows from it and from the universal property of the abelianization for homomorphisms to abelian groups. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Casacuberta for abelianisation as a localisation of groups, compare the statement with it and give the place.

## Depends on

- [Group](../../../GroupTheory/group-basics/group.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Free group](../../../GroupTheory/free-groups/free-group.md)
- [Abelianization of a group](../../../GroupTheory/commutators-and-engel-conditions/abelianization.md)
- [Objects local for a class of morphisms](../../../CategoryTheory/localization-of-categories/objects-local-for-a-class-of-morphisms/statement.md), for the class that consists of $p$ alone

## Proof depends on

- [Universal property of the free group on a set](../../../GroupTheory/free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [Commutator subgroup of a group](../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md)

## Sources

- C. Casacuberta, *Recent advances in unstable localization*, in *The Hilton Symposium 1993*, CRM Proceedings and Lecture Notes 6, American Mathematical Society, 1994 (not read; unverified).
