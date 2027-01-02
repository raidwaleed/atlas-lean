# Subdirectly irreducible quotients and completely meet-irreducible congruences

Let $A$ be an [algebra](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md) of a finite type. A [congruence](../../../algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md) $\theta$ of $A$ is called completely meet-irreducible if $\theta \ne A \times A$ and if, for every nonempty family $(\theta_i)_{i \in I}$ of congruences of $A$ with $\bigcap_{i \in I} \theta_i = \theta$, there is an $i \in I$ with $\theta_i = \theta$. The family may be infinite.

Let $\theta$ be a congruence of $A$. Then the [quotient algebra](../../../algebraic-identities/undecidable-properties-of-finite-algebras/quotient-algebras.md) $A / \theta$ is [subdirectly irreducible](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md) if and only if $\theta$ is completely meet-irreducible. Here an algebra with one element is not subdirectly irreducible.

## Expansion

The congruences of $A / \theta$ correspond to the congruences of $A$ that contain $\theta$, and $\theta$ corresponds to the identity relation. So $A / \theta$ is subdirectly irreducible if and only if the set $S$ of the congruences of $A$ that contain $\theta$ and are different from $\theta$ has a least element. Let $\theta$ be completely meet-irreducible. Then $A \times A \in S$, so $S$ is not empty, and the intersection of $S$ contains $\theta$ and is different from it. So this intersection is the least element of $S$. Conversely, let $S$ have a least element $\mu$. Then $\theta \ne A \times A$. If the intersection of a nonempty family of congruences is $\theta$ and no member is equal to $\theta$, then all members contain $\mu$, and so does $\theta$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Burris and Sankappanavar for subdirectly irreducible algebras and completely meet-irreducible congruences, compare the statement and the convention on algebras with one element with it and give the place.

## Depends on

- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md)
- [Congruences of an algebra](../../../algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)
- [Quotient algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/quotient-algebras.md)
- [Subdirectly irreducible algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md)

## Proof depends on

- [The congruences of a quotient algebra correspond to the congruences above its kernel](../../../algebraic-identities/undecidable-properties-of-finite-algebras/correspondence-theorem-for-congruences.md)

## Related topics

- [Birkhoff’s subdirect representation theorem](../../../algebraic-identities/undecidable-properties-of-finite-algebras/birkhoff-subdirect-representation-theorem.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981 (not read; unverified).
