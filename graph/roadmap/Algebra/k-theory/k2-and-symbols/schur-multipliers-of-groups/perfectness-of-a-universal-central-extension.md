# Perfectness of the source and target of a universal central extension

A [central extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md) of a group $Q$ is written as its surjective homomorphism $\pi : E \to Q$, whose kernel lies in the centre of $E$. It is *universal* if for every central extension $\pi' : E' \to Q$ of $Q$ there is exactly one homomorphism $f : E \to E'$ with $\pi' \circ f = \pi$. A group is *perfect* if it is equal to its [commutator subgroup](../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md).

Let $Q$ be a group and let $\pi : E \to Q$ be a universal central extension of $Q$. Then $E$ and $Q$ are perfect.

## Expansion

Let $A = E/[E, E]$ and let $a : E \to A$ be the quotient map. The projection $Q \times A \to Q$ is a central extension of $Q$. Both $x \mapsto (\pi(x), 1)$ and $x \mapsto (\pi(x), a(x))$ are homomorphisms from $E$ to $Q \times A$ over $Q$, so they are equal, and $A$ is trivial. A homomorphic image of a perfect group is perfect, which gives the claim for $Q$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Milnor's book for the perfectness of a group with a universal central extension and of that extension, compare the statement and the definition of a universal central extension with it and give the place.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Central extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md)
- [Commutator subgroup of a group](../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)

## Related topics

- [Universal central extensions of finitely presented perfect groups are computable](../../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/search-problems-for-finite-presentations/universal-central-extensions-of-perfect-groups-are-computable.md)

## Sources

- John Milnor, *Introduction to algebraic K-theory*, Annals of Mathematics Studies 72, Princeton University Press, 1971 (not read; unverified).
