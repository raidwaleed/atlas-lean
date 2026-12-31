# Recognition criterion for universal central extensions of groups

A [central extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md) of a group $Q$ is written as its surjective homomorphism $\pi : E \to Q$, whose kernel lies in the centre of $E$. It is *universal* if for every central extension $\pi' : E' \to Q$ of $Q$ there is exactly one homomorphism $f : E \to E'$ with $\pi' \circ f = \pi$. It *splits* if there is a homomorphism $s : Q \to E$ with $\pi \circ s = \mathrm{id}_Q$. A group is *perfect* if it is equal to its [commutator subgroup](../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md).

Let $\pi : E \to Q$ be a central extension of a group $Q$. Then $\pi$ is universal if and only if the group $E$ is perfect and every central extension of the group $E$ splits.

## Expansion

Suppose first that $E$ is perfect and that every central extension of $E$ splits. For a central extension $\pi' : E' \to Q$ the projection of the fibre product $E \times_Q E'$ to $E$ is a central extension of $E$, and a splitting of it gives a homomorphism $E \to E'$ over $Q$. Two such homomorphisms differ by a homomorphism from $E$ to the abelian group $\ker \pi'$, and this homomorphism is trivial, because $E$ is perfect. Conversely, let $\pi$ be universal. Then $E$ is perfect. For a central extension $p : H \to E$ the commutator subgroup $H' = [H, H]$ is perfect and $p$ maps it onto $E$. An element of $H'$ that $\pi \circ p$ maps to $1$ is in the centre of $H'$, because taking commutators with it is a homomorphism from the perfect group $H'$ to the abelian group $\ker p$. So $H' \to Q$ is a central extension, and the homomorphism $E \to H'$ over $Q$ that universality gives is a splitting of $p$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Milnor's book for the criterion for a central extension to be universal, compare the statement and the definitions with it and give the place.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Central extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md)
- [Splitting of a group extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/splitting-of-a-group-extension.md)
- [Commutator subgroup of a group](../../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Perfectness of the source and target of a universal central extension](perfectness-of-a-universal-central-extension.md)
- [A central extension has abelian kernel](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension-abelian-kernel.md)

## Related topics

- [Universal central extensions of finitely presented perfect groups are computable](../../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/search-problems-for-finite-presentations/universal-central-extensions-of-perfect-groups-are-computable.md)

## Sources

- John Milnor, *Introduction to algebraic K-theory*, Annals of Mathematics Studies 72, Princeton University Press, 1971 (not read; unverified).
