# Hausdorff k-spaces and quotients of sums of compact Hausdorff spaces

Compact spaces are not assumed to be Hausdorff unless this is said. Let $X$ be a Hausdorff topological space. It is a *k-space* if a subset $A \subseteq X$ is open in $X$ whenever $A \cap K$ is open in the subspace $K$ for every compact subset $K$ of $X$.

Then $X$ is a k-space if and only if there are a family $(K_i)_{i \in I}$ of compact Hausdorff spaces, indexed by a set $I$ that may be empty, and a quotient map $\bigsqcup_{i \in I} K_i \to X$ from their disjoint union with the sum topology.

## Expansion

If $X$ is a k-space, take the disjoint union of all compact subspaces of $X$ and the map to $X$ that is the inclusion on each of them. It is surjective, since points are compact, and the condition for a k-space says that it is a quotient map. Conversely, let $q$ be a quotient map as in the statement, let $q_i$ be its restriction to $K_i$, and let $A$ be a subset of $X$ whose intersection with every compact subset $K$ is open in $K$. The image $q_i(K_i)$ is compact, so $A \cap q_i(K_i)$ is open in it, and $q_i^{-1}(A)$ is open in $K_i$. This holds for all $i$, so $A$ is open. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the books of Engelking and Dugundji for the description of Hausdorff k-spaces as quotients, compare the statement and the definition of a k-space with them and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Compact space](../../../topological-spaces/compact-space.md)
- [Testing openness on compact subspaces](../../compactly-coherent-spaces/testing-openness-on-compact-subspaces.md)
- [Quotient map](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md)

## Proof depends on

- [Continuity out of a disjoint union](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuity-out-of-a-disjoint-union.md)
- [The continuous image of a compact space is compact](../../compact-image.md)

## Sources

- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
- J. Dugundji, *Topology*, Allyn and Bacon, 1966 (not read; unverified).
