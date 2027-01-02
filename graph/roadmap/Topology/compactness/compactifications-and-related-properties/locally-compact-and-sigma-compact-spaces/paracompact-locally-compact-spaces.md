# Paracompact locally compact Hausdorff spaces and σ-compact open subspaces

Let $X$ be a Hausdorff space, which may be empty, in which every point has a compact neighbourhood. The space $X$ is *paracompact* if every open cover of $X$ has a refinement that is an open cover of $X$ and is locally finite, which means that every point has a neighbourhood that meets only finitely many of its members. A subset of $X$ is *σ-compact* if it is the union of countably many compact subsets.

Then $X$ is paracompact if and only if $X$ is the union of a family of pairwise disjoint open subsets each of which is σ-compact.

## Expansion

Let $X$ be paracompact. It has a locally finite cover by nonempty open sets $V_i$ with compact closures. Each of these closures meets only finitely many of the sets $V_j$. Call $i$ and $j$ equivalent if there is a finite chain from $V_i$ to $V_j$ in which consecutive members meet. Then each equivalence class is countable. The unions of the $V_i$ over the classes are open and pairwise disjoint, so each is also closed, and it is the union of the closures of its countably many members. For the converse it is enough to treat one open σ-compact set of the family, because these sets are pairwise disjoint and open. It is the union of compact sets $K_0, K_1, \dots$ such that each $K_j$ is contained in the interior of $K_{j+1}$. Given an open cover, one covers $K_0$ and each of the compact sets $K_{j+1} \setminus \operatorname{int} K_j$ by finitely many open sets that are contained in members of the cover and, in the second case, do not meet $K_{j-1}$ if $j \ge 1$. All these sets together form a locally finite refinement. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the books of Engelking and Dugundji for the decomposition of a locally compact paracompact space, compare the statement and the separation that is assumed with them and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Compact subset](../../compact-subsets/compact-subset.md)
- [Locally finite open refinements](../../paracompact-spaces/locally-finite-open-refinements.md)
- [A countable union of compact sets](../../sigma-compact-subsets/a-countable-union-of-compact-sets.md)

## Proof depends on

- [A choice of compact exhaustion](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-of-sobolev-functions/compact-exhaustion.md)
- [A compact subset of a Hausdorff space is closed](../../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [A closed subset of a compact space is compact](../../closed-subset-compact.md)

## Sources

- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
- J. Dugundji, *Topology*, Allyn and Bacon, 1966 (not read; unverified).
