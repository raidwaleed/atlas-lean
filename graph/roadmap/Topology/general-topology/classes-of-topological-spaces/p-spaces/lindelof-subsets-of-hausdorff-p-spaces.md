# Lindelöf subsets of Hausdorff P-spaces

A *P-space* is a topological space in which every $G_\delta$ set, that is, every intersection of countably many open sets, is open. A subset $A$ of a topological space $X$ is *Lindelöf* if every family of open sets of $X$ whose union contains $A$ has a countable subfamily whose union contains $A$; countable includes finite.

Let $X$ be a P-space that is Hausdorff, and let $A \subseteq X$ be a Lindelöf subset. Then $A$ is closed in $X$.

## Expansion

Let $x$ be a point outside $A$. For every $a \in A$ choose disjoint open sets $U_a$ and $V_a$ with $a \in U_a$ and $x \in V_a$. Countably many of the sets $U_a$ cover $A$. The intersection of the corresponding sets $V_a$ is open because $X$ is a P-space; if there are none, it is read as $X$. It contains $x$ and does not meet $A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Misra for Lindelöf subspaces of Hausdorff P-spaces, compare the statement with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md)
- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Extracting a countable family from an open cover](../../../compactness/countable-subcovers-of-lindel-f-sets/extracting-a-countable-family-from-an-open-cover.md), for Lindelöf subsets
- [A countable intersection of open sets is a $G_\delta$](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/countable-open-intersection.md), for $G_\delta$ sets

## Proof depends on

None.

## Sources

- A. K. Misra, *A topological view of P-spaces*, General Topology and its Applications 2 (1972), 349–362 (not read; unverified).
